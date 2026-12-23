/*
 * Address-range map on an intrusive AVL tree.
 *
 * The tree knows nothing about what it stores: nodes are embedded in the
 * user's structure and recovered with container_of().  The user of the tree
 * here is a small virtual-memory-area list with map, unmap and lookup.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

#define container_of(ptr, type, member) \
	((type *)(void *)((char *)(ptr) - offsetof(type, member)))

struct avl_node {
	struct avl_node *parent;
	struct avl_node *child[2];
	int height;
};

struct avl_root {
	struct avl_node *node;
	unsigned long rotations;
};

static int height(const struct avl_node *n)
{
	return n ? n->height : 0;
}

static void update_height(struct avl_node *n)
{
	int l = height(n->child[0]), r = height(n->child[1]);

	n->height = 1 + (l > r ? l : r);
}

static void replace_child(struct avl_root *root, struct avl_node *parent,
			  struct avl_node *old, struct avl_node *new_node)
{
	if (!parent)
		root->node = new_node;
	else
		parent->child[parent->child[1] == old] = new_node;
	if (new_node)
		new_node->parent = parent;
}

/* Rotate n down in direction dir; its other child comes up. */
static struct avl_node *rotate(struct avl_root *root, struct avl_node *n, int dir)
{
	struct avl_node *up = n->child[!dir];
	struct avl_node *mid = up->child[dir];

	replace_child(root, n->parent, n, up);
	n->child[!dir] = mid;
	if (mid)
		mid->parent = n;
	up->child[dir] = n;
	n->parent = up;
	update_height(n);
	update_height(up);
	root->rotations++;
	return up;
}

static void rebalance(struct avl_root *root, struct avl_node *n)
{
	while (n) {
		int balance = height(n->child[1]) - height(n->child[0]);
		int old = n->height;

		if (balance > 1 || balance < -1) {
			int heavy = balance > 0;
			struct avl_node *c = n->child[heavy];

			if (height(c->child[!heavy]) > height(c->child[heavy]))
				rotate(root, c, heavy);
			n = rotate(root, n, !heavy);
		} else {
			update_height(n);
			if (n->height == old && old != 1)
				return;
		}
		n = n->parent;
	}
}

static void avl_link(struct avl_root *root, struct avl_node *n,
		     struct avl_node *parent, int side)
{
	n->parent = parent;
	n->child[0] = n->child[1] = NULL;
	n->height = 1;
	if (parent)
		parent->child[side] = n;
	else
		root->node = n;
	rebalance(root, parent);
}

static struct avl_node *avl_end(const struct avl_root *root, int side)
{
	struct avl_node *n = root->node;

	while (n && n->child[side])
		n = n->child[side];
	return n;
}

static struct avl_node *avl_step(struct avl_node *n, int dir)
{
	if (n->child[dir]) {
		for (n = n->child[dir]; n->child[!dir]; n = n->child[!dir])
			;
		return n;
	}
	while (n->parent && n->parent->child[dir] == n)
		n = n->parent;
	return n->parent;
}

static void avl_erase(struct avl_root *root, struct avl_node *n)
{
	struct avl_node *from;

	if (n->child[0] && n->child[1]) {
		struct avl_node *s = avl_step(n, 1);	/* successor takes its place */

		from = s->parent == n ? s : s->parent;
		replace_child(root, s->parent, s, s->child[1]);
		s->child[0] = n->child[0];
		s->child[0]->parent = s;
		s->child[1] = n->child[1];
		if (s->child[1])
			s->child[1]->parent = s;
		s->height = n->height;
		replace_child(root, n->parent, n, s);
	} else {
		from = n->parent;
		replace_child(root, n->parent, n, n->child[n->child[0] == NULL]);
	}
	/* the first level may keep its height by accident; push through it */
	if (from) {
		int l = height(from->child[0]), r = height(from->child[1]);

		if (l - r <= 1 && r - l <= 1) {
			int old = from->height;

			update_height(from);
			if (from->height == old)
				return;
			from = from->parent;
		}
	}
	rebalance(root, from);
}

/* ---------------------------------------------------------------------- */

enum { PROT_R = 1, PROT_W = 2, PROT_X = 4 };

struct vma {
	uint32_t start, end;		/* [start, end) */
	unsigned prot;
	struct avl_node node;
	struct vma *next_free;
};

#define NR_VMA 256

struct mm {
	struct avl_root areas;
	struct vma pool[NR_VMA];
	struct vma *free;
	int count;
};

#define to_vma(n) container_of(n, struct vma, node)

static void mm_init(struct mm *mm)
{
	int i;

	mm->areas.node = NULL;
	mm->areas.rotations = 0;
	mm->free = NULL;
	mm->count = 0;
	for (i = NR_VMA - 1; i >= 0; i--) {
		mm->pool[i].next_free = mm->free;
		mm->free = &mm->pool[i];
	}
}

/* Lowest area that ends above addr, or NULL. */
static struct vma *find_vma(const struct mm *mm, uint32_t addr)
{
	struct avl_node *n = mm->areas.node;
	struct vma *best = NULL;

	while (n) {
		struct vma *v = to_vma(n);

		if (v->end > addr) {
			best = v;
			n = n->child[0];
		} else {
			n = n->child[1];
		}
	}
	return best;
}

static struct vma *vma_next(struct vma *v)
{
	struct avl_node *n = avl_step(&v->node, 1);

	return n ? to_vma(n) : NULL;
}

static bool insert_vma(struct mm *mm, uint32_t start, uint32_t end, unsigned prot)
{
	struct avl_node *parent = NULL, *n = mm->areas.node;
	struct vma *v = mm->free;
	int side = 0;

	if (!v)
		return false;
	mm->free = v->next_free;
	v->start = start;
	v->end = end;
	v->prot = prot;
	while (n) {
		parent = n;
		side = start > to_vma(n)->start;
		n = n->child[side];
	}
	avl_link(&mm->areas, &v->node, parent, side);
	mm->count++;
	return true;
}

static void remove_vma(struct mm *mm, struct vma *v)
{
	avl_erase(&mm->areas, &v->node);
	v->next_free = mm->free;
	mm->free = v;
	mm->count--;
}

static bool mm_unmap(struct mm *mm, uint32_t start, uint32_t end)
{
	struct vma *v = find_vma(mm, start), *next;

	for (; v && v->start < end; v = next) {
		next = vma_next(v);
		if (v->start < start && v->end > end) {		/* punch a hole */
			uint32_t tail = v->end;

			v->end = start;
			return insert_vma(mm, end, tail, v->prot);
		}
		if (v->start < start)
			v->end = start;
		else if (v->end > end)
			v->start = end;		/* order is preserved */
		else
			remove_vma(mm, v);
	}
	return true;
}

static bool mm_map(struct mm *mm, uint32_t start, uint32_t end, unsigned prot)
{
	struct vma *v;

	if (start >= end || !mm_unmap(mm, start, end))
		return false;
	/* merge with neighbours of equal protection */
	if (start > 0 && (v = find_vma(mm, start - 1)) != NULL &&
	    v->end == start && v->prot == prot) {
		start = v->start;
		remove_vma(mm, v);
	}
	if ((v = find_vma(mm, end)) != NULL && v->start == end && v->prot == prot) {
		end = v->end;
		remove_vma(mm, v);
	}
	return insert_vma(mm, start, end, prot);
}

/* Returns the height, or -1 if an invariant is broken. */
static int check(const struct avl_node *n, const struct avl_node *parent)
{
	int l, r;

	if (!n)
		return 0;
	if (n->parent != parent)
		return -1;
	l = check(n->child[0], n);
	r = check(n->child[1], n);
	if (l < 0 || r < 0 || l - r > 1 || r - l > 1)
		return -1;
	return n->height == 1 + (l > r ? l : r) ? n->height : -1;
}

#define PAGES 1024u

int main(void)
{
	static struct mm mm;
	static uint8_t shadow[PAGES];	/* reference: protection per page */
	uint32_t rng = 88172645u, h = 0, i, p;
	struct avl_node *n;
	int areas = 0;

	mm_init(&mm);
	for (i = 0; i < 1500; i++) {
		uint32_t first, len;
		unsigned prot;

		rng = rng * 1664525u + 1013904223u;
		first = (rng >> 8) % PAGES;
		len = 1 + (rng >> 20) % (i % 7 == 0 ? 90 : 9);
		if (first + len > PAGES)
			len = PAGES - first;
		prot = (rng >> 28) & 7u;
		if (prot == 0 || prot == PROT_W)
			prot = 0;
		if (!(prot ? mm_map(&mm, first << 12, (first + len) << 12, prot)
			   : mm_unmap(&mm, first << 12, (first + len) << 12)))
			return 2;
		for (p = first; p < first + len; p++)
			shadow[p] = (uint8_t)prot;
		if (check(mm.areas.node, NULL) < 0)
			return 3;
		if (i % 50 != 0)
			continue;
		for (p = 0; p < PAGES; p++) {
			struct vma *v = find_vma(&mm, p << 12);
			unsigned have = v && v->start <= p << 12 ? v->prot : 0;

			if (have != shadow[p])
				return 4;
		}
	}
	for (n = avl_end(&mm.areas, 0); n; n = avl_step(n, 1)) {
		const struct vma *v = to_vma(n);

		h = (h ^ (v->start >> 12)) * 16777619u;
		h = (h ^ (v->end >> 12) ^ v->prot << 24) * 16777619u;
		areas++;
	}
	if (areas != mm.count)
		return 5;
	h ^= (uint32_t)mm.areas.rotations;
	/* empty it from both ends */
	for (i = 0; (n = avl_end(&mm.areas, (int)(i & 1))) != NULL; i++) {
		remove_vma(&mm, to_vma(n));
		if (check(mm.areas.node, NULL) < 0)
			return 6;
	}
	return mm.count ? 7 : 8 + (int)((h ^ h >> 11) % 242u);
}
