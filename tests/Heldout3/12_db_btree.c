/*-------------------------------------------------------------------------
 *
 * btree.c
 *	  B+ tree index over fixed size pages, with variable length payloads
 *	  kept in a slotted heap file.
 *
 * NOTES
 *	  Pages are byte arrays, all integers in them are little endian, so the
 *	  image of the database does not depend on the machine.  There is no
 *	  buffer manager: the "disk" is an array.  Deletion only marks heap
 *	  tuples dead, the index is cleaned by a rebuild.
 *
 *-------------------------------------------------------------------------
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <limits.h>

#define PAGE_SIZE			128
#define MAX_PAGES			160
#define INVALID_PAGE		0xFFFF

typedef uint16_t PageNo;
typedef uint32_t Key;
typedef uint8_t *Page;

typedef struct TupleId
{
	PageNo		page;
	uint16_t	slot;
} TupleId;

typedef enum PageType
{
	PAGE_FREE = 0,
	PAGE_HEAP = 1,
	PAGE_LEAF = 2,
	PAGE_INNER = 3
} PageType;

typedef enum DbStatus
{
	DB_OK,
	DB_NOT_FOUND,
	DB_DUPLICATE,
	DB_FULL
} DbStatus;

typedef struct Database
{
	uint8_t		disk[MAX_PAGES][PAGE_SIZE];
	PageNo		npages;
	PageNo		root;
	PageNo		heap_tail;
	unsigned	splits;
} Database;

/*
 * Page header, 8 bytes:
 *		0	type
 *		1	unused
 *		2	number of entries
 *		4	next page (leaf, heap)
 *		6	first child (inner), start of the tuple area (heap)
 */
#define HDR_SIZE			8
#define OFF_TYPE			0
#define OFF_COUNT			2
#define OFF_NEXT			4
#define OFF_AUX				6

/* index entries: key 4, then page 2 and slot 2 (leaf) or child 2, pad 2 */
#define ENTRY_SIZE			8
#define ENTRY_OFF(i)		(HDR_SIZE + (i) * ENTRY_SIZE)
#define MAX_ENTRIES			((PAGE_SIZE - HDR_SIZE) / ENTRY_SIZE)

/* heap slots grow up from the header, tuples grow down from the end */
#define SLOT_OFF(i)			(HDR_SIZE + (i) * 4)
#define SLOT_DEAD			0

static uint16_t
get2(const uint8_t *p)
{
	return (uint16_t) (p[0] | (p[1] << 8));
}

static void
put2(uint8_t *p, unsigned v)
{
	p[0] = (uint8_t) (v & 0xFF);
	p[1] = (uint8_t) ((v >> 8) & 0xFF);
}

static uint32_t
get4(const uint8_t *p)
{
	return get2(p) | ((uint32_t) get2(p + 2) << 16);
}

static void
put4(uint8_t *p, uint32_t v)
{
	put2(p, v & 0xFFFF);
	put2(p + 2, v >> 16);
}

static Page
page_get(Database *db, PageNo no)
{
	return db->disk[no];
}

static PageNo
page_alloc(Database *db, PageType type)
{
	PageNo		no;
	Page		page;

	if (db->npages >= MAX_PAGES)
		return INVALID_PAGE;
	no = db->npages++;
	page = page_get(db, no);
	for (int i = 0; i < PAGE_SIZE; i++)
		page[i] = 0;
	page[OFF_TYPE] = (uint8_t) type;
	put2(page + OFF_NEXT, INVALID_PAGE);
	put2(page + OFF_AUX, type == PAGE_HEAP ? PAGE_SIZE : INVALID_PAGE);
	return no;
}

/* ----------------------------------------------------------------
 *						heap file
 * ----------------------------------------------------------------
 */

static DbStatus
heap_insert(Database *db, const uint8_t *data, uint16_t len, TupleId *tid)
{
	Page		page = page_get(db, db->heap_tail);
	unsigned	nslots = get2(page + OFF_COUNT);
	unsigned	upper = get2(page + OFF_AUX);

	if (SLOT_OFF(nslots + 1) + len > upper)
	{
		PageNo		no = page_alloc(db, PAGE_HEAP);

		if (no == INVALID_PAGE)
			return DB_FULL;
		put2(page + OFF_NEXT, no);
		db->heap_tail = no;
		page = page_get(db, no);
		nslots = 0;
		upper = PAGE_SIZE;
	}
	upper -= len;
	for (unsigned i = 0; i < len; i++)
		page[upper + i] = data[i];
	put2(page + SLOT_OFF(nslots), upper);
	put2(page + SLOT_OFF(nslots) + 2, len);
	put2(page + OFF_COUNT, nslots + 1);
	put2(page + OFF_AUX, upper);
	tid->page = db->heap_tail;
	tid->slot = (uint16_t) nslots;
	return DB_OK;
}

static const uint8_t *
heap_fetch(Database *db, TupleId tid, uint16_t *len)
{
	Page		page = page_get(db, tid.page);
	unsigned	off = get2(page + SLOT_OFF(tid.slot));

	if (off == SLOT_DEAD)
		return NULL;
	*len = get2(page + SLOT_OFF(tid.slot) + 2);
	return page + off;
}

/* ----------------------------------------------------------------
 *						index
 * ----------------------------------------------------------------
 */

/* number of entries with a key < (or <=) the given one */
static int
index_search(Page page, Key key, bool inclusive)
{
	int			lo = 0;
	int			hi = get2(page + OFF_COUNT);

	while (lo < hi)
	{
		int			mid = lo + (hi - lo) / 2;
		Key			k = get4(page + ENTRY_OFF(mid));

		if (k < key || (inclusive && k == key))
			lo = mid + 1;
		else
			hi = mid;
	}
	return lo;
}

static PageNo
inner_child(Page page, int idx)
{
	return idx == 0 ? get2(page + OFF_AUX) : get2(page + ENTRY_OFF(idx - 1) + 4);
}

static void
entry_insert(Page page, int at, Key key, unsigned a, unsigned b)
{
	int			n = get2(page + OFF_COUNT);

	for (int i = ENTRY_OFF(n) - 1; i >= ENTRY_OFF(at); i--)
		page[i + ENTRY_SIZE] = page[i];
	put4(page + ENTRY_OFF(at), key);
	put2(page + ENTRY_OFF(at) + 4, a);
	put2(page + ENTRY_OFF(at) + 6, b);
	put2(page + OFF_COUNT, (unsigned) n + 1);
}

typedef struct SplitResult
{
	bool		happened;
	Key			separator;
	PageNo		right;
} SplitResult;

/*
 * Split a full page in the middle.  In a leaf the separator stays in the
 * right page, in an inner page it moves up.
 */
static DbStatus
page_split(Database *db, PageNo no, SplitResult *res)
{
	Page		left = page_get(db, no);
	PageType	type = (PageType) left[OFF_TYPE];
	int			n = get2(left + OFF_COUNT);
	int			keep = n / 2;
	int			from = keep;
	PageNo		rno = page_alloc(db, type);
	Page		right;

	if (rno == INVALID_PAGE)
		return DB_FULL;
	right = page_get(db, rno);
	res->happened = true;
	res->separator = get4(left + ENTRY_OFF(keep));
	res->right = rno;

	if (type == PAGE_INNER)
	{
		put2(right + OFF_AUX, get2(left + ENTRY_OFF(keep) + 4));
		from++;
	}
	else
	{
		put2(right + OFF_NEXT, get2(left + OFF_NEXT));
		put2(left + OFF_NEXT, rno);
	}
	for (int i = from; i < n; i++)
	{
		const uint8_t *e = left + ENTRY_OFF(i);

		entry_insert(right, i - from, get4(e), get2(e + 4), get2(e + 6));
	}
	put2(left + OFF_COUNT, (unsigned) keep);
	db->splits++;
	return DB_OK;
}

static DbStatus
insert_recurse(Database *db, PageNo no, Key key, TupleId tid, SplitResult *res)
{
	Page		page = page_get(db, no);
	DbStatus	st;
	int			at;

	res->happened = false;
	if (page[OFF_TYPE] == PAGE_LEAF)
	{
		at = index_search(page, key, false);
		if (at < get2(page + OFF_COUNT) && get4(page + ENTRY_OFF(at)) == key)
			return DB_DUPLICATE;
		entry_insert(page, at, key, tid.page, tid.slot);
	}
	else
	{
		SplitResult child;

		at = index_search(page, key, true);
		st = insert_recurse(db, inner_child(page, at), key, tid, &child);
		if (st != DB_OK || !child.happened)
			return st;
		entry_insert(page, at, child.separator, child.right, 0);
	}
	if (get2(page + OFF_COUNT) == MAX_ENTRIES)
		return page_split(db, no, res);
	return DB_OK;
}

static DbStatus
index_insert(Database *db, Key key, TupleId tid)
{
	SplitResult res;
	DbStatus	st = insert_recurse(db, db->root, key, tid, &res);

	if (st == DB_OK && res.happened)
	{
		PageNo		no = page_alloc(db, PAGE_INNER);
		Page		page;

		if (no == INVALID_PAGE)
			return DB_FULL;
		page = page_get(db, no);
		put2(page + OFF_AUX, db->root);
		entry_insert(page, 0, res.separator, res.right, 0);
		db->root = no;
	}
	return st;
}

typedef struct Cursor
{
	Database   *db;
	PageNo		leaf;
	int			pos;
} Cursor;

static void
cursor_seek(Cursor *cur, Database *db, Key key)
{
	PageNo		no = db->root;
	Page		page = page_get(db, no);

	while (page[OFF_TYPE] == PAGE_INNER)
	{
		no = inner_child(page, index_search(page, key, true));
		page = page_get(db, no);
	}
	cur->db = db;
	cur->leaf = no;
	cur->pos = index_search(page, key, false);
}

static bool
cursor_next(Cursor *cur, Key *key, TupleId *tid)
{
	while (cur->leaf != INVALID_PAGE)
	{
		Page		page = page_get(cur->db, cur->leaf);

		if (cur->pos < get2(page + OFF_COUNT))
		{
			const uint8_t *e = page + ENTRY_OFF(cur->pos++);

			*key = get4(e);
			tid->page = get2(e + 4);
			tid->slot = get2(e + 6);
			return true;
		}
		cur->leaf = get2(page + OFF_NEXT);
		cur->pos = 0;
	}
	return false;
}

/* ----------------------------------------------------------------
 *						table operations
 * ----------------------------------------------------------------
 */

static void
db_init(Database *db)
{
	db->npages = 0;
	db->splits = 0;
	db->heap_tail = page_alloc(db, PAGE_HEAP);
	db->root = page_alloc(db, PAGE_LEAF);
}

static DbStatus
db_lookup(Database *db, Key key, TupleId *tid)
{
	Cursor		cur;
	Key			found;

	cursor_seek(&cur, db, key);
	if (!cursor_next(&cur, &found, tid) || found != key)
		return DB_NOT_FOUND;
	return DB_OK;
}

static DbStatus
db_put(Database *db, Key key, const uint8_t *data, uint16_t len)
{
	TupleId		tid;
	DbStatus	st;

	if (db_lookup(db, key, &tid) == DB_OK)
		return DB_DUPLICATE;
	st = heap_insert(db, data, len, &tid);
	return st == DB_OK ? index_insert(db, key, tid) : st;
}

static DbStatus
db_delete(Database *db, Key key)
{
	TupleId		tid;

	if (db_lookup(db, key, &tid) != DB_OK)
		return DB_NOT_FOUND;
	if (get2(page_get(db, tid.page) + SLOT_OFF(tid.slot)) == SLOT_DEAD)
		return DB_NOT_FOUND;
	put2(page_get(db, tid.page) + SLOT_OFF(tid.slot), SLOT_DEAD);
	return DB_OK;
}

/* select sum(length(payload) + payload[0]) where key between lo and hi */
static uint32_t
db_scan(Database *db, Key lo, Key hi, int *rows)
{
	Cursor		cur;
	Key			key;
	TupleId		tid;
	uint32_t	sum = 0;

	*rows = 0;
	cursor_seek(&cur, db, lo);
	while (cursor_next(&cur, &key, &tid) && key <= hi)
	{
		uint16_t	len;
		const uint8_t *data = heap_fetch(db, tid, &len);

		if (data == NULL)
			continue;
		sum += len + data[0];
		++*rows;
	}
	return sum;
}

int
main(void)
{
	static Database db;
	uint8_t		row[24];
	Key			key = 1;
	uint32_t	expect = 0;
	uint32_t	sum;
	int			rows;
	int			n = 0;

	db_init(&db);

	/* 3 generates the group modulo 257, so 200 different keys in a mix */
	for (int i = 0; i < 200; i++)
	{
		uint16_t	len = (uint16_t) (4 + key % 17);

		for (int j = 0; j < len; j++)
			row[j] = (uint8_t) (key * 7 + (Key) j);
		if (db_put(&db, key * 1000, row, len) != DB_OK)
			return 1;
		if (key >= 50 && key <= 150 && key % 5 != 0)
		{
			expect += len + row[0];
			n++;
		}
		key = key * 3 % 257;
	}
	if (db_put(&db, 81 * 1000, row, 4) != DB_DUPLICATE)
		return 2;

	for (key = 5; key < 257; key += 5)
		(void) db_delete(&db, key * 1000);
	if (db_delete(&db, 1234) != DB_NOT_FOUND)
		return 3;

	sum = db_scan(&db, 50000, 150000, &rows);
	if (sum != expect || rows != n)
		return 4;
	sum += db_scan(&db, 0, UINT32_MAX, &rows);
	if (page_get(&db, db.root)[OFF_TYPE] != PAGE_INNER)
		return 5;
	return (int) ((sum + (uint32_t) rows * 3 + db.splits * 11 + db.npages) & 0xFF);
}
