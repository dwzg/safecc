// SPDX-License-Identifier: MIT
/*
 * ramblk - request based RAM block device with an elevator, simulated
 *
 * The device completes requests from its "interrupt handler", which the
 * main loop calls by hand.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef u64 sector_t;

#define EIO		5
#define ENOMEM		12
#define EBUSY		16
#define EINVAL		22
#define EOPNOTSUPP	95

#define BIT(n)			(1u << (n))
#define min_t(t, a, b)		((t)(a) < (t)(b) ? (t)(a) : (t)(b))
#define container_of(ptr, type, member) \
	((type *)((char *)(ptr) - offsetof(type, member)))

/* ------------------------------------------------------------------ lists */

struct list_head {
	struct list_head *next, *prev;
};

#define LIST_HEAD_INIT(name) { &(name), &(name) }

#define list_entry(ptr, type, member) container_of(ptr, type, member)
#define list_for_each(pos, head) \
	for (pos = (head)->next; pos != (head); pos = pos->next)

static inline void list_init(struct list_head *list)
{
	list->next = list;
	list->prev = list;
}

static inline void list_insert(struct list_head *new, struct list_head *prev,
			       struct list_head *next)
{
	next->prev = new;
	new->next = next;
	new->prev = prev;
	prev->next = new;
}

static inline void list_add_tail(struct list_head *new, struct list_head *head)
{
	list_insert(new, head->prev, head);
}

static inline void list_del(struct list_head *entry)
{
	entry->next->prev = entry->prev;
	entry->prev->next = entry->next;
	list_init(entry);
}

static inline int list_empty(const struct list_head *head)
{
	return head->next == head;
}

/* --------------------------------------------------------------- requests */

#define SECTOR_SHIFT	6
#define SECTOR_SIZE	(1u << SECTOR_SHIFT)
#define NR_SECTORS	64
#define NR_REQUESTS	8
#define MAX_SEGMENT	4

enum req_op {
	REQ_READ,
	REQ_WRITE,
	REQ_DISCARD,
	REQ_FLUSH,
};

#define RQF_BUSY	BIT(0)
#define RQF_FUA		BIT(1)

struct request {
	struct list_head	queuelist;
	enum req_op		op;
	u32			flags;
	sector_t		sector;
	u32			nr_sectors;
	u8			*buffer;
	void			(*end_io)(struct request *rq, int error);
	void			*private;
};

struct ramblk_device;

struct ramblk_ops {
	int	(*open)(struct ramblk_device *dev);
	void	(*release)(struct ramblk_device *dev);
	int	(*transfer)(struct ramblk_device *dev, struct request *rq);
	int	(*flush)(struct ramblk_device *dev);
};

struct ramblk_stats {
	u32	reads, writes, discards, flushes, errors;
	u64	seek;
};

struct ramblk_device {
	const char		*name;
	const struct ramblk_ops	*ops;
	u8			*store;
	sector_t		capacity;
	sector_t		head_pos;
	struct list_head	queue;
	struct list_head	free;
	struct request		pool[NR_REQUESTS];
	struct ramblk_stats	stats;
	int			users;
	u32			bad_sectors;	/* bitmap of the first 32 */
};

static u8 backing[NR_SECTORS * SECTOR_SIZE];

static void copy_bytes(u8 *dst, const u8 *src, size_t n)
{
	while (n--)
		*dst++ = *src++;
}

static struct request *ramblk_get_request(struct ramblk_device *dev)
{
	struct request *rq;

	if (list_empty(&dev->free))
		return NULL;
	rq = list_entry(dev->free.next, struct request, queuelist);
	list_del(&rq->queuelist);
	rq->flags = RQF_BUSY;
	return rq;
}

static void ramblk_put_request(struct ramblk_device *dev, struct request *rq)
{
	rq->flags = 0;
	rq->end_io = NULL;
	rq->private = NULL;
	list_add_tail(&rq->queuelist, &dev->free);
}

/* insert sorted by sector; a flush is a barrier nothing passes */
static void ramblk_queue(struct ramblk_device *dev, struct request *rq)
{
	struct list_head *pos = dev->queue.prev;

	if (rq->op == REQ_FLUSH)
		goto insert;
	for (; pos != &dev->queue; pos = pos->prev) {
		struct request *it = list_entry(pos, struct request, queuelist);

		if (it->op == REQ_FLUSH || it->sector <= rq->sector)
			break;
	}
insert:
	list_insert(&rq->queuelist, pos, pos->next);
}

static int ramblk_submit(struct ramblk_device *dev, enum req_op op,
			 sector_t sector, u32 nr, u8 *buf,
			 void (*end_io)(struct request *, int), void *private)
{
	struct request *rq;

	if (op != REQ_FLUSH) {
		if (!nr || nr > MAX_SEGMENT)
			return -EINVAL;
		if (sector >= dev->capacity || nr > dev->capacity - sector)
			return -EINVAL;
	}
	rq = ramblk_get_request(dev);
	if (!rq)
		return -EBUSY;
	rq->op = op;
	rq->sector = sector;
	rq->nr_sectors = nr;
	rq->buffer = buf;
	rq->end_io = end_io;
	rq->private = private;
	ramblk_queue(dev, rq);
	return 0;
}

/* the device picks up one request per interrupt */
static bool ramblk_irq(struct ramblk_device *dev)
{
	struct request *rq;
	int err;

	if (list_empty(&dev->queue))
		return false;

	rq = list_entry(dev->queue.next, struct request, queuelist);
	list_del(&rq->queuelist);

	switch (rq->op) {
	case REQ_READ:
	case REQ_WRITE:
	case REQ_DISCARD:
		dev->stats.seek += rq->sector > dev->head_pos ?
			rq->sector - dev->head_pos : dev->head_pos - rq->sector;
		dev->head_pos = rq->sector + rq->nr_sectors;
		err = dev->ops->transfer(dev, rq);
		break;
	case REQ_FLUSH:
		err = dev->ops->flush ? dev->ops->flush(dev) : -EOPNOTSUPP;
		break;
	default:
		err = -EINVAL;
		break;
	}

	if (err)
		dev->stats.errors++;
	if (rq->end_io)
		rq->end_io(rq, err);
	ramblk_put_request(dev, rq);
	return true;
}

/* -------------------------------------------------------------- operations */

static int ram_open(struct ramblk_device *dev)
{
	if (dev->users > 0)
		return -EBUSY;
	dev->users++;
	return 0;
}

static void ram_release(struct ramblk_device *dev)
{
	dev->users--;
}

static int ram_transfer(struct ramblk_device *dev, struct request *rq)
{
	u8 *p = dev->store + (rq->sector << SECTOR_SHIFT);
	size_t len = (size_t)rq->nr_sectors << SECTOR_SHIFT;
	u32 i;

	for (i = 0; i < rq->nr_sectors; i++) {
		sector_t s = rq->sector + i;

		if (s < 32 && (dev->bad_sectors & BIT(s)))
			return -EIO;
	}

	switch (rq->op) {
	case REQ_READ:
		copy_bytes(rq->buffer, p, len);
		dev->stats.reads++;
		return 0;
	case REQ_WRITE:
		copy_bytes(p, rq->buffer, len);
		dev->stats.writes++;
		return 0;
	case REQ_DISCARD:
		while (len--)
			*p++ = 0;
		dev->stats.discards++;
		return 0;
	default:
		return -EOPNOTSUPP;
	}
}

static int ram_flush(struct ramblk_device *dev)
{
	dev->stats.flushes++;
	return 0;
}

static const struct ramblk_ops ram_ops = {
	.open		= ram_open,
	.release	= ram_release,
	.transfer	= ram_transfer,
	.flush		= ram_flush,
};

static int ramblk_probe(struct ramblk_device *dev, const char *name,
			sector_t capacity)
{
	int ret, i;

	if (!capacity)
		return -EINVAL;

	dev->name = name;
	dev->ops = &ram_ops;
	list_init(&dev->queue);
	list_init(&dev->free);
	for (i = 0; i < NR_REQUESTS; i++) {
		list_init(&dev->pool[i].queuelist);
		ramblk_put_request(dev, &dev->pool[i]);
	}

	ret = dev->ops->open(dev);
	if (ret)
		return ret;

	if (capacity > NR_SECTORS) {
		ret = -ENOMEM;
		goto err_release;
	}
	dev->store = backing;
	dev->capacity = capacity;
	return 0;

err_release:
	dev->ops->release(dev);
	return ret;
}

/* ------------------------------------------------------------ test client */

struct completion {
	int	done;
	int	error;
	u32	order;
};

static u32 completion_seq;

static void client_end_io(struct request *rq, int error)
{
	struct completion *c = rq->private;

	c->done++;
	c->error = error;
	c->order = c->order * 10 + ++completion_seq % 10;
}

static u32 checksum(const u8 *p, size_t n)
{
	u32 a = 1, b = 0;

	while (n--) {
		a = (a + *p++) % 65521;
		b = (b + a) % 65521;
	}
	return b << 16 | a;
}

int main(void)
{
	static struct ramblk_device rd, big;
	static u8 wbuf[4][2 * SECTOR_SIZE], rbuf[MAX_SEGMENT * SECTOR_SIZE];
	static const sector_t where[4] = { 40, 8, 20, 9 };
	struct completion wc[4] = { { 0, 0, 0 } }, fc = { 0, 0, 0 };
	struct completion rc = { 0, 0, 0 };
	u32 sum, i, j;
	int ret, fails = 0;

	if (ramblk_probe(&big, "big0", 1000) != -ENOMEM || big.users != 0)
		return 1;
	ret = ramblk_probe(&rd, "ram0", NR_SECTORS);
	if (ret)
		return -ret;
	if (rd.ops->open(&rd) != -EBUSY)
		return 2;

	for (i = 0; i < 4; i++)
		for (j = 0; j < sizeof(wbuf[i]); j++)
			wbuf[i][j] = (u8)(i * 57 + j * 3);

	for (i = 0; i < 4; i++) {
		ret = ramblk_submit(&rd, REQ_WRITE, where[i], 2, wbuf[i],
				    client_end_io, &wc[i]);
		if (ret)
			return 3;
	}
	ret = ramblk_submit(&rd, REQ_FLUSH, 0, 0, NULL, client_end_io, &fc);
	if (ret)
		return 4;
	ret = ramblk_submit(&rd, REQ_READ, 8, 4, rbuf, client_end_io, &rc);
	if (ret)
		return 5;

	/* bad arguments and an exhausted pool */
	fails += ramblk_submit(&rd, REQ_READ, 62, 4, rbuf, NULL, NULL) == -EINVAL;
	fails += ramblk_submit(&rd, REQ_READ, 1, 0, rbuf, NULL, NULL) == -EINVAL;
	fails += ramblk_submit(&rd, REQ_DISCARD, 9, 1, NULL, NULL, NULL) == 0;
	fails += ramblk_submit(&rd, REQ_DISCARD, 41, 1, NULL, NULL, NULL) == 0;
	fails += ramblk_submit(&rd, REQ_READ, 1, 1, rbuf, NULL, NULL) == -EBUSY;

	while (ramblk_irq(&rd))
		;
	for (i = 0; i < 4; i++)
		if (wc[i].done != 1 || wc[i].error)
			return 6;

	rd.bad_sectors = BIT(3) | BIT(17);
	ret = ramblk_submit(&rd, REQ_READ, 16, 3, rbuf, client_end_io, &rc);
	while (ramblk_irq(&rd))
		;
	if (ret || rc.done != 2 || rc.error != -EIO || rd.stats.errors != 1)
		return 7;

	sum = checksum(backing, sizeof(backing)) ^ checksum(rbuf, sizeof(rbuf));
	for (i = 0; i < 4; i++)
		sum = sum * 31 + wc[i].order;
	sum = sum * 31 + fc.order;
	sum = sum * 31 + rc.order;
	sum = sum * 31 + (u32)rd.stats.seek + rd.stats.writes * 7 +
	      rd.stats.reads * 5 + rd.stats.discards * 3 + (u32)fails;
	rd.ops->release(&rd);

	sum ^= sum >> 16;
	return (int)((sum ^ sum >> 8) & 0xff) + rd.users;
}
