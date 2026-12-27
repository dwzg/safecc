/*
 * Lecture 7: Binary search trees
 *
 * A binary search tree is either empty (NULL) or a node with a key, a
 * left subtree whose keys are all smaller, and a right subtree whose
 * keys are all larger.
 *
 * In this example we do not use malloc.  All nodes come from an array,
 * and deleted nodes go onto a "free list" so that they can be reused.
 */

#include <stddef.h>
#include <stdbool.h>

#define MAX_NODES 64

typedef struct Node {
    int key;
    struct Node *left;
    struct Node *right;
} Node;

/* ---------- memory for the nodes ---------- */

static Node pool[MAX_NODES];
static int poolUsed = 0;
static Node *freeList = NULL;    /* linked through the left pointer */

static Node *newNode(int key)
{
    Node *n;

    if (freeList != NULL) {      /* first choice: reuse an old node */
        n = freeList;
        freeList = freeList->left;
    } else if (poolUsed < MAX_NODES) {
        n = &pool[poolUsed];
        poolUsed++;
    } else {
        return NULL;             /* out of memory */
    }
    n->key = key;
    n->left = NULL;
    n->right = NULL;
    return n;
}

static void freeNode(Node *n)
{
    n->left = freeList;
    freeList = n;
}

/* ---------- the basic operations ---------- */

/* insert: returns the root of the changed tree.  Duplicates are ignored. */
Node *insert(Node *root, int key)
{
    if (root == NULL)
        return newNode(key);
    if (key < root->key)
        root->left = insert(root->left, key);
    else if (key > root->key)
        root->right = insert(root->right, key);
    return root;
}

/* contains: the iterative version, because it is just as simple. */
bool contains(const Node *root, int key)
{
    while (root != NULL && root->key != key) {
        if (key < root->key)
            root = root->left;
        else
            root = root->right;
    }
    return root != NULL;
}

/*
 * removeKey: there are three cases.
 *   1. The node has no left child:  the right child takes its place.
 *   2. The node has no right child: the left child takes its place.
 *   3. It has both: copy the smallest key of the right subtree into the
 *      node, then remove that key from the right subtree.
 */
Node *removeKey(Node *root, int key)
{
    if (root == NULL)
        return NULL;

    if (key < root->key) {
        root->left = removeKey(root->left, key);
    } else if (key > root->key) {
        root->right = removeKey(root->right, key);
    } else if (root->left == NULL) {
        Node *child = root->right;
        freeNode(root);
        return child;
    } else if (root->right == NULL) {
        Node *child = root->left;
        freeNode(root);
        return child;
    } else {
        Node *smallest = root->right;
        while (smallest->left != NULL)
            smallest = smallest->left;
        root->key = smallest->key;
        root->right = removeKey(root->right, smallest->key);
    }
    return root;
}

/* ---------- measuring a tree ---------- */

int size(const Node *root)
{
    if (root == NULL)
        return 0;
    return 1 + size(root->left) + size(root->right);
}

int height(const Node *root)
{
    int hl, hr;

    if (root == NULL)
        return 0;
    hl = height(root->left);
    hr = height(root->right);
    return 1 + (hl > hr ? hl : hr);
}

/*
 * isBST: a common mistake is to compare each node only with its children.
 * The whole subtree has to lie between the limits.  NULL means "no limit".
 */
bool isBST(const Node *root, const int *low, const int *high)
{
    if (root == NULL)
        return true;
    if (low != NULL && root->key <= *low)
        return false;
    if (high != NULL && root->key >= *high)
        return false;
    return isBST(root->left, low, &root->key)
        && isBST(root->right, &root->key, high);
}

/* ---------- traversals ---------- */

/* An in-order traversal visits the keys in increasing order. */
void inOrder(const Node *root, int out[], int *n)
{
    if (root != NULL) {
        inOrder(root->left, out, n);
        out[*n] = root->key;
        (*n)++;
        inOrder(root->right, out, n);
    }
}

/* Level order needs a queue instead of recursion. */
int levelOrder(const Node *root, int out[])
{
    const Node *queue[MAX_NODES];
    int front = 0, back = 0, n = 0;

    if (root != NULL)
        queue[back++] = root;
    while (front < back) {
        const Node *current = queue[front++];
        out[n++] = current->key;
        if (current->left != NULL)
            queue[back++] = current->left;
        if (current->right != NULL)
            queue[back++] = current->right;
    }
    return n;
}

/* ---------- demonstration ---------- */

int main(void)
{
    int keys[] = { 50, 30, 70, 20, 40, 60, 80, 35, 45, 65, 30, 10 };
    int numKeys = sizeof(keys) / sizeof(keys[0]);
    int sorted[MAX_NODES], byLevel[MAX_NODES];
    int n = 0, i, answer = 0;
    Node *root = NULL;

    for (i = 0; i < numKeys; i++)
        root = insert(root, keys[i]);

    if (size(root) != 11)          /* 30 was inserted twice */
        return 1;
    if (!contains(root, 65) || contains(root, 66))
        return 2;

    root = removeKey(root, 20);    /* one child     */
    root = removeKey(root, 30);    /* two children  */
    root = removeKey(root, 50);    /* the root      */
    root = removeKey(root, 99);    /* not there     */
    root = insert(root, 55);       /* reuses a node */

    if (!isBST(root, NULL, NULL))
        return 3;

    inOrder(root, sorted, &n);
    for (i = 1; i < n; i++)
        if (sorted[i - 1] >= sorted[i])
            return 4;

    if (levelOrder(root, byLevel) != n)
        return 5;
    for (i = 0; i < n; i++)
        answer += (i + 1) * byLevel[i] - sorted[i];

    return (answer + 10 * height(root) + poolUsed) % 256;
}
