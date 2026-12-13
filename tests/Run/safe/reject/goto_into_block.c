/* A goto into a block past the initialiser of its object: the object is
   made anew and unassigned (C17 6.2.4p6, 6.8.6.1), and then read. */
int main(void) {
    goto in;
    {
        int x = 5;
    in:
        x++;
        return x;
    }
}
