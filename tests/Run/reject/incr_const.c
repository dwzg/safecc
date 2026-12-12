/* C17 6.5.2.4p1: ++ on an object that is not modifiable */
int main(void) { const int k = 1; k++; return k; }
