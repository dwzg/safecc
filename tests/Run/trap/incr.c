/* Signed overflow of ++ on an object in memory (C17 6.5.2.4p2, 6.5p5). */
int g = 2147483647;
int main(void) { g++; return g & 1; }
