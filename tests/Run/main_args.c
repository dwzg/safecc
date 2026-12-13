/* main with parameters (C17 5.1.2.2.1): argc is not negative and
   argv[argc] is a null pointer; main may be called; reaching its end
   returns 0 (5.1.2.2.3). */
static int depth;
int main(int argc, char *argv[]) {
  if (argc < 0 || argv[argc] != 0) return 1;
  if (depth++ < 3) return main(argc, argv) + 5;
}
