/* Splitting a line into words: the number of words, the longest one, and
   the line with the first letter of each word in upper case. */
static int is_space(char c) { return c == ' ' || c == '\t' || c == '\n'; }

static char to_upper(char c) { return c >= 'a' && c <= 'z' ? (char)(c - 'a' + 'A') : c; }

int main(void) {
  char line[] = "  the C programming language\tsecond edition \n";
  int words = 0, longest = 0, current = 0, caps = 0;
  int in_word = 0;
  for (int i = 0; line[i] != '\0'; i++) {
    if (is_space(line[i])) {
      in_word = 0;
      current = 0;
    } else {
      if (!in_word) {
        words++;
        line[i] = to_upper(line[i]);
      }
      in_word = 1;
      if (++current > longest) longest = current;
    }
  }
  for (int i = 0; line[i] != '\0'; i++)
    if (line[i] >= 'A' && line[i] <= 'Z') caps++;
  return words * 100 % 256 + longest * 10 + caps;
}
