#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""The time to read long tokens.

For each class of preprocessing tokens (C17 6.4p1), white space and comments, a
text with one short piece 2,000 times is given to `safecc --tokens`, which has to
end within the time limit. Until December 2026 the time grew threefold with each
octal escape sequence in a literal: it could end after each of its digits, and the
lexer kept each possibility (safecc/Front/Lex.lean, "Literals without a choice").
A text whose reading takes time in the square of its length passes; one with a
choice that is not resolved does not end at all.

Usage: scripts/token-time.py [LIMIT]   (seconds, 20)
SAFECC is the compiler to test, if not the one of this tree.
"""
import os
import subprocess
import sys
import tempfile
import time

ESCAPES = ["\\n", "\\0", "\\12", "\\012", "\\x1", "\\x1b", "\\x1bcd", "\\u00e9", "\\U0001F600", "a", "1", "%d", "??/n"]
FRAMES = [("string literal", 'char s[] = "%s";\n'), ("wide string literal", 'int s = sizeof L"%s";\n'),
          ("character constant", "int c = '%s';\n"), ("argument of #", '#define S(x) #x\nchar s[] = S("%s");\n'),
          ("header name", '#if 0\n#include "%s"\n#endif\n')]
CASES = [(name, frame, e) for name, frame in FRAMES for e in ESCAPES]
CASES += [("identifier", "int x%s;\n", e) for e in ["a", "a1", "e", "\\u00e9", "\\U0001F600"]]
CASES += [("pp-number", "#if 0\n1%s\n#endif\n", e) for e in ["1", "e", "e+", "E-", "p+", ".", "1.e", "a", "\\u00e9"]]
CASES += [("comment", "/*%s x*/\n", e) for e in ["*", "/", "**", "/*", "x", "//", "\\\n", "??/\n"]]
CASES += [("line comment", "//%s\n", e) for e in ["x", "/", "/*", "\\\n"]]
CASES += [("punctuators", "%s\n", e) for e in ["+", "-", "<", "<:", "%:", ".", "&&", "<<=", "?:", "??=", "??("]]
CASES += [("tokens", "%s\n", e) for e in ["a ", "1 ", "'a'", '"a"', "a+", "\t", "\n", "\\\n"]]


def main():
    limit = float(sys.argv[1]) if len(sys.argv) > 1 else 20
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    safecc = os.environ.get("SAFECC", os.path.join(root, ".lake/build/bin/safecc"))
    slowest, bad = (0.0, ""), 0
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "t.c")
        for name, frame, piece in CASES:
            with open(path, "w", encoding="utf-8") as f:
                f.write(frame.replace("%s", piece * 2000))
            what = f"{name} of {piece!r}"
            start = time.monotonic()
            try:
                p = subprocess.run([safecc, "--tokens", path], capture_output=True, text=True, timeout=limit)
            except subprocess.TimeoutExpired:
                print(f"tokens  FAIL {what}, 2000 times: no end after {limit:g} s")
                bad += 1
                continue
            if p.returncode != 0:
                print(f"tokens  FAIL {what}, 2000 times: {p.stderr.strip()[:200]}")
                bad += 1
            slowest = max(slowest, (time.monotonic() - start, what))
    if bad:
        sys.exit(1)
    print(f"tokens  ok   {len(CASES)} texts with 2000 short pieces are read, the slowest in {slowest[0]:.1f} s ({slowest[1]})")


if __name__ == "__main__":
    main()
