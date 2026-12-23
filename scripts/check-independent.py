# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks an export of Lean declarations with nanoda in parts.

Usage: check-independent.py NANODA EXPORT SIZE

In each part SIZE theorems of the export are checked and the others are
axioms with the same names and types. See scripts/check-independent.sh.
Exits with 0 if every part is accepted and the export has no axioms but
those permitted.
"""
import json, os, re, shutil, subprocess, sys, time

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
nanoda, src, size = sys.argv[1], sys.argv[2], int(sys.argv[3])

names, thms, axioms, off = {}, [], [], 0  # thms: (offset, line)
with open(src, "rb") as f:
    for l in f:
        if l.startswith(b'{"thm"'):
            thms.append((off, l))
        elif b'"thm"' in l or b'"axiom"' in l or l.startswith(b'{"in"'):
            d = json.loads(l)
            if "in" in d and "str" in d:
                names[d["in"]] = (d["str"]["pre"], d["str"]["str"])
            elif "in" in d and "num" in d:
                names[d["in"]] = (d["num"]["pre"], str(d["num"].get("i")))
            elif "thm" in d:
                sys.exit("a theorem in a form this script does not know")
            elif "axiom" in d:
                axioms.append(d["axiom"]["name"])
        off += len(l)


def name(i):
    r = []
    while i in names:
        i, s = names[i]
        r.append(s)
    return ".".join(reversed(r))


for a in map(name, axioms):
    if a not in PERMITTED:
        sys.exit(f"the export has the axiom {a}")
if not thms:
    sys.exit("the export has no theorems")


def assumed(l):
    """The theorem of the line as an axiom, in a line of the same length."""
    t = json.loads(l)["thm"]
    a = {"isUnsafe": False, "levelParams": t["levelParams"], "name": t["name"], "type": t["type"]}
    a = json.dumps({"axiom": a}, separators=(",", ":")).encode()
    if len(a) >= len(l):
        sys.exit("a theorem shorter than its statement")
    return a + b" " * (len(l) - 1 - len(a)) + b"\n"


part = src + ".part"
shutil.copyfile(src, part)
with open(part + ".json", "w") as f:
    json.dump({"export_file_path": part, "use_stdin": False, "unsafe_permit_all_axioms": True,
               "unpermitted_axiom_hard_error": False, "nat_extension": True,
               "string_extension": True, "pp_to_stdout": False, "print_success_message": True}, f)

print(f"independent: {off / 1e9:.1f} GB, {len(thms)} theorems, axioms {', '.join(map(name, axioms))}",
      flush=True)
checked = 0
with open(part, "r+b") as f:
    def put(lines):
        for o, l in lines:
            f.seek(o)
            f.write(l)
        f.flush()
    put((o, assumed(l)) for o, l in thms)
    for a in range(0, len(thms), size):
        here = thms[a:a + size]
        put(here)
        n = int(subprocess.run(["grep", "-c", '^{"thm"', part], capture_output=True, text=True).stdout)
        if n != len(here):
            sys.exit(f"the part has {n} theorems and not {len(here)}")
        t = time.time()
        # nanoda recurses deeply; the default stack of 8 MB overflows, and
        # macOS allows no more than this
        r = subprocess.run(["bash", "-c", 'ulimit -s 65520; exec "$0" "$1"', nanoda, part + ".json"],
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        # it accepts an export with no declarations, so its count matters
        m = re.search(r"Checked (\d+) declarations with no typechecker errors", out)
        if r.returncode != 0 or not m or int(m[1]) < len(thms):
            print(f"REJECTED: theorems {a} to {a + len(here)}, from "
                  f"{name(json.loads(here[0][1])['thm']['name'])} (status {r.returncode}):\n{out[-3000:]}")
            sys.exit(1)
        put((o, assumed(l)) for o, l in here)
        checked += len(here)
        print(f"independent: {checked} of {len(thms)} theorems checked ({time.time() - t:.0f} s)", flush=True)
os.remove(part)
if checked != len(thms):
    sys.exit("not every theorem was checked")
