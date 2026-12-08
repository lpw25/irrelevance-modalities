"""Remove the named lemmas (statement through Qed./Defined./Admitted.) from a file.
Usage: python3 tools/cutlemmas.py FILE NAME..."""
import re, sys
f = sys.argv[1]; s = open(f).read()
for n in sys.argv[2:]:
    m = re.search(r"(?m)^(Lemma|Theorem|Corollary|Definition|Fixpoint|Ltac) " + re.escape(n) + r"\b", s)
    if not m: print("not found:", n); continue
    a = m.start()
    e = re.compile(r"(?m)(^\s*(Qed|Defined|Admitted)\.|\.\s*$)")
    if m.group(1) in ("Lemma", "Theorem", "Corollary"):
        mm = re.compile(r"(Qed|Defined|Admitted)\.").search(s, a)
    else:
        mm = re.compile(r"\.\s*\n\s*\n").search(s, a)
    b = mm.end()
    s = s[:a] + s[b:].lstrip("\n")
open(f, "w").write(s)
