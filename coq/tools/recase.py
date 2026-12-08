"""Rebuild the case list of a mutual induction over the typing rules.

Usage: python3 tools/recase.py FILE START_MARKER INDENT DEFAULT
  START_MARKER: a string on the line just before the first bullet
  (e.g. 'apply igtt_mut; intros.');
  INDENT: the bullet prefix (e.g. '  - ');
  DEFAULT: tactic text for new rules, with {r} for the rule name.
The old rule order is read from tools/Typing_old.v and the new one from
theories/Typing.v. Bullets are matched to rules by position."""
import re, sys
def rules(path):
    return re.findall(r"(?m)^\| (\w[\w']*)", open(path).read())
f, marker, indent, default = sys.argv[1:5]
old = rules(sys.argv[5] if len(sys.argv) > 5 else "tools/Typing_old.v"); new = rules("theories/Typing.v")
s = open(f).read()
i = s.index(marker); i = s.index("\n", i) + 1
lines = s[i:].split("\n")
bullets = []; cur = None; j = 0
while j < len(lines):
    l = lines[j]
    if l.startswith(indent):
        if cur is not None: bullets.append(cur)
        cur = [l]
    elif cur is not None and (l.startswith(" " * (len(indent))) or l.strip() == "") and not l.strip().startswith(("Qed", "Defined")):
        cur.append(l)
    else:
        break
    j += 1
if cur is not None: bullets.append(cur)
rest = "\n".join(lines[j:])
assert len(bullets) == len(old), (len(bullets), len(old))
bymap = dict(zip(old, bullets))
out = []
for r in new:
    if r in bymap: out.append("\n".join(bymap[r]).rstrip("\n"))
    else: out.append(indent + default.replace("{r}", r) + "  (* new *)")
s = s[:i] + "\n".join(out) + "\n" + rest
open(f, "w").write(s)
print("removed:", [r for r in old if r not in new]); print("added:", [r for r in new if r not in old])
