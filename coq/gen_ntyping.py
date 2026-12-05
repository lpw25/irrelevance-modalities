# Regenerate theories/NTyping.v from theories/Typing.v.
# Usage, from this directory:  python3 gen_ntyping.py .
# It copies the inductive block of Typing.v into NTyping.v with the
# judgements renamed (wf -> wfT, ...) and Prop replaced by Type, and every
# rule prefixed with T. It keeps NTyping.v's header and its two conversion
# proofs, regenerating their lists of rules.
import re, sys
root = sys.argv[1]
ty = open(root + '/theories/Typing.v').read()
nt = open(root + '/theories/NTyping.v').read()
# the inductive block of Typing.v: from "Inductive wf" up to "Scheme wf_mut"
i = ty.index('Inductive wf : ctx -> Prop')
j = ty.index('Scheme wf_mut')
block = ty[i:j].rstrip()
names = re.findall(r'^\| (\S+)', block, re.M)
judg = ['wf', 'isty', 'typ', 'tyeq', 'tmeq']
b = block.replace('-> Prop', '-> Type')
for jn in judg:
    b = re.sub(r'\b%s\b' % jn, jn + 'T', b)
b = re.sub(r'^\| (\S+)', lambda m: '| T' + m.group(1), b, flags=re.M)
# header and footer of NTyping.v
hi = nt.index('Inductive wfT')
hj = nt.index('Scheme wfT_rect')
out = nt[:hi] + b + '\n\n' + nt[hj:]
t2p = ' | '.join('eapply Typing.%s; eassumption' % n for n in names)
p2t = ' | '.join('eapply T%s; eassumption' % n for n in names)
out = re.sub(r'(apply tigtt_ind; intros;\n  )\[.*?\]\.', lambda m: m.group(1) + '[ ' + t2p + ' ].', out, flags=re.S)
out = re.sub(r'(destruct H end; constructor;\n  )\[.*?\]\.', lambda m: m.group(1) + '[ ' + p2t + ' ].', out, flags=re.S)
open(root + '/theories/NTyping.v', 'w').write(out)
print(len(names))
