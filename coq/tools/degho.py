"""Mechanical renamings for the ghost-free rule set (one predicate).

Usage: python3 tools/degho.py FILE...   (rewrites in place, once per file)

- drops the predicate argument of erestr, haspred, topen, tbox, tunbox,
  tclosed, tcbox, tletbox, tH, boxinst; kpred P _ becomes kP;
- drops unused P/Q binders from lemma headers, recording the dropped
  positions in tools/dropped.json;
- at application sites of constructors and recorded lemmas, removes the
  argument at the dropped positions when it is written as _ or Pc/Pe.
Files are marked with (* degho-done *) and not processed twice."""
import re, sys, json, os

REG = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "dropped.json")
REGISTRY = json.load(open(REG)) if os.path.exists(REG) else {}

ARG = r"(?:\w+|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|_)"

# constructors that lost their predicate argument: name -> removed positions
DROPPED = {
  "hp_here": [0], "hp_var": [3], "hp_restr": [0, 2], "hp_crisp": [3], "hp_lock": [2],
  "look_restr": [0], "cl_restr": [0], "wf_restr": [1],
  "isty_wkr": [1], "isty_discharge": [1], "ty_wkr": [1], "ty_discharge": [1],
  "tyeq_wkr": [1], "tyeq_discharge": [1], "eq_wkr": [1], "eq_discharge": [1],
  "ty_openform": [1], "ty_box": [1], "ty_unbox": [1], "ty_closedform": [1], "ty_cbox": [1],
  "ty_letbox": [1], "open_beta": [1], "open_eta": [1], "closed_beta": [1],
  "cong_box": [1], "cong_unbox": [1], "cong_closed": [1], "cong_cbox": [1], "cong_letbox": [1],
  "H_beta": [1], "H_beta_refl": [1],
}

def binder_names(args):
    names = []; i = 0; a = args
    while i < len(a):
        c = a[i]
        if c.isspace(): i += 1; continue
        if c in "({[":
            close = {"(": ")", "{": "}", "[": "]"}[c]; depth = 0; j = i
            while j < len(a):
                if a[j] == c: depth += 1
                elif a[j] == close:
                    depth -= 1
                    if depth == 0: break
                j += 1
            grp = a[i+1:j]
            if c == "(" and ":" in grp:
                names += grp.split(":")[0].split()
            i = j + 1; continue
        m = re.match(r"[\w']+", a[i:])
        if m: names.append(m.group(0)); i += len(m.group(0)); continue
        i += 1
    return names

HDR = re.compile(r"(?m)^(\s*(?:Lemma|Theorem|Corollary|Fact|Remark|Definition|Fixpoint)\s+[\w']+)([^:]*?)(\s:\s)(.*?)(\.\s*$)", re.S)

def drop_unused_binders(s):
    out = []; pos = 0
    for m in HDR.finditer(s):
        head, args, colon, stmt, end = m.groups()
        names = binder_names(args); name = head.split()[-1]
        removed = [i for i, n in enumerate(names) if n in ("P", "Q") and not re.search(r"\b" + n + r"\b", stmt)]
        newargs = args
        if removed:
            REGISTRY[name] = removed
            for i in sorted(removed, reverse=True):
                v = names[i]
                newargs = re.sub(r"\s(?<![\w'])" + v + r"(?![\w'])", "", newargs, count=1)
        out.append(s[pos:m.start()]); out.append(head + newargs + colon + stmt + end); pos = m.end()
    out.append(s[pos:])
    return "".join(out)

def fix_applications(s):
    allc = dict(REGISTRY); allc.update(DROPPED)
    for c, idxs in allc.items():
        need = max(idxs) + 1
        def f(m):
            toks = m.group(1).split()
            if len(toks) >= need:
                toks = [t for i, t in enumerate(toks) if i not in idxs]
            return c + "".join(" " + t for t in toks) + m.group(2)
        s = re.sub(r"(?<![\w'.])" + re.escape(c) + r"((?:\s+(?:_|Pc|Pe|P|Q))+)(?=[\s)\];,.]|$)()", f, s)
    return s

def degho(s):
    s = re.sub(r"\berestr\s+(?:Pc|Pe|P|Q|_)\b", "erestr", s)
    s = re.sub(r"\(erestr\)", "erestr", s)
    s = re.sub(r"\bhaspred\s+(" + ARG + r")\s+(?:Pc|Pe|P|Q|_)\b", r"haspred \1", s)
    for c in ["topen", "tbox", "tunbox", "tclosed", "tcbox", "tletbox", "tH", "boxinst"]:
        s = re.sub(r"\b" + c + r"\s+(?:Pc|Pe|P|_)\b", c, s)
    s = re.sub(r"\(kpred\s+(?:Pc|Pe|P|_)\s+" + ARG + r"\)", "kP", s)
    s = re.sub(r"\bkpred\s+(?:Pc|Pe|P|_)\s+" + ARG, "kP", s)
    s = re.sub(r"forall\s+P\s+Q\s*,\s*", "", s)
    s = re.sub(r"forall\s+[PQ]\s*,\s*(?=haspred)", "", s)
    s = s.replace("intros P HP.", "intros HP.").replace("intros Q HQ.", "intros HQ.")
    s = re.sub(r"\b(Hp[A-Za-z0-9']*) _ (?=[A-Za-z(])", r"\1 ", s)
    s = re.sub(r"\{ intros HQ\. destruct \(haspred_restr_cases _ _ _ HQ\) as \[[^\n]*\n(?:\s*\+[^\n]*\n){2}\s*\+[^\n]*\}", "{ intros _. first [constructor | assumption]. }", s)
    s = s.replace("- intros HQ. apply Hp. constructor. assumption.", "- intros HQ. apply Hp. constructor; assumption.")
    s = s.replace("intros P HP;", "intros HP;").replace("intros Q HQ;", "intros HQ;")
    s = re.sub(r"\bty_Hc\b", "ty_H", s); s = re.sub(r"\bcong_Hc\b", "cong_H", s)
    return s

def process(t):
    if "(* degho-done *)" in t: return t
    u = drop_unused_binders(degho(t))
    u = fix_applications(u)
    u = re.sub(r"(?<=[\w_'])\s+(?:Pc|Pe)(?=[\s)])", "", u)   # stray explicit predicate arguments
    return u + "\n(* degho-done *)\n"

if __name__ == "__main__":
    for f in sys.argv[1:]:
        t = open(f).read(); u = process(t)
        if t != u: open(f, "w").write(u)
    json.dump(REGISTRY, open(REG, "w"), indent=0, sort_keys=True)
