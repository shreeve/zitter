#!/usr/bin/env python3
"""Check that every Lean name cited in the docs is declared in Zitter/.

Names are taken from backticks in README.md and THEOREMS.md and from \\lean{...} in
paper/*.tex; a backticked token counts as a name when it looks like a Lean identifier
with an underscore or a lowercase-then-uppercase letter, which skips math such as `p = m v`.
Run from the repository root: python3 scripts/check_names.py
"""
import glob
import re
import sys

src = "\n".join(open(f, encoding="utf-8").read() for f in glob.glob("Zitter/*.lean"))
decl = set(re.findall(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|macro|syntax)\s+([^\s(:{\[]+)",
    src, re.M))
decl |= {d.split(".")[-1] for d in decl}
decl |= set(re.findall(r'macro "([^"]+)"', src))
external = {"CliffordAlgebra", "spinGroup", "HasDerivAt", "lake", "propext", "Quot.sound",
            "Classical.choice", "sorry", "lienard", "diracDarwin"}

cited = {}
for doc in ("README.md", "THEOREMS.md"):
    for tok in re.findall(r"`([^`\n]+)`", open(doc, encoding="utf-8").read()):
        if len(tok) > 4 and re.fullmatch(r"[A-Za-z0-9α-ωΑ-Ωₐ-ₜ₀-₉'.]+(_[A-Za-zα-ωΑ-Ω0-9₀-₉'.]+)+|[a-z][a-z0-9]*[A-Z][A-Za-z0-9_'.]*", tok):
            cited.setdefault(tok, doc)
for doc in sorted(glob.glob("paper/*.tex")):
    for tok in re.findall(r"\\lean\{([^}]*)\}", open(doc, encoding="utf-8").read()):
        if not tok.startswith("\\"):  # skip the \lean definition in the preamble
            cited.setdefault(tok, doc)

missing = sorted(n for n in cited if n not in decl and n not in external
                 and n.split(".")[-1] not in decl)
for n in missing:
    print(f"{cited[n]}: `{n}` is not declared in Zitter/")
print(f"{len(cited)} cited names checked, {len(missing)} missing")
sys.exit(1 if missing else 0)
