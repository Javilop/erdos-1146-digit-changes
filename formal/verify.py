#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Audit.dyadic_mod_three
Audit.dyadic_gap
Audit.numerator_transfer
Audit.site_transfer
Audit.scale_ratio
Audit.band_spread
Audit.charge_sum
Audit.close_recurrence
Audit.short_side
Audit.small_charge
Audit.absorb_bands
Audit.tied_minimum
Audit.fixed_gap
Audit.cover_gaps'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-E", "hasSorry", "-Dformat.width=1000000", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=420)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("cutoff", "r < 8192*p", "r < 4096*p"),
    ("edge-cost", "≤ 16384*p*F", "≤ 8192*p*F"),
    ("recurrence-constants", "D ^ (B+1)", "D ^ B"),
    ("minimum-tie", "i ≠ j ∧ padicValRat", "i = j ∧ padicValRat"),
    ("signed-gap", "v i - v j =", "v j - v i ="),
    ("anchors", "X.card * (d+e+2)", "X.card * (d+e+1)"),
    ("mod-three", "% 3 ≠ 0", "% 3 = 0"),
    ("dyadic", "+ 1 ≤ 24 * |n|", "+ 2 ≤ 24 * |n|"),
    ("perturbation", "24 * |e| <", "12 * |e| <"),
    ("site", "3^(v+j) - z", "3^(v+j+1) - z"),
    ("scale", ": S ≤ (p+1)*p*K*R", ": S ≤ p*p*K*R"),
    ("band", "j ≤ i + d + e + 1", "j ≤ i + d + e"),
    ("charge", "≤ 2 * c * D^B * F", "≤ c * D^B * F"),
    ("closure", "U ≤ D^(B+1) * F", "U ≤ D^B * F"),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
