#!/usr/bin/env python3
"""Check the evidence and recompute the finite examples. A fresh Lean build is separate."""
from pathlib import Path
import hashlib
import re
import runpy
import subprocess
import sys

base = Path(__file__).resolve().parent
proofs = base / "lean"
evidence = base / "evidence"
checks = base / "checks"
verifier = runpy.run_path(str(proofs / "verify.py"))
modules = verifier["MODULES"]
require = verifier["require"]
require(__debug__, "Run Python without -O so the numerical checks are enabled.")


def read(path):
    return path.read_text(encoding="utf-8")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def records(path):
    pairs = [line.split("  ", 1) for line in read(path).splitlines()]
    result = {name: digest for digest, name in pairs}
    require(len(pairs) == len(result), "Duplicate hash entry")
    return result


# Hashes and names come from a previous kernel replay. They do not prove a
# theorem. To recheck the proof objects, run the Lean instructions in README.
files = records(evidence / "lean.sha256")
require(set(files) == {m + ".lean" for m in modules}
        == {f.name for f in proofs.glob("*.lean")}, "Module list mismatch")
replayed = read(evidence / "kernel.txt").splitlines()
require(sorted(replayed) == sorted("replaying " + m for m in modules),
        "Incomplete replay list")
names = {"SandpileBall.sandpile_limit_ball": "upstream"}
done = set()
for m in modules:
    f = proofs / (m + ".lean")
    require(sha(f.read_bytes()) == files[f.name], "Source hash mismatch for " + m)
    source = read(f)
    for dep in re.findall(r"^import (\S+)", source, re.M):
        require(dep in done or dep.split(".")[0] in
                {"Std", "Mathlib", "SandpilePercolationBall"},
                f"Unexpected import of {dep} in {m}")
    done.add(m)
    for name, kind in verifier["declarations"](source):
        require(name not in names, "Duplicate declaration " + name)
        names[name] = kind
reports = {}
for match in re.finditer(
        r"^'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        read(evidence / "axioms.txt"), re.M):
    axioms = {k.strip() for k in (match[2] or "").split(",") if k.strip()}
    require(axioms <= verifier["ALLOW"], "Nonstandard axiom for " + match[1])
    require(match[1] not in reports, "Duplicate report for " + match[1])
    reports[match[1]] = axioms
require(set(names) == set(reports), "Recorded declarations differ from the sources")
print(f"Matched {len(files)} modules and {len(names)-1} declarations plus the upstream theorem.")

out = subprocess.check_output(["node", "check.mjs"], cwd=checks, text=True)
require(out == read(evidence / "graphs.txt"), "Attachment certificate mismatch")
print(out, end="")
plots = subprocess.check_output([sys.executable, "-B", "figures.py"], cwd=checks, text=True)
blocks = re.findall(r"\\begin\{figure\}.*?\\end\{figure\}", plots, re.S)
require(len(blocks) == 2, "Expected two generated figures")
hashes = {f"Figure {j}": sha(b.encode("utf-8")) for j, b in zip((1, 3), blocks)}
require(hashes == records(evidence / "figures.sha256"), "Figure source mismatch")
print("Reproduced Figures 1 and 3 of the published version.")
