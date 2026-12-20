#!/usr/bin/env python3
"""Compile the density proofs in an empty directory inside the pinned Lake environment."""
from pathlib import Path
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

UPSTREAM = "bdd562e88db5bf18f57a774aa02834962936cec7"
MATHLIB = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
MODULES = [
    "Topplings", "MovingLimit", "Additions", "PrefixLimit",
    "RecordLaw", "ProfileMass", "ProfileDerivative", "ProfilePairing",
    "RemovePole", "Spatial", "SpatialLimit", "PrefixSpatial",
    "Tagged", "Rectangles", "RectangleLimit", "UniformRadius",
    "ProfileShell", "ProfileTime", "RecordContinuity", "Horizon",
    "TimeGrid", "SampleRecord", "JointSteps", "FiringStep",
    "JointCore", "JointLaw", "UniformTest", "Instantaneous",
    "JointLimit", "SpatialErgodic", "ShiftTest", "CubeTest",
    "SmoothTest", "ErgodicTest", "RealBox", "BoxCutoffs",
    "CountTest", "BoxErgodic", "ErgodicCounts", "InnerBox",
    "CompleteCounts", "BoxCounts", "UniqueConstants", "RecordConstants",
    "GrainBox", "GrainCoverage", "GrainInterior", "GrainTest",
    "GrainLimit", "GrainWindow", "BoxDegree", "BoxDensity",
    "PortDuality", "PortAttachments", "PortDensity", "PortShellPaths",
    "PortShellLaw", "PortShellEvents", "PortShellSymmetry", "PortShellApplication",
    "PortShellBonds", "PortClusterQuotient", "PortClusterModel", "PortClusterHoles",
    "PortClusterTriples", "PortClusterPlaquettes", "PortClusterPeierls", "PortClusterExpansion",
    "PortClusterBridge", "PortClusterDegree", "PortShellTranslation", "PortClusterExit",
    "PortClusterProof", "PortClusterMeans", "PortShellComparable", "PortShellSeparate",
    "PortShellIndex", "PortShellPlacement", "PortShellUnique", "PortShellDisjoint",
    "PortShellPack", "PortShellAxes", "PortShellCanonical", "PortShellWindow",
    "PortShellFrequency", "PortShellBudget", "PortShellEdges", "PortShellLoss",
    "PortTimes", "PortOrdinary", "PortTip", "PortExtremalAnalysis",
    "PortExtremalGraph", "PortShellGraph", "PortShellToppled", "PortShellShape",
    "PortShellExcess", "PortShellMatrix", "PortShellPinned", "PortShellCapacity",
    "PortShellLocal", "PortShellRun", "PortShellPartial", "PortShellCorrection",
    "PortShellBulk", "PortShellInjective", "PortShellWindowLimit", "PortShellTotals",
    "PortShellRead", "PortShellObserved", "BallBond", "BallMean",
    "BallGraph", "BallHeights", "BallRun", "BallWindow",
    "BallTranslation", "BallEvents", "BallShell", "BallEdges",
    "BallProbability", "BallCapacity", "BallCounts", "BallTotals",
    "BallBulk", "PortClusterLimits", "PortClusterUpdate", "PortClusterFirst",
    "PortClusterIdentity", "PortClusterDetour", "PortClusterHarris", "PortClusterUnion",
    "PortClusterLower", "PortClusterCycles", "PortClusterIncidence", "PortClusterSquares",
    "PortClusterDelete", "PortClusterExpect", "PortClusterVolume", "PortClusterCorrection",
    "PortClusterRates", "DensityBounds", "DensitySharp", "DensityFinal",
    "DensityEndpoints", "LocalGrain", "LocalOutside", "LocalPoint",
    "LocalRatio", "LocalBox", "LocalBound", "LocalWeak",
    "LocalProposition", "FreeBox", "FreeMeasure", "FreeRiemann",
    "FreeDensity", "FreeUpper", "FreeLower", "FreePoint",
    "FreeLocal",
]
HERE = Path(__file__).resolve().parent
PROJECT = Path.cwd()
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def git_pin(root, revision):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args]).decode().strip()
    require(git("rev-parse", "HEAD") == revision, "Incorrect revision for " + root.name)
    require(not git("status", "--porcelain", "--untracked-files=no"),
            "Tracked changes in " + root.name)
    print(root.name, revision, flush=True)


def run(args, cwd, env):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf-8", errors="replace")
    print(log, end="", flush=True)
    proc.check_returncode()
    require("sorryAx" not in log and "warning:" not in log, "Unclean compilation")
    return log


def declarations(src):
    require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", src),
            "Unreviewed proof dependency")
    stack = []
    for line in src.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        match = re.match(
            r"^(?:@\[.*?\] )?(?:noncomputable )?(theorem|lemma|def|structure|abbrev|inductive|instance)\s+([^\s:{(]+)",
            line)
        if match:
            yield ".".join(stack + [match[2]]), match[1]


def main():
    git_pin(PROJECT, UPSTREAM)
    git_pin(PROJECT / ".lake/packages/mathlib", MATHLIB)
    require(sorted(p.stem for p in HERE.glob("*.lean")) == sorted(MODULES),
            "The extension file list has changed")
    env = os.environ.copy()
    # Resolve relative Lake paths before compiling in the new directory.
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    require("4.35.0-rc2" in run(["lean", "--version"], PROJECT, env), "Wrong Lean")
    with tempfile.TemporaryDirectory(prefix="ball-extensions-") as tmp:
        root = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(root)] + paths)
        names = {"SandpileBall.sandpile_limit_ball": "upstream"}
        imports = []
        deps = {}
        for mod in MODULES:
            file = mod + ".lean"
            f = root / file
            shutil.copyfile(HERE / file, f)
            print(hashlib.sha256(f.read_bytes()).hexdigest(), file, flush=True)
            for name, kind in declarations(f.read_text(encoding="utf-8")):
                require(name not in names, "Duplicate " + name)
                names[name] = kind
            src = f.read_text(encoding="utf-8")
            required = set(re.findall(r"^import (\S+)", src, re.M)) & set(MODULES)
            require(required <= set(deps), "Out of order dependency for " + mod)
            deps[mod] = required
            imports.append("import " + mod)
        # Run independent compilations in parallel only when requested.
        workers = max(1, int(env.get("SANDPILE_JOBS", "1")))
        complete = set()
        pending = MODULES.copy()
        replay = MODULES.copy()
        running = {}
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or running:
                for mod in pending.copy():
                    if len(running) >= workers:
                        break
                    if deps[mod] <= complete:
                        cmd = ["lean", "-j2", "-o", mod + ".olean", mod + ".lean"]
                        running[pool.submit(run, cmd, root, env)] = mod
                        pending.remove(mod)
                require(running, "Circular dependencies")
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in done:
                    f.result()
                    complete.add(running.pop(f))
        probe = root / "CheckAll.lean"
        probe.write_text("\n".join(imports + ["#print axioms " + n for n in names]) + "\n",
                         encoding="utf-8")
        log = run(["lean", "-j2", probe.name], root, env)
        reports = {}
        for match in re.finditer(
                r"'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log):
            deps = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
            require(deps <= ALLOW, "Unexpected axioms for " + match[1] + " " + str(deps - ALLOW))
            reports[match[1]] = deps
        require(set(reports) == set(names), "Missing or unexpected reports " +
                repr(set(reports) ^ set(names)))
        print("Verified", sum(k in ("theorem", "lemma") for k in names.values()),
              "extension theorems among", len(names) - 1, "public declarations",
              "plus the upstream ball theorem", flush=True)
        run(["leanchecker", "--verbose"] + replay, root, env)
        print("Kernel replay completed for", len(replay), "extension modules", flush=True)


if __name__ == "__main__":
    main()
