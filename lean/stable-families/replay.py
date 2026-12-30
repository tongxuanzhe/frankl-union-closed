"""Check selected module groups in a fresh directory. Requires Elan, Git and a built Mathlib checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "0383cdfb1fadc615e95807a617506e0a4e8a4707"
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def replay(lib, groups, jobs):
    orders = json.loads((ROOT / "modules.json").read_text(encoding="utf-8-sig"))
    selected = groups or list(orders)
    if not set(selected) <= orders.keys() or jobs < 1:
        raise SystemExit("Use a positive thread count and groups from " + ", ".join(orders))
    rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if rev != REV or (lib / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("Expected Mathlib " + REV + " and " + TOOLCHAIN)
    path = lib / ".lake"
    deps = [path / "build/lib/lean"] + sorted((path / "packages").glob("*/.lake/build/lib/lean"))
    if not deps[0].is_dir():
        raise SystemExit("Build Mathlib or fetch its cache first")
    modules = [name for group in dict.fromkeys(selected) for name in orders[group]]
    with tempfile.TemporaryDirectory(prefix="stable-families-") as work:
        tmp = Path(work)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp] + deps))
        command = ["lean", "+" + TOOLCHAIN]
        print("Mathlib", rev, flush=True)
        subprocess.run(command + ["--version"], cwd=tmp, env=env, check=True)
        total = 0
        for name in modules:
            source = name + ".lean"
            shutil.copyfile(ROOT / source, tmp / source)
            body = (tmp / source).read_text(encoding="utf-8-sig")
            if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", body, re.M):
                raise RuntimeError("Unexpected declaration or tactic in " + source)
            proc = subprocess.run(command + ["-j" + str(jobs), "-o", name + ".olean", source],
                                  cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace")
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if not (tmp / (name + ".olean")).is_file():
                raise RuntimeError("Missing compiled module " + name)
            reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
            count = len(reports) + proc.stdout.count("does not depend on any axioms")
            if count != body.count("#print axioms"):
                raise RuntimeError("Missing axiom reports for " + source)
            for names in reports:
                if not set(re.split(r",\s*", names.strip())) <= ALLOWED:
                    raise RuntimeError("Unexpected axiom report " + names)
            total += count
        print("Checked", len(modules), "modules and", total, "axiom reports")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mathlib", type=Path, help="path to the pinned Mathlib checkout")
    ap.add_argument("groups", nargs="*", help="numeric groups, default all")
    ap.add_argument("-j", type=int, default=2, help="threads per Lean process")
    args = ap.parse_args()
    replay(args.mathlib.resolve(), args.groups, args.j)
