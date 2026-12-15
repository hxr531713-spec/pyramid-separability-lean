"""Cross-platform project audit. Run directly on Windows or via check_clean.sh."""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BANNED = re.compile(r"\b(?:sorry|admit|axiom|axioms)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = (
    "main_theorem",
    "Pyramid.pyramid_minimum",
    "Pyramid.witness_iff",
    "Pyramid.noise_density",
    "Pyramid.noise_partial",
    "Pyramid.noise_trace",
    "Pyramid.noise_detection",
    "Pyramid.main_theorem",
    "Pyramid.threshold_root",
    "Pyramid.threshold_delta",
    "Pyramid.threshold_moments",
    "Pyramid.ray_unit",
    "Pyramid.orbit_entry",
    "Pyramid.projector_entry",
    "Pyramid.noise_entry",
    "Pyramid.score_real",
    "Pyramid.separator_product",
    "Pyramid.separator_separable",
    "Pyramid.separator_exact",
    "Pyramid.noise_entangled_below",
    "Pyramid.boundary_orbits",
    "Pyramid.boundary_ten",
    "Pyramid.noise_separable_boundary",
    "Pyramid.noise_one_separable",
    "Pyramid.separable_convex",
    "Pyramid.noise_separable_above",
    "Pyramid.noise_separable_iff",
)


def scan():
    """Conservative text policy: comments and strings are also checked."""
    files = [Path("FormalProof.lean"), *sorted(Path("FormalProof").rglob("*.lean"))]
    failed = False
    for path in files:
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = re.sub(r"#print\s+axioms\b", "", line)
            if BANNED.search(line):
                print(f"{path}:{n}: {line.strip()}", file=sys.stderr)
                failed = True
    if failed:
        sys.exit("FAIL: remove proof placeholders or custom axioms.")
    print(f"PASS: scanned {len(files)} Lean files.", flush=True)


def audit():
    # Query each exported result even if source-level print commands are removed.
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], check=True,
        input="import FormalProof.MainTheorem\n" +
              "".join(f"#print axioms {name}\n" for name in THEOREMS),
        stdout=subprocess.PIPE, encoding="utf-8",
    )
    report = result.stdout.strip()
    print(report)
    for name in THEOREMS:
        if f"'{name}' does not depend on any axioms" in report:
            continue
        match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", report)
        if not match:
            sys.exit(f"FAIL: missing or unrecognized axiom report for {name}.")
        extra = {item.strip() for item in match[1].split(",")} - ALLOWED
        if extra:
            sys.exit(f"FAIL: unapproved axioms for {name}: {sorted(extra)}")


def main():
    os.chdir(ROOT)
    scan()
    if subprocess.run(["lake", "--no-build", "build", "+Mathlib:olean"]).returncode:
        sys.exit("Mathlib cache missing or stale. Run: lake exe cache get")
    subprocess.run(["lake", "build"], check=True)
    audit()
    print("PASS: build and axiom audit.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout)
        sys.exit(exc.returncode)
    except OSError as exc:
        sys.exit(str(exc))
