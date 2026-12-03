"""Build and check the Lean formalization accompanying the manuscript."""

from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = (
    "Axioms",
    "Dependencies",
    "StrictCitationBridge",
    "StrictJointSmoothness",
    "SobolevDatumAudit",
    "PaperSignatures",
)
REPLAY = (
    "MajdaGradientBlowup.Proofs.PaperSP",
    "MajdaGradientBlowup.Proofs.Quoted69Adapter",
    "MajdaGradientBlowup.Proofs.Quoted69Final",
    "MajdaGradientBlowup.Proofs.Sobolev69Theorem",
    "MajdaGradientBlowup.Proofs.SobolevDatum",
    "MajdaGradientBlowup.Proofs.SobolevDatumPaper",
    "MajdaGradientBlowup.Proofs.Spacing",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_inputs():
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, relative_path = row.split("  ", 1)
        actual = hashlib.sha256((ROOT / relative_path).read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit(f"Release file differs from SHA256SUMS: {relative_path}")


def run(env, *args, capture=False):
    command = ["lake", *args] if args == ("--version",) else ["lake", "--no-ansi", *args]
    print(" ".join(command), flush=True)
    return subprocess.run(
        command, cwd=ROOT, env=env, capture_output=capture, text=True,
        encoding="utf-8", errors="replace"
    )


def successful(result):
    output = (result.stdout or "") + (result.stderr or "")
    if result.returncode != 0:
        if output:
            print(output, end="")
        raise SystemExit(result.returncode)
    return output


def check_axioms(source, output):
    names = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    observed = dict(re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output))
    for name in names:
        if name in observed:
            actual = {a.strip() for a in observed[name].split(",") if a.strip()}
            if not actual <= STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axioms for {name}: {sorted(actual)}")
        elif f"'{name}' does not depend on any axioms" not in output:
            raise SystemExit(f"Missing axiom report for {name}")
    return len(names)


def main():
    sys.stdout.reconfigure(errors="backslashreplace")
    sys.stderr.reconfigure(errors="backslashreplace")
    check_inputs()
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "2")
    version = successful(run(env, "--version", capture=True)).strip()
    print(version, flush=True)
    if "(Lean version 4.32.0)" not in version:
        raise SystemExit("Use the Lean version in lean-toolchain.")

    successful(run(env, "build", "MajdaGradientBlowup"))
    axioms = 0
    for name in CHECKS:
        relative_path = f"checks/{name}.lean"
        output = successful(run(env, "env", "lean", relative_path, capture=True))
        source = (ROOT / relative_path).read_text(encoding="utf-8-sig")
        axioms += check_axioms(source, output)
        if name == "Dependencies":
            expected = len(re.findall(r"^#check_path ", source, re.MULTILINE))
            seen = len(re.findall(r"(?:PRESENT|ABSENT) MajdaGradientBlowup\.Proofs\.", output))
            if seen != expected:
                raise SystemExit(f"Expected {expected} dependency checks, received {seen}.")
            print(f"{seen} dependency checks passed.", flush=True)
        elif name == "PaperSignatures":
            print(output, end="", flush=True)
    print(f"{axioms} axiom checks passed.", flush=True)

    negative = run(env, "env", "lean", "checks/StrictSobolev.lean", capture=True)
    diagnostic = (negative.stdout or "") + (negative.stderr or "")
    if (negative.returncode != 1 or "Type mismatch" not in diagnostic
            or "theorem31_from_local" not in diagnostic):
        print(diagnostic, end="")
        raise SystemExit("Unexpected result from StrictSobolev.lean")
    print("StrictSobolev: missing local-solvability input rejected as expected.", flush=True)

    output = successful(run(env, "env", "leanchecker", "-v", *REPLAY, capture=True))
    print(output, end="", flush=True)
    replayed = re.findall(r"^replaying (\S+)\s*$", output, re.MULTILINE)
    if set(replayed) != set(REPLAY):
        raise SystemExit(f"Unexpected list of modules replayed: {replayed}")
    check_inputs()
    print("Verification passed under the stated assumptions.", flush=True)


if __name__ == "__main__":
    main()
