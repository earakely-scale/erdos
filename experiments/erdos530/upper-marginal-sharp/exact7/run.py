"""Replay the facet census, rule enumerations and rational Bernstein certificates."""
import argparse
import hashlib
import re
import subprocess
import sys
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from facets import classify, support_name
from verify_facets import verify_file

if not __debug__:
    raise RuntimeError("run with assertions enabled")

ANTIHOLE = Path(__file__).resolve().parents[1] / "antihole"


def run_script(log, script, *args, expected_rc=0):
    cmd = [sys.executable, "-B", str(ANTIHOLE / script), *map(str, args)]
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", file=log)
    print(f"{script} rc={result.returncode}", file=log, flush=True)
    if result.returncode != expected_rc:
        raise RuntimeError(f"{script} returned {result.returncode}; see {log.name}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="directory for the three replay logs")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    start = monotonic()
    with (args.output / "census.log").open("w") as log, redirect_stdout(log):
        audit = args.output / "facets.jsonl"
        ordered, cover = classify(7, audit)
        verify_file(audit)
        print(f"census seconds={monotonic() - start:.2f} rc=0")

    # Use the published vertex order so both canonical JSON lists can be
    # compared directly. The remaining inputs come from the computed facets.
    controls = {"Ehfw:1,1,1,1,1,2:2": ("W6", 2070),
                "FUzro:1,1,1,1,1,1,1:2": ("A7", 123060)}
    targets = [support_name(key) for key in ordered]
    assert len(targets) == len(set(targets))
    totals = [0, 0, 0]
    with (args.output / "certificates.log").open("w") as log, TemporaryDirectory() as tmp:
        rules = Path(tmp) / "rules.json"
        for spec in [*controls, *targets]:
            name = "g6:" + spec
            t0 = monotonic()
            print(f"checking {spec}", flush=True)
            print(f"support {spec}", file=log)
            enumeration = run_script(log, "enum_fast.py", name, rules, "--cones")
            raw, classes = map(int, re.search(r" rules=(\d+) classes=(\d+)", enumeration).groups())
            if spec in controls:
                named, expected = controls[spec]
                published = ANTIHOLE / "logs" / f"rules_{named}.json"
                assert raw == expected and published.read_bytes() == rules.read_bytes()
                print(f"{named} matches published canonical rule list byte for byte", file=log)
            digest = hashlib.sha256(rules.read_bytes()).hexdigest()
            check = run_script(log, "bern_fast.py", name, rules, "--dyadic", "--crosscheck")
            verified, cuts = map(int, re.search(r"classes=(\d+) bisections=(\d+)", check).groups())
            assert verified == classes and "ALL VERIFIED\n" in check
            print(f"verified {spec} rules={raw} classes={classes} bisections={cuts} "
                  f"seconds={monotonic()-t0:.2f} rule_sha256={digest}", file=log, flush=True)
            if spec in targets:
                for i, value in enumerate((raw, classes, cuts)):
                    totals[i] += value
            if spec in controls:
                # A true failure for the tightened inequality; the checker prints
                # a realizing a and re-evaluates its corner directly in Fractions.
                negative = run_script(log, "bern_fast.py", name, rules, "19/10",
                                      "--dyadic", expected_rc=1)
                assert "corner violation:" in negative and "NOT ALL VERIFIED" in negative
        print(f"all {len(targets)} additional supports certified directly; "
              f"{len(set(cover.values()))} suffice by spanning transfer", file=log)
        print(f"additional rules={totals[0]} classes={totals[1]} bisections={totals[2]}", file=log)
        print(f"elapsed seconds={monotonic()-start:.2f} rc=0", file=log)


if __name__ == "__main__":
    main()
