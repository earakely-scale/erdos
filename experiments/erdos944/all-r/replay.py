"""Replay the published Erdős 944 proof using this checkout's Lake environment."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PUBLISHED_SHA256 = "8bf7cd0e83463e5f304ad848921c5078d57e8f3411050e705c69a69822abecd5"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="the downloaded Main.lean proof body")
    args = parser.parse_args()
    try:
        body = args.source.read_bytes()
    except OSError as error:
        parser.exit(1, f"{error}\n")
    digest = hashlib.sha256(body).hexdigest()
    if digest != PUBLISHED_SHA256:
        parser.exit(1, f"Unrecognized proof body ({len(body)} bytes, SHA-256 {digest})\n")
    print(f"Published proof body ({len(body)} bytes, SHA-256 {digest})", flush=True)

    template = (HERE / "Replay.lean.in").read_bytes()
    marker = b"-- INSERT PUBLISHED PROOF HERE"
    if template.count(marker) != 1:
        sys.exit("Expected one proof insertion point in Replay.lean.in")
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="erdos944-") as directory:
        source = Path(directory) / "Replay.lean"
        compiled = source.with_suffix(".olean")
        source.write_bytes(template.replace(marker, body))
        try:
            subprocess.run(lean + ["-R", directory, "-o", compiled, source], cwd=REPO, check=True)
            print("Rechecking the compiled proof with the Lean kernel", flush=True)
            subprocess.run(lean + ["--run", HERE / "Audit.lean", compiled], cwd=REPO, check=True)
        except subprocess.CalledProcessError as error:
            return error.returncode
    print(f"PASS in {time.monotonic() - start:.2f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
