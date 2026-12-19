"""reach2.py job/part with census.alpha_w replaced by the exact alpha_w_fast of reach2_atoms_ckpt.py (same numbers,
see `python3 -B reach2_atoms_ckpt.py selftest`), so the output text is unchanged but sparse ~80-vertex atoms no longer
stall the weighted-stability bound. Accepted scripts are imported, not edited.
Usage: python3 -B reach2_fast.py job ROW L1 TABLE | part ROW L1 TABLE K   (prints what `reach2.py job|part ...` prints)
       python3 -B reach2_fast.py parts ROW L1 TABLE   (run_reach2.sh's parts scheme: blocks 0..10 in reach2_runs/parts/
         with run_reach2.sh's input stamp, so a block made by either path is kept; a job's blocks are joined into reach2_runs/ROW_L1_TABLE.log; timings go to stderr)"""
import hashlib, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import reach2_atoms_ckpt
census.alpha_w = reach2_atoms_ckpt.alpha_w_fast
import reach2


def stamp(r, l, t):
    """run_reach2.sh's stamp, computed by the same shell line (alpha_w_fast changes no output, so blocks made by
    either path are interchangeable)."""
    sh = f'{{ sha256sum reach2.py reach.py reach_fastrefine.py ../../terminal-census/*.py; echo "{r} {l} {t}"; }} | sha256sum | cut -c1-64'
    return subprocess.run(["bash", "-c", sh], cwd=HERE, capture_output=True, text=True, check=True).stdout.strip()


def parts(r, l, t):
    d = HERE / "reach2_runs" / "parts"; d.mkdir(parents=True, exist_ok=True)
    inputs = stamp(r, l, t)
    for k in range(11):
        p = d / f"{r}_{l}_{t}.{k}"
        out, st = Path(f"{p}.out"), Path(f"{p}.stamp")
        if out.exists() and st.exists() and st.read_text().strip() == inputs:
            continue
        t0 = time.time()
        tmp = Path(f"{p}.tmp")
        with open(tmp, "w") as f:
            so, sys.stdout = sys.stdout, f
            try:
                reach2.job(r, l, t, part=k)
            finally:
                sys.stdout = so
        tmp.rename(out); st.write_text(inputs + "\n")
        print(f"part {r} {l} {t} {k}: {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
    text = "".join(Path(f"{d}/{r}_{l}_{t}.{k}.out").read_text() for k in range(11))
    assert text.splitlines()[-1] == f"end row={r} L1={l} table={t}", "joined log lacks its end line"
    (HERE / "reach2_runs" / f"{r}_{l}_{t}.log").write_text(text)


if __name__ == "__main__":
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == "job":
        reach2.job(int(a[0]), int(a[1]), a[2])
    elif cmd == "part":
        reach2.job(int(a[0]), int(a[1]), a[2], part=int(a[3]))
    elif cmd == "parts":
        parts(int(a[0]), int(a[1]), a[2])
    else:
        sys.exit(__doc__)
