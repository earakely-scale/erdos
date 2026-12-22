"""Dense Sidon targets holding the eight marks (REACHDENSE2.md): affine Ruzsa images plus repair, both k=3 rows.

Run python3 -B reachdense2.py in this directory (about 4 min, peak RSS about 3 GB).
"""
import ruzsa_small_test
import reachmob
from ruzsa_marks import max_collinear, is_prime
from ruzsa_repair import repair

if not __debug__:
    raise RuntimeError("run with assertions enabled")

PRIMES = {True: 60, False: 3}  # stage-1 primes scanned per row, from the largest p <= m down
BEST = {True: (456959, 371), False: (5764799, 231071)}  # (p, a) from stage 1: three marks in one image


def main():
    ruzsa_small_test.main()
    for active in (True, False):
        C, I, X, _, ell, L = reachmob.make_row(3, active)
        m = ell**4
        row = {"ell": ell, "I": sorted(I), "X": sorted(X)}
        name = "active" if active else "published"
        print(f"== {name} row k=3, M={ell**8}, m={m}, ceil(4m/5)={-(-4 * m // 5)}, marks {row['I']}")
        p, done, top, n4 = m, 0, 0, 0
        while done < PRIMES[active]:
            if is_prime(p):
                t, g, a, n3, k4, nh = max_collinear(p, row["I"])
                if done < 3:
                    print(f"  stage 1 p={p} g={g}: primitive h {nh}, h with >=3 marks {n3}, >=4 {k4}, max {t} (h=g^{a})")
                top, n4, done = max(top, t), n4 + k4, done + 1
            p -= 1
        print(f"  stage 1 over the {done} largest primes p <= m (down to {p + 1}): max marks in one image {top}, "
              f"images with >=4 marks {n4}")
        bp, ba = BEST[active]
        for extra in (1, 2):
            print(f"  stage 2 p={bp} a={ba}, extra marks {extra}:")
            repair(row, bp, ba, extra)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
