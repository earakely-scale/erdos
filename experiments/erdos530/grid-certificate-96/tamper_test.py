"""Self-test: verify.py must reject damaged certificates.  Standard library only.

Run: python3 -B tamper_test.py
"""

import copy
import json

import verify


def passes(row):
    try:
        for a, b, kind, builder in verify.cases(row):
            H = verify.build(row, builder, a, b)
            lhs, rhs = verify.lhs_rhs(H, a + b, a, row["C"])
            assert lhs <= rhs
            if kind in ("right", "both"):
                assert verify.right_cut(H, a + b, a, row["C"]) is not None
            if kind == "both":
                assert verify.left_cut(H, a + b, a, row["C"]) is not None
        return True
    except AssertionError:
        return False


def main():
    with open("row.json") as f:
        row = json.load(f)
    assert passes(row), "the stored certificate must pass"
    tests = []
    r = copy.deepcopy(row); r["dC"][40] += 40 * r["C"]; tests.append(("centre height +40", r))
    r = copy.deepcopy(row); r["LC"]["0"][80] += 2 * r["C"]; tests.append(("LC[0] height +2", r))
    r = copy.deepcopy(row); r["LC"]["1"] = r["LC"]["2"][:-1]; tests.append(("LC[1] replaced", r))
    r = copy.deepcopy(row); r["dE"] = [0] * len(r["dE"]); tests.append(("no end profile", r))
    r = copy.deepcopy(row); r["dE"] = r["dE"] + [1]; tests.append(("end profile one window longer (cuts fail)", r))
    r = copy.deepcopy(row); r["T"] = 120; tests.append(("threshold 120 (no cut)", r))
    for name, bad in tests:
        assert not passes(bad), f"damaged certificate accepted: {name}"
        print(f"rejected: {name}")
    print("TAMPER TESTS PASSED")


if __name__ == "__main__":
    main()
