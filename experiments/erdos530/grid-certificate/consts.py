"""Integer constants of the Lean test `gridCheck` (units: charges 1/512000)."""
from fractions import Fraction as Q
from math import lcm
import model

BITS = 12
UNIT = 125 * 2**BITS
DN = 29400 * UNIT
S, C = model.S, model.C
S_HAT = int(S * UNIT)
S_HALF = int(S * UNIT / 2)
C2 = (S * C * DN).__floor__()
T0 = 32 + 2 * C * S**2 + Q(14, 1000) + S**2 * C**2 * Q(model.ENV2, 12000**2) / Q(192, 25)
coef = dict(EN=Q(1, DN * UNIT), OV=2 * S / (UNIT * 588000 * 12000),
            L=2 * (31 - Q(1, 10**5)) / DN, PSI=2 * C * S**2 / 12000)
M = lcm(T0.denominator, *(q.denominator for q in coef.values()))
INT = {k: int(v * M) for k, v in coef.items()}
INT["T0"] = int(T0 * M)

if __name__ == "__main__":
    print("UNIT", UNIT, "DN", DN, "S_HAT", S_HAT, "S_HALF", S_HALF, "C2", C2, "ENV2", model.ENV2)
    print("M", M, INT)
