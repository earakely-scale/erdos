# encoder for the stored charges (format of ErdosSwarm/Erdos530Gap428/RowDecode.lean) and an exact model of `decode`
import numpy as np
from model import level, n
B = 96; M = 1 << (B*n)
ONES = ((1 << (B*n)) - 1) // ((1 << B) - 1)
def encode(a, q):
    """a: integer charges. Returns (b, D, m, E): quantised charges b (a ≈ q b), fields D, number of corrections m, corrections E."""
    b = [(int(x) + q//2)//q for x in a]
    D = 0; E = 0; m = 0
    for j in range(n):
        d2 = b[j] - 2*(b[j-1] if j >= 1 else 0) + (b[j-2] if j >= 2 else 0)
        if -1 <= d2 <= 2:
            D |= (d2 + 1) << (2*j)
        else:
            D |= 1 << (2*j)
            assert abs(d2) < 2**19
            E |= ((j << 20) | (d2 + 2**19)) << (32*m); m += 1
    return b, D, m, E
def spread(x):
    for S in (2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1):
        mask = ((1 << (2*S)) - 1) * (1 << (2*S)) * (((1 << (96*4096)) - 1) // ((1 << (192*S)) - 1))
        x = x + (x & mask) * ((1 << (94*S)) - 1)
    return x
def decode(q, m, D, E):
    es = sum((((E >> (32*k)) & 1048575) << (96*((E >> (32*k+20)) & 4095))) for k in range(m))
    eo = sum((524288 << (96*((E >> (32*k+20)) & 4095))) for k in range(m))
    pos = spread(D) + es; neg = ONES + eo
    return q * ((pos*ONES % M)*ONES % M - (neg*ONES % M)*ONES % M)
def choose(i, a, floor=3.0):
    """pick the quantum with the shortest data among those keeping the final margin above `floor`."""
    best = None
    for q in (8, 4, 2, 1):
        b, D, m, E = encode(a, q)
        c, sl = level(i, [q*x for x in b])
        if sl / (134400*2**40) < floor and q > 1: continue
        size = 1891 + 8*m
        if best is None or size < best[0]: best = (size, q, c, sl, D, m, E, b)
    return best
if __name__ == "__main__":
    import sys
    A = np.load("A_all.npy")
    cells = [int(x) for x in sys.argv[1:]]
    print("import ErdosSwarm.Erdos530Gap428.RowDecode\nnamespace ErdosSwarm.Erdos530Gap428")
    for i in cells:
        size, q, c, sl, D, m, E, b = choose(i, A[:, i])
        assert decode(q, m, D, E) == sum((q*x) << (B*k) for k, x in enumerate(b)), i
        print(f"-- cell {i}: q={q} corrections={m} margin={sl/(134400*2**40):.2f}")
        print(f"def d{i} : ℕ := {hex(D)}\ndef e{i} : ℕ := {hex(E)}")
        print(f"theorem cell{i} : rowCheck {i} {c} (decode {q} {m} d{i} e{i}) = true := by decide +kernel")
    print("end ErdosSwarm.Erdos530Gap428")
