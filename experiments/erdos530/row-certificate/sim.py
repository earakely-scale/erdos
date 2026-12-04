# Exact integer ingredients of the Lean test rowCheck: score tables P, Q, cut counts Cn and the
# ordinate numerators num(i, j). model.py and gen_shards.py import these; nothing is read from disk
# on import. Run as a script (after gen_w.py) it prints the exact margins of five sample cells.
from fractions import Fraction as F
import numpy as np
n = 3782
idx = [0, 300, 945, 1337, 1890]
def wDir(f, m):
    if f: return 134*max(1344-m,0)+1342*max(672-m,0)+5080*max(336-m,0)+18696*max(168-m,0)+47376*max(84-m,0)+101600*max(42-m,0)+68064*max(14-m,0)+583145472*max(1-m,0)
    return 4*max(672-m,0)+1392*max(336-m,0)+1352*max(168-m,0)+11504*max(84-m,0)+77440*max(42-m,0)+36096*max(14-m,0)+538288128*max(1-m,0)
def tab(f, m):
    w = wDir(f, m)
    # floor(2^20 * 3689/100 * min_l (l + w/134400/(l+1)))
    return min((2**20*3689*(134400*l*(l+1)+w)) // (13440000*(l+1)) for l in range(135))
P = [tab(True, m) for m in range(1344)] + [0]*4000
Q = [tab(False, m) for m in range(1344)] + [0]*4000
Cn = lambda k: min(2716, max(k-532, 0))
def num(i, j):
    m = abs(j-i)
    R = (5432-Cn(i)-Cn(j+1))*P[m] + 2*Cn(i-1)*Q[m]
    L = (Cn(i-1)+Cn(j-2))*P[m] + 2*(2716-Cn(i))*Q[m]
    return R if i < j else L if j < i else min(L, R)
wH = np.array([wDir(True, abs(m)) + wDir(False, abs(m)) for m in range(-1343, 1344)], dtype=np.int64)
s = F(3689, 100); peak = F(177469, 1340)
area = F(134*1344+673*672+1618*336+2506*168+3680*84+5595*42+1085*14+834400, 2800)
cw = F(134+673+1618+2506+3680+5595+1085+834400, 100)
lhs = 2*s*(s+peak/10000)
if __name__ == "__main__":
  A = np.load("A_all.npy")      # written by gen_w.py
  for i in idx:
      a = [int(x) for x in A[:, i]]
      pot = [int(x) for x in np.convolve(np.array(a, dtype=np.int64), wH)[1343:1343+n]]
      nm = [num(i, j) for j in range(n)]
      v = [134400*nm[j] + 5432*pot[j] for j in range(n)]
      c = (min(v)//134400 - 5431)//5432
      thr = 134400*(5432*c+5431)
      E = sum(a[j]*pot[j] for j in range(n))
      exact = 268*F(c, 2**20) - F(E, 134400*2**40) - 135*area - cw/10**14 - lhs
      supp = [j for j in range(n) if a[j] > 0]
      zero = [j for j in range(n) if a[j] == 0]
      tau = max(v[j] for j in supp) - thr
      S1 = sum(a); S2 = sum(a[j]*nm[j] for j in range(n))
      Eb5432 = (thr+tau)*S1 - 134400*S2
      bound = 268*F(c, 2**20) - F(Eb5432, 5432*134400*2**40) - 135*area - cw/10**14 - lhs
      print(f"cell {i}: c={c} S1/2^20={S1/2**20:.4f} zero nodes {len(zero)} [{min(zero) if zero else None},{max(zero) if zero else None}] "
            f"tau/(5432*134400)={tau/(5432*134400):.2f} units; margin exact {float(exact):.4f} sandwich {float(bound):.4f} (/2s: {float(exact/(2*s)):.4f}, {float(bound/(2*s)):.4f})")
