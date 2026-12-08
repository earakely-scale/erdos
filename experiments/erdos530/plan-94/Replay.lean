import ErdosSwarm.Erdos530Gap96.BoxCheck

/-!
# Timing one endpoint-weighted grid witness

`measure_grid.py --sample` appends a packed charge vector and a `decide +kernel`
theorem to this file. The checker tests (8), (9), and the applicable cut
conditions of the upper-slope note. Its mathematical specification is a
separate brief in the plan. The timings include both endpoint pulses at every
integer shift.
-/

namespace Erdos530GridTiming

open ErdosSwarm.Erdos530Gap428.Packed (evAcc)
open ErdosSwarm.Erdos530Gap78 (forceN sumR)
open ErdosSwarm.Erdos530Gap96.Box (allR)

def unit : Nat := 65536
def den : Nat := 16 * 186 ^ 2
def edgeSq : Nat := 82 ^ 2
def priceDen : Nat := den * edgeSq

def dist (i j : Nat) : Nat := (i - j) + (j - i)
def kap (r : Nat) : Nat := 5 * 186 ^ 2 * (1 - r) + 11 * (186 - r)
def transfer (r : Nat) : Nat := 11 * min 79 (186 - r)
def pulse (s : Nat) : Nat := (min 82 (84 - s)) ^ 2
def pack (size : Nat) (f : Nat → Nat) : Nat := evAcc 96 f size 0
def coeff (x j : Nat) : Nat := (x >>> (96 * j)) &&& 0xffffffffffffffffffffffff
def charge (x j : Nat) : Nat := (x >>> (20 * j)) &&& 0xfffff

def atCut (n lo hi center : Nat) (c : Nat → Nat) : Bool :=
  allR (fun j => decide (186 < dist j center) ||
    (c j == unit && decide (186 ≤ max (dist lo j) (dist hi j)))) (n + 1)

/-- Coefficient `n+2+l` is the numerator of the shift price with denominator
`unit * priceDen²`. Reversing the active weights turns correlation into
multiplication. Both pulse terms use the same shift. -/
def prices (n lo hi : Nat) (c : Nat → Nat) : Nat :=
  let b := fun j => transfer ((lo - j) + (j - hi))
  let env := fun s => pulse s + pulse (n + 2 - s)
  let lin := pack (n + 1) fun t => b (n - t) * c (n - t)
  let sqr := pack (n + 1) fun t => (b (n - t)) ^ 2
  priceDen * lin * pack (n + 3) env +
    256 * unit * sqr * pack (n + 3) (fun s => (env s) ^ 2)

def checkRow (n lo hi code : Nat) : Bool :=
  let c := charge code
  let far := fun j => max (dist lo j) (dist hi j)
  decide (320 ≤ n ∧ n ≤ 3720 ∧ lo ≤ hi ∧ 2 * hi ≤ n ∧ n - lo ≤ 1860) &&
  allR (fun j => decide (c j ≤ 4 * unit)) (n + 1) &&
  (if lo == hi && n - lo == 1860 then atCut n lo hi (lo + 930) c else true) &&
  (if lo == 1860 then atCut n lo hi (lo - 930) c else true) &&
  forceN (pack (n + 1) c * pack 371 (fun s => kap (dist s 185))) fun potentials =>
  let pot := fun j => coeff potentials (j + 185)
  allR (fun j => decide (2 * edgeSq * den * unit ≤ 2 * edgeSq * pot j +
    320 * unit * (edgeSq * kap (far j) + (81 - hi) ^ 2 * transfer (far j)))) (n + 1) &&
  forceN (sumR (fun j => c j * pot j) (n + 1)) fun energy =>
  forceN (prices n lo hi c) fun scores =>
  let eDen := 320 * den * unit ^ 2
  let sDen := unit * priceDen ^ 2
  forceN ((1000 * energy + 243 * eDen) * sDen) fun fixed =>
  forceN (1000 * n * den * unit ^ 2 * sDen) fun budget =>
  allR (fun s => decide (fixed + 1000 * eDen * coeff scores s ≤ budget)) (2 * n + 3)

end Erdos530GridTiming

open Erdos530GridTiming

set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
