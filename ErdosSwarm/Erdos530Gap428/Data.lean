import ErdosSwarm.Erdos530Gap.Row

/-!
# The 1/135 covering row and deletion parameters for Erdős #530

The kernels, cut probabilities, grid ordinates and dyadic charges are those of
§§1–4 of `experiments/erdos530/upper-smaller-k/NOTES.md`. The rational and real
calculations share the same tent and envelope definitions.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

def sigma : ℝ := 1 / 135
def s : ℚ := 3689 / 100
def K : ℝ := 359 / 10
def scale (M : ℕ) : ℝ := sigma * Real.sqrt M
def pos (M x : ℕ) : ℝ := 135 * Row.position M x

/-- Width in mesh steps, forward height, reverse height. One step is 1/28.
The last tent has total height 298 · 28 and forward share 13/25. -/
def windows : List (ℕ × ℚ × ℚ) :=
  [(1344, 134/100, 0), (672, 671/100, 2/100), (336, 1270/100, 348/100),
   (168, 2337/100, 169/100), (84, 2961/100, 719/100), (42, 3175/100, 2420/100),
   (14, 709/100, 376/100), (1, 298 * 28 * 13/25, 298 * 28 * 12/25)]

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def weight (forward : Bool) (v : F) : F :=
  (windows.map fun (d, p, n) =>
    ((if forward then p else n : ℚ) : F) * max (1 - 28 * |v| / d) 0).sum

def W (v : F) : F := weight true v + weight false v

/-- All weights in this row lie in [0, 89029/20]. A minimizing positive
integer is at most 67. Keeping the first 135 lines gives the same envelope
and works over both ℚ and ℝ. -/
def envelope (w : F) : F :=
  (univ : Finset (Fin 135)).inf' univ_nonempty fun j =>
    ((j.val : F) + w / (j.val + 1 : F))

def g (forward : Bool) (v : F) : F := envelope (weight forward v)

/-- Distribution function of a uniform cut on [19,116], extended to the line. -/
def cdf (u : F) : F := min 1 (max 0 ((u - 19) / 97))

end OrderedField

/-- The peak is the forward envelope at zero, attained by the line with
positive index 67. The reverse peak is 403873/3200. -/
def peak : ℚ := 177469 / 1340

def centerWeight : ℚ := W (0 : ℚ)

/-- Integral over the whole real line of the even kernel W. -/
def area : ℚ := (windows.map fun (d, p, n) => (p + n) * (d : ℚ) / 28).sum

/-- Expected score of one witness. Points tested by the counting lemma are outside S. -/
def localScore (t y : ℝ) : ℝ :=
  if t < y then
    (1 - (cdf t + cdf y) / 2) * g true (y - t) + cdf t * g false (y - t)
  else if y < t then
    (cdf t + cdf y) / 2 * g true (t - y) + (1 - cdf t) * g false (t - y)
  else 0

def score (M : ℕ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ a ∈ S, localScore (pos M x) (pos M a)

def missing (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), W (135 * (d : ℝ) / M)

def shifts (S : Finset ℕ) (left : ℕ → Bool) (free : Bool) (x : ℕ) : Finset ℤ :=
  (S.filter (fun a => left x = free ∨ left a = left x)).image fun a : ℕ =>
    if left x then (a : ℤ) - x else (x : ℤ) - a

def seedEnergy (S : Finset ℕ) (y : ℕ → ℝ) (b : ℝ) : ℝ :=
  (∑ a ∈ S, ∑ k ∈ S, W (y a - y k)) / b ^ 2

abbrev Cell := Fin 1891
abbrev Node := Fin 3782

def node (j : Node) : ℚ := (j.val : ℚ) / 28
def charge (a : Node → ℤ) (j : Node) : ℚ := (a j : ℚ) / 2 ^ 20

def gridPotential (a : Node → ℤ) (j : Node) : ℚ :=
  ∑ k : Node, charge a k * W (node j - node k)

def gridEnergy (a : Node → ℤ) : ℚ := ∑ j : Node, charge a j * gridPotential a j

def potential (a : Node → ℤ) (y : ℝ) : ℝ :=
  ∑ k : Node, (charge a k : ℝ) * W (y - (node k : ℝ))

/-- A downward rounding to multiples of 2⁻²⁰. The two successive roundings
in `ordinate` implement the floors in `scores` and `node_bounds`. -/
def roundDown (x : ℚ) : ℚ := (⌊(2 ^ 20 : ℚ) * x⌋ : ℤ) / (2 ^ 20 : ℚ)

def ordinate (i : Cell) (j : Node) : ℚ :=
  let t := (i.val : ℚ) / 28
  let y := node j
  let p := roundDown (s * g true (y - t))
  let n := roundDown (s * g false (y - t))
  let low := cdf (t - 1/28)
  let high := cdf t
  let right := (1 - (high + cdf (y + 1/28)) / 2) * p + low * n
  let left := (low + cdf (y - 2/28)) / 2 * p + (1 - high) * n
  roundDown (if i.val < j.val then right else if j.val < i.val then left else min left right)

/-- Reflect the right half and translate to put the center at i/28. -/
def shifted (t : ℝ) (i : Cell) (y : ℝ) : ℝ :=
  (i.val : ℝ) / 28 + (if t ≤ 135/2 then y - t else t - y)

/-- Prefix arrays have an initial zero and one entry after each node. -/
abbrev PrefixIndex := Fin 3783

def clipped (P : PrefixIndex → ℤ) (n : ℕ) : ℤ :=
  P ⟨min n 3782, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Sum (d - |j-k|)₊ aₖ by splitting the support at j. Natural subtraction
clips the left endpoint at zero. All coefficients of the prefixes are signed. -/
def tentSum (P H : ℕ → ℤ) (d j : ℕ) : ℤ :=
  let l := j + 1 - d
  let m := j + 1
  let r := j + d
  ((d : ℤ) - j) * (P m - P l) + (H m - H l) +
    ((d : ℤ) + j) * (P r - P m) - (H r - H m)

def prefixPotential (P H : PrefixIndex → ℤ) (j : Node) : ℚ :=
  (windows.map fun (d, p, n) =>
    (p + n) * (tentSum (clipped P) (clipped H) d j.val : ℚ) / ((d : ℚ) * 2 ^ 20)).sum

def gap : ℝ := 3 / 100000
def tail : ℝ := 1 / 50000
def reserve : ℝ := 1 / 10 ^ 11
def eta : ℝ := 1 / 10 ^ 8
def delta : unitInterval := ⟨20081 / 1982000, by constructor <;> norm_num⟩
def keep : ℝ := 1 - (delta : ℝ) - eta
def host428 (N : ℕ) : ℕ := ⌊(N : ℝ) / keep⌋₊

end

end ErdosSwarm.Erdos530Gap428
