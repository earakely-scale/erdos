import FormalConjectures.ErdosProblems.«436»
import ErdosSwarm.Erdos436ThreeTwo

/-!
# Erdős Problem 436: `Λ(4, 2) ≤ 1224` (upper half of Bierstedt–Mills)

`r 4 2 p` is the least `n ≥ 1` such that `n` and `n + 1` are both nonzero quartic residues modulo
`p`, and `Λ(4, 2)` is its limsup over primes. FC `erdos_436.variants.four_two` says
`Λ(4, 2) = 1224`. This file proves the upper half and reduces the rest, with the design of
`ErdosSwarm.Erdos436.ThreeTwo` (`Λ(3, 2) ≤ 77`) over `ZMod 4`.

* `r_le_twelve_twenty_four`: for every prime `p ≥ 1226`, `r 4 2 p ≤ 1224`.
* `runLimsup_four_two_le`: `Λ(4, 2) ≤ 1224`.
* `four_two_iff`: FC `four_two` holds iff `1224 ≤ r 4 2 p` for infinitely many primes `p`
  (frequently along `atTop ⊓ 𝓟 {p | p.Prime}`). That lower half needs primes with prescribed
  quartic characters at the small primes (Chebotarev), and it is not proved here.

Proof of the upper bound. Let `p ≥ 1226` be prime, `g` a generator of `(ZMod p)ˣ` and `L` the
discrete logarithm to the base `g`.
1. If `4 ∣ p − 1`, then `f n = L n mod 4` is additive on products, and `f n = 0` makes `n` a
   fourth power.
2. Otherwise `p − 1 = 4t + 2`, and `f n = 2 L n mod 4` is additive on products. If `f n = 0`, then
   `L n = 2j` and `n = g ^ (2j) = (g ^ (j (t + 1))) ^ 4`, since `g ^ (p - 1) = 1`.
3. In both cases `f : ℕ → ZMod 4` is additive on `1, …, 1225`, so `f` is determined by its values
   at the primes. A depth-first search over its values at the `13` primes `2, 3, …, 41` (`dfs`,
   checked by `decide +kernel` in `cert`, `668` nodes) shows that every such `f` has some
   `1 ≤ n ≤ 1224` with `f n = f (n + 1) = 0`, using only the `241` pairs `(n, n + 1)` of
   `41`-smooth numbers. Stage `i` of `stages` lists the pairs that become determined when the
   `i`-th prime is assigned, each number written as its list of prime indices. `dfs_sound` turns
   `cert` into this statement for an arbitrary `f` (`exists_pair`). The bound `1224` is the least
   for which this search closes: the assignment `w` in the fixture hits only `(1224, 1225)`.
-/

open Filter

namespace ErdosSwarm.Erdos436.FourTwo

open _root_.Erdos436 ErdosSwarm.Erdos436

/- ### The finite search -/

/-- The primes up to `41`. -/
def Pr : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

/-- The product of the primes with indices `l`. -/
def prodL (l : List ℕ) : ℕ := (l.map fun j => Pr.getD j 0).prod

/-- Value of an additive map at the product of the primes with indices `l`, from a partial
assignment `pre` of its values at the primes. -/
def evP (pre : List (ZMod 4)) (l : List ℕ) : ZMod 4 := (l.map fun j => pre.getD j 0).sum

/-- Some pair of the stage has both values `0`. -/
def hitB (pre : List (ZMod 4)) (st : List (List ℕ × List ℕ)) : Bool :=
  st.any fun ab => evP pre ab.1 == 0 && evP pre ab.2 == 0

/-- Every extension of `pre` through the stages hits a pair. -/
def dfs : List (List (List ℕ × List ℕ)) → List (ZMod 4) → Bool
  | [], _ => false
  | st :: rest, pre => [0, 1, 2, 3].all fun c => hitB (pre ++ [c]) st || dfs rest (pre ++ [c])

/-- Stage `i` only uses the primes with index `< d + i`. -/
def WF : List (List (List ℕ × List ℕ)) → ℕ → Bool
  | [], _ => true
  | st :: rest, d => st.all (fun ab => ab.1.all (· < d) && ab.2.all (· < d)) && WF rest (d + 1)

/-- Stage `i`: the pairs `(n, n + 1)` of `41`-smooth numbers with `n ≥ 1`, `n + 1 ≤ 1225`, whose
larger prime factor index is `i`, as lists of prime indices. -/
def stages : List (List (List ℕ × List ℕ)) := [
  -- stage 0 (p = 2)
  [([], [0])],
  -- stage 1 (p = 3)
  [([0], [1]), ([1], [0, 0]), ([0, 0, 0], [1, 1])],
  -- stage 2 (p = 5)
  [([0, 0], [2]), ([2], [0, 1]), ([1, 1], [0, 2]), ([1, 2], [0, 0, 0, 0]), ([0, 0, 0, 1], [2, 2]), ([0, 0, 0, 0, 2], [1, 1, 1, 1])],
  -- stage 3 (p = 7)
  [([0, 1], [3]), ([3], [0, 0, 0]), ([0, 3], [1, 2]), ([0, 0, 2], [1, 3]), ([1, 1, 1], [0, 0, 3]), ([2, 3], [0, 0, 1, 1]), ([0, 0, 0, 0, 1], [3, 3]), ([3, 3], [0, 2, 2]), ([1, 1, 3], [0, 0, 0, 0, 0, 0]), ([2, 2, 2], [0, 1, 1, 3]), ([0, 0, 0, 0, 0, 3], [1, 1, 2, 2])],
  -- stage 4 (p = 11)
  [([0, 2], [4]), ([4], [0, 0, 1]), ([1, 3], [0, 4]), ([0, 0, 0, 0, 0], [1, 4]), ([0, 0, 4], [1, 1, 2]), ([0, 1, 1, 1], [2, 4]), ([2, 4], [0, 0, 0, 3]), ([0, 3, 3], [1, 1, 4]), ([1, 1, 4], [0, 0, 2, 2]), ([0, 0, 0, 1, 2], [4, 4]), ([2, 2, 3], [0, 0, 0, 0, 4]), ([0, 4, 4], [1, 1, 1, 1, 1]), ([0, 0, 0, 0, 0, 0, 0, 1], [2, 3, 4]), ([0, 0, 0, 2, 4], [1, 1, 3, 3]), ([3, 3, 4], [0, 0, 1, 1, 1, 2])],
  -- stage 5 (p = 13)
  [([0, 0, 1], [5]), ([5], [0, 3]), ([2, 2], [0, 5]), ([0, 5], [1, 1, 1]), ([1, 5], [0, 0, 0, 2]), ([0, 0, 0, 0, 0, 0], [2, 5]), ([2, 5], [0, 1, 4]), ([3, 4], [0, 1, 5]), ([0, 1, 1, 2], [3, 5]), ([0, 0, 0, 5], [1, 2, 3]), ([4, 5], [0, 0, 0, 0, 1, 1]), ([0, 0, 0, 1, 3], [5, 5]), ([1, 2, 5], [0, 0, 3, 3]), ([0, 0, 1, 1, 1, 1], [2, 2, 5]), ([0, 2, 2, 3], [1, 1, 1, 5]), ([1, 1, 1, 5], [0, 0, 0, 0, 0, 4]), ([1, 4, 4], [0, 0, 3, 5]), ([0, 0, 0, 0, 1, 5], [2, 2, 2, 2]), ([1, 1, 1, 2, 2], [0, 0, 5, 5]), ([0, 0, 0, 3, 5], [1, 1, 1, 1, 1, 1]), ([0, 0, 0, 2, 2, 2], [3, 4, 5])],
  -- stage 6 (p = 17)
  [([0, 0, 0, 0], [6]), ([6], [0, 1, 1]), ([1, 4], [0, 6]), ([0, 6], [2, 3]), ([0, 2, 2], [1, 6]), ([1, 6], [0, 0, 5]), ([0, 0, 1, 3], [2, 6]), ([3, 6], [0, 0, 0, 1, 2]), ([1, 1, 1, 2], [0, 0, 0, 6]), ([1, 1, 6], [0, 3, 4]), ([5, 5], [0, 2, 6]), ([0, 0, 2, 4], [5, 6]), ([1, 2, 6], [0, 0, 0, 0, 0, 0, 0, 0]), ([0, 0, 0, 0, 6], [1, 3, 5]), ([0, 0, 0, 0, 0, 1, 1], [6, 6]), ([0, 4, 6], [1, 2, 2, 2]), ([1, 1, 3, 3], [0, 5, 6]), ([0, 0, 0, 0, 2, 3], [1, 4, 6]), ([0, 1, 1, 1, 4], [2, 3, 6]), ([0, 1, 3, 6], [2, 4, 5]), ([0, 0, 0, 0, 0, 0, 5], [3, 3, 6]), ([2, 4, 6], [0, 0, 0, 1, 1, 5]), ([0, 0, 0, 0, 0, 0, 6], [1, 1, 4, 4]), ([1, 2, 3, 4], [0, 0, 6, 6]), ([0, 0, 0, 1, 1, 6], [2, 2, 3, 3])],
  -- stage 7 (p = 19)
  [([0, 1, 1], [7]), ([7], [0, 0, 2]), ([0, 7], [1, 5]), ([0, 0, 0, 3], [1, 7]), ([1, 2, 2], [0, 0, 7]), ([0, 0, 7], [3, 4]), ([2, 7], [0, 0, 0, 0, 0, 1]), ([0, 0, 1, 4], [3, 7]), ([0, 0, 0, 7], [1, 1, 6]), ([0, 2, 6], [1, 1, 7]), ([1, 1, 1, 3], [0, 2, 7]), ([0, 0, 0, 0, 5], [4, 7]), ([4, 7], [0, 1, 2, 3]), ([1, 2, 7], [0, 4, 5]), ([6, 7], [0, 0, 1, 1, 1, 1]), ([0, 1, 1, 7], [3, 3, 3]), ([0, 0, 0, 1, 1, 2], [7, 7]), ([1, 3, 7], [0, 0, 0, 0, 2, 2]), ([2, 3, 5], [0, 0, 0, 1, 7]), ([2, 2, 7], [0, 0, 3, 6]), ([0, 5, 7], [1, 1, 2, 4]), ([0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 7]), ([0, 0, 0, 4, 4], [1, 6, 7]), ([1, 1, 1, 1, 1, 2], [0, 0, 0, 0, 0, 0, 7])],
  -- stage 8 (p = 23)
  [([0, 4], [8]), ([8], [0, 0, 0, 1]), ([1, 1, 2], [0, 8]), ([0, 0, 6], [1, 8]), ([1, 8], [0, 2, 3]), ([3, 5], [0, 0, 8]), ([0, 1, 7], [2, 8]), ([0, 0, 0, 0, 0, 2], [3, 8]), ([3, 8], [0, 1, 1, 1, 1]), ([1, 1, 8], [0, 0, 0, 0, 5]), ([0, 2, 8], [1, 3, 4]), ([0, 0, 1, 1, 3], [4, 8]), ([2, 2, 4], [0, 0, 1, 8]), ([5, 8], [0, 0, 1, 2, 2]), ([0, 3, 8], [6, 7]), ([0, 1, 2, 5], [6, 8]), ([6, 8], [0, 0, 0, 3, 3]), ([1, 1, 1, 6], [0, 0, 2, 8]), ([1, 3, 8], [0, 0, 4, 4]), ([0, 4, 8], [1, 5, 5]), ([0, 0, 0, 0, 1, 4], [8, 8]), ([2, 2, 8], [0, 0, 0, 0, 0, 0, 1, 1]), ([1, 2, 3, 3], [0, 0, 0, 0, 0, 8]), ([1, 4, 8], [0, 0, 0, 2, 7]), ([0, 7, 8], [2, 2, 2, 3]), ([0, 0, 0, 0, 0, 0, 0, 3], [1, 5, 8]), ([0, 0, 0, 0, 1, 8], [2, 5, 6]), ([0, 0, 5, 8], [1, 1, 3, 7])],
  -- stage 9 (p = 29)
  [([0, 0, 3], [9]), ([9], [0, 1, 2]), ([1, 7], [0, 9]), ([1, 9], [0, 0, 0, 4]), ([2, 8], [0, 0, 9]), ([0, 0, 9], [1, 1, 5]), ([0, 0, 0, 0, 1, 1], [2, 9]), ([0, 1, 9], [2, 2, 3]), ([3, 9], [0, 0, 1, 6]), ([1, 3, 4], [0, 0, 0, 9]), ([0, 0, 2, 5], [1, 1, 9]), ([6, 6], [0, 2, 9]), ([4, 9], [0, 0, 0, 0, 0, 0, 2]), ([5, 9], [0, 1, 1, 1, 3]), ([1, 1, 1, 1, 2], [0, 3, 9]), ([6, 9], [0, 5, 7]), ([0, 2, 2, 4], [7, 9]), ([7, 9], [0, 0, 0, 1, 8]), ([0, 0, 0, 0, 0, 7], [1, 3, 9]), ([3, 3, 5], [0, 4, 9]), ([2, 2, 9], [0, 1, 4, 4]), ([0, 6, 8], [1, 1, 1, 9]), ([1, 1, 1, 9], [0, 0, 0, 0, 3, 3]), ([0, 0, 0, 1, 2, 3], [9, 9]), ([0, 1, 5, 5], [2, 3, 9]), ([0, 0, 1, 1, 9], [2, 4, 7])],
  -- stage 10 (p = 31)
  [([0, 1, 2], [10]), ([10], [0, 0, 0, 0, 0]), ([0, 10], [1, 1, 3]), ([0, 0, 8], [1, 10]), ([0, 0, 10], [2, 2, 2]), ([0, 3, 4], [2, 10]), ([2, 10], [0, 0, 1, 5]), ([0, 1, 10], [4, 6]), ([0, 0, 0, 1, 1, 1], [3, 10]), ([5, 7], [0, 0, 0, 10]), ([1, 1, 10], [0, 0, 0, 2, 3]), ([0, 0, 2, 6], [4, 10]), ([4, 10], [0, 1, 1, 7]), ([0, 3, 10], [1, 2, 9]), ([0, 0, 0, 0, 9], [1, 2, 10]), ([1, 1, 2, 4], [0, 0, 0, 0, 10]), ([6, 10], [0, 0, 0, 0, 1, 4]), ([0, 0, 1, 3, 3], [7, 10]), ([0, 0, 2, 10], [1, 1, 1, 8]), ([0, 2, 2, 5], [1, 3, 10]), ([8, 10], [0, 1, 3, 6]), ([2, 3, 8], [0, 5, 10]), ([0, 0, 4, 7], [1, 1, 1, 10]), ([1, 6, 6], [0, 0, 3, 10]), ([9, 10], [0, 0, 1, 1, 2, 2]), ([0, 1, 2, 10], [3, 3, 7]), ([0, 0, 0, 0, 0, 0, 1, 2], [10, 10]), ([1, 4, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ([1, 1, 1, 1, 5], [0, 6, 10]), ([1, 5, 10], [0, 2, 4, 4])],
  -- stage 11 (p = 37)
  [([0, 0, 1, 1], [11]), ([11], [0, 7]), ([0, 11], [1, 2, 2]), ([0, 2, 4], [1, 11]), ([1, 11], [0, 0, 0, 0, 3]), ([1, 3, 3], [0, 0, 11]), ([0, 0, 0, 8], [2, 11]), ([2, 11], [0, 1, 10]), ([5, 6], [0, 1, 11]), ([3, 11], [0, 0, 2, 5]), ([0, 0, 0, 11], [1, 1, 1, 4]), ([0, 3, 9], [4, 11]), ([4, 11], [0, 0, 0, 1, 6]), ([0, 0, 0, 0, 0, 1, 2], [5, 11]), ([6, 11], [0, 1, 1, 2, 3]), ([2, 3, 7], [0, 1, 1, 11]), ([0, 1, 1, 11], [8, 9]), ([0, 1, 1, 1, 5], [7, 11]), ([7, 11], [0, 0, 0, 0, 0, 0, 4]), ([0, 0, 2, 11], [1, 5, 7]), ([0, 2, 2, 6], [8, 11]), ([0, 0, 1, 3, 4], [2, 2, 11]), ([10, 10], [0, 5, 11]), ([1, 1, 1, 11], [0, 0, 0, 2, 2, 2]), ([1, 1, 2, 8], [0, 0, 3, 11]), ([3, 5, 5], [0, 0, 0, 0, 0, 11])],
  -- stage 12 (p = 41)
  [([0, 0, 0, 2], [12]), ([12], [0, 1, 3]), ([1, 1, 1, 1], [0, 12]), ([1, 12], [0, 0, 10]), ([0, 0, 12], [1, 2, 4]), ([0, 0, 1, 6], [2, 12]), ([2, 3, 3], [0, 1, 12]), ([0, 1, 12], [5, 7]), ([0, 4, 5], [3, 12]), ([3, 12], [0, 0, 0, 0, 0, 1, 1]), ([0, 0, 0, 0, 8], [1, 1, 12]), ([1, 1, 12], [0, 2, 11]), ([0, 1, 1, 2, 2], [4, 12]), ([0, 0, 1, 12], [6, 9]), ([0, 0, 3, 7], [5, 12]), ([0, 3, 12], [2, 2, 8]), ([1, 2, 12], [0, 0, 0, 3, 4]), ([0, 0, 0, 1, 9], [6, 12]), ([7, 12], [0, 0, 1, 2, 5]), ([1, 1, 3, 5], [0, 0, 2, 12]), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 12]), ([2, 2, 12], [0, 1, 1, 1, 7]), ([10, 11], [0, 0, 3, 12]), ([0, 0, 1, 1, 1, 4], [9, 12]), ([9, 12], [0, 2, 3, 6])]]

/-- Every pair in `stages` is `(n, n + 1)` for some `1 ≤ n ≤ 1224`. -/
def PairsB : Bool :=
  stages.all fun st => st.all fun ab =>
    1 ≤ prodL ab.1 && prodL ab.1 ≤ 1224 && prodL ab.2 == prodL ab.1 + 1

theorem stages_wf : WF stages 1 = true := by decide +kernel

theorem pairsB : PairsB = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The search**: every assignment of values in `ZMod 4` to the primes `≤ 41` hits a pair. -/
theorem cert : dfs stages [] = true := by decide +kernel

/-- Value of `g` (values at prime indices) at the product of the primes with indices `l`. -/
def ev (g : ℕ → ZMod 4) (l : List ℕ) : ZMod 4 := (l.map g).sum

theorem ev_eq_evP {g : ℕ → ZMod 4} {pre : List (ZMod 4)} {l : List ℕ}
    (hg : ∀ j < pre.length, g j = pre.getD j 0) (hl : l.all (· < pre.length) = true) :
    ev g l = evP pre l := by
  unfold ev evP
  congr 1
  apply List.map_congr_left
  intro j hj
  exact hg j (by simpa using List.all_eq_true.1 hl j hj)

theorem dfs_sound : ∀ (S : List (List (List ℕ × List ℕ))) (pre : List (ZMod 4)),
    WF S (pre.length + 1) = true → dfs S pre = true → ∀ g : ℕ → ZMod 4,
    (∀ j < pre.length, g j = pre.getD j 0) →
    ∃ st ∈ S, ∃ ab ∈ st, ev g ab.1 = 0 ∧ ev g ab.2 = 0
  | [], _, _, h, _, _ => by simp [dfs] at h
  | st :: rest, pre, hwf, h, g, hg => by
    simp only [WF, Bool.and_eq_true] at hwf
    have hc : g pre.length ∈ ([0, 1, 2, 3] : List (ZMod 4)) :=
      (by decide : ∀ c : ZMod 4, c ∈ ([0, 1, 2, 3] : List (ZMod 4))) _
    have hstep := List.all_eq_true.1 h _ hc
    have hg' : ∀ j < (pre ++ [g pre.length]).length,
        g j = (pre ++ [g pre.length]).getD j 0 := by
      intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [List.getD_append _ _ _ _ hj]
        exact hg j hj
      · simp
    have hlen : (pre ++ [g pre.length]).length = pre.length + 1 := by simp
    rcases Bool.or_eq_true_iff.1 hstep with hhit | hrest
    · obtain ⟨ab, hab, hab0⟩ := List.any_eq_true.1 hhit
      simp only [Bool.and_eq_true, beq_iff_eq] at hab0
      have hl := List.all_eq_true.1 hwf.1 ab hab
      simp only [Bool.and_eq_true] at hl
      refine ⟨st, List.mem_cons_self .., ab, hab, ?_, ?_⟩
      · rw [ev_eq_evP hg' (by rw [hlen]; exact hl.1)]
        exact hab0.1
      · rw [ev_eq_evP hg' (by rw [hlen]; exact hl.2)]
        exact hab0.2
    · obtain ⟨st', hst', ab, hab, h1, h2⟩ :=
        dfs_sound rest _ (by rw [hlen]; exact hwf.2) hrest g hg'
      exact ⟨st', List.mem_cons_of_mem _ hst', ab, hab, h1, h2⟩

/-- An additive map on `1, …, 1225` is determined by its values at the primes. -/
theorem f_prodL {f : ℕ → ZMod 4}
    (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 1225 → f (a * b) = f a + f b) :
    ∀ l : List ℕ, 1 ≤ prodL l → prodL l ≤ 1225 → f (prodL l) = ev (fun j => f (Pr.getD j 0)) l
  | [], _, _ => by
    have h := hf 1 1 le_rfl le_rfl (by norm_num)
    simp only [mul_one] at h
    simpa [prodL, ev] using h
  | j :: l, h1, hle => by
    have hP : prodL (j :: l) = Pr.getD j 0 * prodL l := by simp [prodL]
    rw [hP] at h1 hle ⊢
    have hx : 1 ≤ Pr.getD j 0 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at h1; omega
    have hy : 1 ≤ prodL l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h1; omega
    rw [hf _ _ hx hy hle, f_prodL hf l hy (le_trans (Nat.le_mul_of_pos_left _ hx) hle)]
    simp [ev]

/-- **Combinatorial core.** Every `f : ℕ → ZMod 4` that is additive on products `≤ 1225` has some
`1 ≤ n ≤ 1224` with `f n = f (n + 1) = 0`. -/
theorem exists_pair {f : ℕ → ZMod 4}
    (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 1225 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 1224 ∧ f n = 0 ∧ f (n + 1) = 0 := by
  obtain ⟨st, hst, ab, hab, h1, h2⟩ :=
    dfs_sound stages [] stages_wf cert (fun j => f (Pr.getD j 0)) (by simp)
  have hp := List.all_eq_true.1 (List.all_eq_true.1 pairsB st hst) ab hab
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨hlo, hhi⟩, hsucc⟩ := hp
  refine ⟨prodL ab.1, hlo, hhi, ?_, ?_⟩
  · rw [f_prodL hf _ hlo (by omega)]
    exact h1
  · rw [← hsucc, f_prodL hf _ (by omega) (by omega)]
    exact h2

/- ### Quartic characters -/

/-- A `ZMod 4`-valued "quartic character" on `1, …, 1225`: additive on products `≤ 1225`, and
zero only at fourth powers. -/
def QuartChar (p : ℕ) (f : ℕ → ZMod 4) : Prop :=
  (∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 1225 → f (a * b) = f a + f b) ∧
    ∀ n, 1 ≤ n → n ≤ 1225 → f n = 0 → IsPowerResidue 4 p n

/-- Every prime `p ≥ 1226` has a quartic character on `1, …, 1225`: `L mod 4` if `4 ∣ p − 1`,
and `2 L mod 4` otherwise (`L` a discrete logarithm). -/
theorem exists_quartChar {p : ℕ} (hp : p.Prime) (hbig : 1226 ≤ p) : ∃ f, QuartChar p f := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hlog : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = x := fun x =>
    Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 (hg x))
  choose L hL using hlog
  classical
  have hmul : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 1225 → ∃ (ha0 : ((a : ℕ) : ZMod p) ≠ 0)
      (hb0 : ((b : ℕ) : ZMod p) ≠ 0) (hab0 : ((a * b : ℕ) : ZMod p) ≠ 0),
      L (Units.mk0 _ hab0) ≡ L (Units.mk0 _ ha0) + L (Units.mk0 _ hb0) [MOD p - 1] := by
    intro a b ha hb hab
    have ha0 := ThreeTwo.natCast_ne_zero_of_lt (p := p) ha (by nlinarith)
    have hb0 := ThreeTwo.natCast_ne_zero_of_lt (p := p) hb (by nlinarith)
    have hab0 := ThreeTwo.natCast_ne_zero_of_lt (p := p) (n := a * b) (Nat.mul_pos ha hb)
      (by omega)
    refine ⟨ha0, hb0, hab0, ?_⟩
    have hmk : Units.mk0 ((a * b : ℕ) : ZMod p) hab0 = Units.mk0 _ ha0 * Units.mk0 _ hb0 := by
      ext; simp
    have he : g ^ L (Units.mk0 ((a * b : ℕ) : ZMod p) hab0) =
        g ^ (L (Units.mk0 _ ha0) + L (Units.mk0 _ hb0)) := by
      rw [pow_add, hL, hL, hL, hmk]
    rwa [pow_eq_pow_iff_modEq, hord] at he
  by_cases h4 : 4 ∣ p - 1
  · let f : ℕ → ZMod 4 := fun n =>
      if h : (n : ZMod p) = 0 then 0 else ((L (Units.mk0 _ h) : ℕ) : ZMod 4)
    refine ⟨f, fun a b ha hb hab => ?_, fun n hn hle hf => ?_⟩
    · obtain ⟨ha0, hb0, hab0, he⟩ := hmul a b ha hb hab
      simp only [f, dif_neg ha0, dif_neg hb0, dif_neg hab0]
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      exact he.of_dvd h4
    · have hn0 := ThreeTwo.natCast_ne_zero_of_lt (p := p) hn (by omega)
      simp only [f, dif_neg hn0] at hf
      rw [ZMod.natCast_eq_zero_iff] at hf
      obtain ⟨j, hj⟩ := hf
      refine ⟨hn0, ((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hj, hL, Units.val_mk0]
  · have h2 : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · obtain ⟨m, hm⟩ := h
        exact ⟨m, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, p - 1 = 4 * t + 2 := ⟨(p - 1) / 4, by omega⟩
    have hg1 : g ^ (p - 1) = 1 := hord ▸ pow_orderOf_eq_one g
    let f : ℕ → ZMod 4 := fun n =>
      if h : (n : ZMod p) = 0 then 0 else ((2 * L (Units.mk0 _ h) : ℕ) : ZMod 4)
    refine ⟨f, fun a b ha hb hab => ?_, fun n hn hle hf => ?_⟩
    · obtain ⟨ha0, hb0, hab0, he⟩ := hmul a b ha hb hab
      simp only [f, dif_neg ha0, dif_neg hb0, dif_neg hab0]
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ← mul_add]
      exact (he.of_dvd h2).mul_left' 2
    · have hn0 := ThreeTwo.natCast_ne_zero_of_lt (p := p) hn (by omega)
      simp only [f, dif_neg hn0] at hf
      rw [ZMod.natCast_eq_zero_iff] at hf
      obtain ⟨j, hj⟩ : 2 ∣ L (Units.mk0 _ hn0) := by omega
      refine ⟨hn0, ((g ^ (j * (t + 1)) : (ZMod p)ˣ) : ZMod p), ?_⟩
      have e : j * (t + 1) * 4 = 2 * j + (p - 1) * j := by rw [ht]; ring
      have hx : (g ^ (j * (t + 1))) ^ 4 = g ^ L (Units.mk0 _ hn0) := by
        rw [← pow_mul, e, pow_add, pow_mul g (p - 1) j, hg1, one_pow, mul_one, ← hj]
      rw [← Units.val_pow_eq_pow_val, hx, hL, Units.val_mk0]

/- ### The bound -/

/-- **Upper bound**: for every prime `p ≥ 1226`, `r 4 2 p ≤ 1224`. -/
theorem r_le_twelve_twenty_four {p : ℕ} (hp : p.Prime) (hbig : 1226 ≤ p) : r 4 2 p ≤ 1224 := by
  obtain ⟨f, hadd, hquart⟩ := exists_quartChar hp hbig
  obtain ⟨n, hn1, hn, h0, h1⟩ := exists_pair hadd
  calc r 4 2 p ≤ n :=
        r_le_of_pair hn1 (hquart n hn1 (by omega) h0) (hquart (n + 1) (by omega) (by omega) h1)
    _ ≤ 1224 := by exact_mod_cast hn

/-- `Λ(4, 2) ≤ 1224`. -/
theorem runLimsup_four_two_le : runLimsup 4 2 ≤ 1224 := by
  refine limsup_le_of_le (h := ?_)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 1226] with p hp hpr using r_le_twelve_twenty_four hpr hp

/-- FC `erdos_436.variants.four_two` (`Λ(4, 2) = 1224`) holds iff `1224 ≤ r 4 2 p` for infinitely
many primes `p`. -/
theorem four_two_iff : type_of% @_root_.Erdos436.erdos_436.variants.four_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (1224 : ℕ∞) ≤ r 4 2 p := by
  constructor
  · intro h
    by_contra hn
    rw [not_frequently] at hn
    have hle : runLimsup 4 2 ≤ 1223 := by
      refine limsup_le_of_le (h := hn.mono fun p hp => ?_)
      generalize r 4 2 p = x at hp ⊢
      induction x using ENat.recTopCoe with
      | top => exact absurd le_top hp
      | coe k =>
        have : ¬ 1224 ≤ k := fun h => hp (by exact_mod_cast h)
        exact_mod_cast (show k ≤ 1223 by omega)
    have h1224 : runLimsup 4 2 = 1224 := h
    rw [h1224] at hle
    exact absurd hle (by decide)
  · intro h
    exact le_antisymm runLimsup_four_two_le (le_limsup_of_frequently_le' h)

end ErdosSwarm.Erdos436.FourTwo
