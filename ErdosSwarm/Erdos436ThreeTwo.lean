import FormalConjectures.ErdosProblems.«436»
import ErdosSwarm.Erdos436TwoTwo

/-!
# Erdős Problem 436: `Λ(3, 2) ≤ 77` (upper half of Dunton's theorem)

`r 3 2 p` is the least `n ≥ 1` such that `n` and `n + 1` are both nonzero cubic residues modulo
`p`, and `Λ(3, 2)` is its limsup over primes. FC `erdos_436.variants.three_two` says
`Λ(3, 2) = 77` (Dunton 1965). This file proves the upper half and reduces the rest.

* `r_le_seventyseven`: for every prime `p ≥ 79`, `r 3 2 p ≤ 77`.
* `runLimsup_three_two_le`: `Λ(3, 2) ≤ 77`.
* `three_two_iff`: FC `three_two` holds iff `77 ≤ r 3 2 p` for infinitely many primes `p`
  (frequently along `atTop ⊓ 𝓟 {p | p.Prime}`). That lower half needs primes with a prescribed
  cubic character at `2, 3, …, 73` (Chebotarev), and it is not proved here.

Proof of the upper bound. Let `p ≥ 79` be prime.
1. If `3 ∤ p − 1`, then `x ↦ x³` is a bijection on `(ZMod p)ˣ`, so every `1 ≤ n ≤ 78` is a cube
   (`cubeChar_zero`, with the zero map).
2. If `3 ∣ p − 1`, take a generator `g` of `(ZMod p)ˣ` and the discrete logarithm `L` to the base
   `g`. Then `f n = L n mod 3` is additive on products, and `f n = 0` makes `n` a cube
   (`exists_cubeChar_of_dvd`).
3. In both cases `f : ℕ → ZMod 3` is additive on `1, …, 78`, so `f` is determined by its values at
   the 21 primes `2, 3, …, 73`. A depth-first search over these values (`dfs`, checked by
   `decide +kernel` in `cert`) shows that every such `f` has some `1 ≤ n ≤ 77` with
   `f n = f (n + 1) = 0`. Stage `i` of `stages` lists the pairs `(n, n + 1)` that become
   determined when the `i`-th prime is assigned, each number written as its list of prime indices.
   `dfs_sound` turns `cert` into this statement for an arbitrary `f` (`exists_pair`).
-/

open Filter

namespace ErdosSwarm.Erdos436.ThreeTwo

open _root_.Erdos436 ErdosSwarm.Erdos436

/- ### The finite search -/

/-- The primes up to `73`. -/
def Pr : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- The product of the primes with indices `l`. -/
def prodL (l : List ℕ) : ℕ := (l.map fun j => Pr.getD j 0).prod

/-- Value of an additive map at the product of the primes with indices `l`, from a partial
assignment `pre` of its values at the primes. -/
def evP (pre : List (ZMod 3)) (l : List ℕ) : ZMod 3 := (l.map fun j => pre.getD j 0).sum

/-- Some pair of the stage has both values `0`. -/
def hitB (pre : List (ZMod 3)) (st : List (List ℕ × List ℕ)) : Bool :=
  st.any fun ab => evP pre ab.1 == 0 && evP pre ab.2 == 0

/-- Every extension of `pre` through the stages hits a pair. -/
def dfs : List (List (List ℕ × List ℕ)) → List (ZMod 3) → Bool
  | [], _ => false
  | st :: rest, pre => [0, 1, 2].all fun c => hitB (pre ++ [c]) st || dfs rest (pre ++ [c])

/-- Stage `i` only uses the primes with index `< d + i`. -/
def WF : List (List (List ℕ × List ℕ)) → ℕ → Bool
  | [], _ => true
  | st :: rest, d => st.all (fun ab => ab.1.all (· < d) && ab.2.all (· < d)) && WF rest (d + 1)

/-- Stage `i`: the pairs `(n, n + 1)` with `n ≥ 1`, `n + 1 ≤ 78`, whose larger prime factor
index is `i`, as lists of prime indices. -/
def stages : List (List (List ℕ × List ℕ)) := [
  -- stage 0 (p = 2)
  [([], [0])],
  -- stage 1 (p = 3)
  [([0], [1]), ([1], [0, 0]), ([0, 0, 0], [1, 1])],
  -- stage 2 (p = 5)
  [([0, 0], [2]), ([2], [0, 1]), ([1, 1], [0, 2]), ([1, 2], [0, 0, 0, 0]), ([0, 0, 0, 1], [2, 2])],
  -- stage 3 (p = 7)
  [([0, 1], [3]), ([3], [0, 0, 0]), ([0, 3], [1, 2]), ([0, 0, 2], [1, 3]), ([1, 1, 1], [0, 0, 3]), ([2, 3], [0, 0, 1, 1]), ([0, 0, 0, 0, 1], [3, 3]), ([3, 3], [0, 2, 2]), ([1, 1, 3], [0, 0, 0, 0, 0, 0])],
  -- stage 4 (p = 11)
  [([0, 2], [4]), ([4], [0, 0, 1]), ([1, 3], [0, 4]), ([0, 0, 0, 0, 0], [1, 4]), ([0, 0, 4], [1, 1, 2]), ([0, 1, 1, 1], [2, 4]), ([2, 4], [0, 0, 0, 3])],
  -- stage 5 (p = 13)
  [([0, 0, 1], [5]), ([5], [0, 3]), ([2, 2], [0, 5]), ([0, 5], [1, 1, 1]), ([1, 5], [0, 0, 0, 2]), ([0, 0, 0, 0, 0, 0], [2, 5]), ([2, 5], [0, 1, 4]), ([3, 4], [0, 1, 5])],
  -- stage 6 (p = 17)
  [([0, 0, 0, 0], [6]), ([6], [0, 1, 1]), ([1, 4], [0, 6]), ([0, 6], [2, 3]), ([0, 2, 2], [1, 6]), ([1, 6], [0, 0, 5])],
  -- stage 7 (p = 19)
  [([0, 1, 1], [7]), ([7], [0, 0, 2]), ([0, 7], [1, 5]), ([0, 0, 0, 3], [1, 7]), ([1, 2, 2], [0, 0, 7]), ([0, 0, 7], [3, 4])],
  -- stage 8 (p = 23)
  [([0, 4], [8]), ([8], [0, 0, 0, 1]), ([1, 1, 2], [0, 8]), ([0, 0, 6], [1, 8]), ([1, 8], [0, 2, 3])],
  -- stage 9 (p = 29)
  [([0, 0, 3], [9]), ([9], [0, 1, 2]), ([1, 7], [0, 9])],
  -- stage 10 (p = 31)
  [([0, 1, 2], [10]), ([10], [0, 0, 0, 0, 0]), ([0, 10], [1, 1, 3])],
  -- stage 11 (p = 37)
  [([0, 0, 1, 1], [11]), ([11], [0, 7]), ([0, 11], [1, 2, 2])],
  -- stage 12 (p = 41)
  [([0, 0, 0, 2], [12]), ([12], [0, 1, 3])],
  -- stage 13 (p = 43)
  [([0, 1, 3], [13]), ([13], [0, 0, 4])],
  -- stage 14 (p = 47)
  [([0, 8], [14]), ([14], [0, 0, 0, 0, 1])],
  -- stage 15 (p = 53)
  [([0, 0, 5], [15]), ([15], [0, 1, 1, 1])],
  -- stage 16 (p = 59)
  [([0, 9], [16]), ([16], [0, 0, 1, 2])],
  -- stage 17 (p = 61)
  [([0, 0, 1, 2], [17]), ([17], [0, 10])],
  -- stage 18 (p = 67)
  [([0, 1, 4], [18]), ([18], [0, 0, 6])],
  -- stage 19 (p = 71)
  [([0, 2, 3], [19]), ([19], [0, 0, 0, 1, 1])],
  -- stage 20 (p = 73)
  [([0, 0, 0, 1, 1], [20]), ([20], [0, 11])]]

/-- Every pair in `stages` is `(n, n + 1)` for some `1 ≤ n ≤ 77`. -/
def PairsB : Bool :=
  stages.all fun st => st.all fun ab => 1 ≤ prodL ab.1 && prodL ab.1 ≤ 77 && prodL ab.2 == prodL ab.1 + 1

theorem stages_wf : WF stages 1 = true := by decide

theorem pairsB : PairsB = true := by decide

set_option maxRecDepth 100000 in
/-- **The search**: every assignment of values in `ZMod 3` to the primes `≤ 73` hits a pair. -/
theorem cert : dfs stages [] = true := by decide +kernel

/-- Value of `g` (values at prime indices) at the product of the primes with indices `l`. -/
def ev (g : ℕ → ZMod 3) (l : List ℕ) : ZMod 3 := (l.map g).sum

theorem ev_eq_evP {g : ℕ → ZMod 3} {pre : List (ZMod 3)} {l : List ℕ}
    (hg : ∀ j < pre.length, g j = pre.getD j 0) (hl : l.all (· < pre.length) = true) :
    ev g l = evP pre l := by
  unfold ev evP
  congr 1
  apply List.map_congr_left
  intro j hj
  exact hg j (by simpa using List.all_eq_true.1 hl j hj)

theorem dfs_sound : ∀ (S : List (List (List ℕ × List ℕ))) (pre : List (ZMod 3)),
    WF S (pre.length + 1) = true → dfs S pre = true → ∀ g : ℕ → ZMod 3,
    (∀ j < pre.length, g j = pre.getD j 0) →
    ∃ st ∈ S, ∃ ab ∈ st, ev g ab.1 = 0 ∧ ev g ab.2 = 0
  | [], _, _, h, _, _ => by simp [dfs] at h
  | st :: rest, pre, hwf, h, g, hg => by
    simp only [WF, Bool.and_eq_true] at hwf
    have hc : g pre.length ∈ ([0, 1, 2] : List (ZMod 3)) :=
      (by decide : ∀ c : ZMod 3, c ∈ ([0, 1, 2] : List (ZMod 3))) _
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

/-- An additive map on `1, …, 78` is determined by its values at the primes. -/
theorem f_prodL {f : ℕ → ZMod 3}
    (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 78 → f (a * b) = f a + f b) :
    ∀ l : List ℕ, 1 ≤ prodL l → prodL l ≤ 78 → f (prodL l) = ev (fun j => f (Pr.getD j 0)) l
  | [], _, _ => by
    have h := hf 1 1 le_rfl le_rfl (by norm_num)
    simp only [mul_one] at h
    simpa [prodL, ev] using h
  | j :: l, h1, h78 => by
    have hP : prodL (j :: l) = Pr.getD j 0 * prodL l := by simp [prodL]
    rw [hP] at h1 h78 ⊢
    have hx : 1 ≤ Pr.getD j 0 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at h1; omega
    have hy : 1 ≤ prodL l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h1; omega
    rw [hf _ _ hx hy h78, f_prodL hf l hy (le_trans (Nat.le_mul_of_pos_left _ hx) h78)]
    simp [ev]

/-- **Combinatorial core.** Every `f : ℕ → ZMod 3` that is additive on products `≤ 78` has some
`1 ≤ n ≤ 77` with `f n = f (n + 1) = 0`. -/
theorem exists_pair {f : ℕ → ZMod 3}
    (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 78 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 77 ∧ f n = 0 ∧ f (n + 1) = 0 := by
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

/- ### Cubic characters -/

/-- A `ZMod 3`-valued "cubic character" on `1, …, 78`: additive on products `≤ 78`, and zero
only at cubes. -/
def CubeChar (p : ℕ) (f : ℕ → ZMod 3) : Prop :=
  (∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 78 → f (a * b) = f a + f b) ∧
    ∀ n, 1 ≤ n → n ≤ 78 → f n = 0 → IsPowerResidue 3 p n

theorem natCast_ne_zero_of_lt {p n : ℕ} (hn : 1 ≤ n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- If `3 ∤ p − 1`, every nonzero residue is a cube. -/
theorem cubeChar_zero {p : ℕ} [hp : Fact p.Prime] (h79 : 79 ≤ p) (h3 : ¬ 3 ∣ p - 1) :
    CubeChar p (fun _ => 0) := by
  refine ⟨fun a b _ _ _ => by simp, fun n hn hn78 _ => ?_⟩
  have hne := natCast_ne_zero_of_lt (p := p) hn (by omega)
  have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3))
  refine ⟨hne, ((powCoprime hcop).symm (Units.mk0 _ hne) : ZMod p), ?_⟩
  have := (powCoprime hcop).apply_symm_apply (Units.mk0 _ hne)
  rw [powCoprime_apply] at this
  rw [← Units.val_pow_eq_pow_val, this, Units.val_mk0]

/-- If `3 ∣ p − 1`, the discrete logarithm mod `3` is a cubic character. -/
theorem exists_cubeChar_of_dvd {p : ℕ} [hp : Fact p.Prime] (h79 : 79 ≤ p) (h3 : 3 ∣ p - 1) :
    ∃ f, CubeChar p f := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hlog : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = x := fun x =>
    Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 (hg x))
  choose L hL using hlog
  classical
  let f : ℕ → ZMod 3 := fun n =>
    if h : (n : ZMod p) = 0 then 0 else ((L (Units.mk0 _ h) : ℕ) : ZMod 3)
  refine ⟨f, fun a b ha hb hab => ?_, fun n hn hn78 hf => ?_⟩
  · have ha0 := natCast_ne_zero_of_lt (p := p) ha (by nlinarith)
    have hb0 := natCast_ne_zero_of_lt (p := p) hb (by nlinarith)
    have hab0 := natCast_ne_zero_of_lt (p := p) (n := a * b) (Nat.mul_pos ha hb) (by omega)
    simp only [f, dif_neg ha0, dif_neg hb0, dif_neg hab0]
    have hmk : Units.mk0 ((a * b : ℕ) : ZMod p) hab0 = Units.mk0 _ ha0 * Units.mk0 _ hb0 := by
      ext; simp
    have he : g ^ L (Units.mk0 ((a * b : ℕ) : ZMod p) hab0) =
        g ^ (L (Units.mk0 _ ha0) + L (Units.mk0 _ hb0)) := by
      rw [pow_add, hL, hL, hL, hmk]
    rw [pow_eq_pow_iff_modEq, hord] at he
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    exact he.of_dvd h3
  · have hn0 := natCast_ne_zero_of_lt (p := p) hn (by omega)
    simp only [f, dif_neg hn0] at hf
    rw [ZMod.natCast_eq_zero_iff] at hf
    obtain ⟨j, hj⟩ := hf
    refine ⟨hn0, ((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hj, hL, Units.val_mk0]

theorem exists_cubeChar {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) : ∃ f, CubeChar p f := by
  have := Fact.mk hp
  by_cases h3 : 3 ∣ p - 1
  · exact exists_cubeChar_of_dvd h79 h3
  · exact ⟨_, cubeChar_zero h79 h3⟩

/- ### The bound -/

/-- **Upper bound**: for every prime `p ≥ 79`, `r 3 2 p ≤ 77`. -/
theorem r_le_seventyseven {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) : r 3 2 p ≤ 77 := by
  obtain ⟨f, hadd, hcube⟩ := exists_cubeChar hp h79
  obtain ⟨n, hn1, hn77, h0, h1⟩ := exists_pair hadd
  calc r 3 2 p ≤ n :=
        r_le_of_pair hn1 (hcube n hn1 (by omega) h0) (hcube (n + 1) (by omega) (by omega) h1)
    _ ≤ 77 := by exact_mod_cast hn77

/-- `Λ(3, 2) ≤ 77`. -/
theorem runLimsup_three_two_le : runLimsup 3 2 ≤ 77 := by
  refine limsup_le_of_le (h := ?_)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 79] with p hp hpr using r_le_seventyseven hpr hp

/-- FC `erdos_436.variants.three_two` (`Λ(3, 2) = 77`, Dunton) holds iff `77 ≤ r 3 2 p` for
infinitely many primes `p`. -/
theorem three_two_iff : type_of% @_root_.Erdos436.erdos_436.variants.three_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (77 : ℕ∞) ≤ r 3 2 p := by
  constructor
  · intro h
    by_contra hn
    rw [not_frequently] at hn
    have hle : runLimsup 3 2 ≤ 76 := by
      refine limsup_le_of_le (h := hn.mono fun p hp => ?_)
      generalize r 3 2 p = x at hp ⊢
      induction x using ENat.recTopCoe with
      | top => exact absurd le_top hp
      | coe k =>
        have : ¬ 77 ≤ k := fun h => hp (by exact_mod_cast h)
        exact_mod_cast (show k ≤ 76 by omega)
    have h77 : runLimsup 3 2 = 77 := h
    rw [h77] at hle
    exact absurd hle (by decide)
  · intro h
    exact le_antisymm runLimsup_three_two_le (le_limsup_of_frequently_le' h)

end ErdosSwarm.Erdos436.ThreeTwo
