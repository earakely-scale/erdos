import ErdosSwarm

/-!
# Check: Erdős #282, `Erdos282.erdos_282.variants.fibonacci`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos282/fibonacci/CheckFibonacci.lean`
-/

open Filter

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos282.erdos_282.variants.fibonacci :=
  @ErdosSwarm.Results.erdos_282_variants_fibonacci

-- The same statement, written out token for token as in FC.
example {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    _root_.Erdos282.greedyUnitFractionRem .univ x =ᶠ[atTop] 0 :=
  ErdosSwarm.Erdos282.fibonacci hx

-- A concrete run: `2/3 = 1/2 + 1/6`. The first remainder is `1/6`, the second is `0`.
example : _root_.Erdos282.greedyUnitFractionRem .univ (2 / 3) 0 = 1 / 6 := by
  rw [ErdosSwarm.Erdos282.rem_zero (A := .univ) (by norm_num) (fun _ _ => trivial)]
  have : ⌈1 / (2 / 3 : ℚ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [this]; norm_num
example : _root_.Erdos282.greedyUnitFractionRem .univ (2 / 3) 1 = 0 := by
  rw [ErdosSwarm.Erdos282.rem_succ (A := .univ) (by norm_num) (fun _ _ => trivial)]
  have h2 : ⌈1 / (2 / 3 : ℚ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [h2, ErdosSwarm.Erdos282.rem_zero (by norm_num)]
  · have h6 : ⌈1 / ((2 / 3 : ℚ) - 1 / ((2 : ℕ) : ℚ))⌉₊ = 6 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [h6]; norm_num
  · intro m hm
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_singleton_iff]
    rintro rfl
    norm_num at hm

-- A three-step run: `4/5 = 1/2 + 1/4 + 1/20`, so the remainder after three steps is `0`
-- (and it stays `0`).
example : _root_.Erdos282.greedyUnitFractionRem .univ (4 / 5) 2 = 0 := by
  rw [ErdosSwarm.Erdos282.rem_succ (A := .univ) (by norm_num) (fun _ _ => trivial)]
  have h2 : ⌈1 / (4 / 5 : ℚ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have h4 : ⌈1 / ((4 / 5 : ℚ) - 1 / ((2 : ℕ) : ℚ))⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [h2, ErdosSwarm.Erdos282.rem_succ (by norm_num)]
  · rw [h4, ErdosSwarm.Erdos282.rem_zero (by norm_num)]
    · have h20 : ⌈1 / ((4 / 5 : ℚ) - 1 / ((2 : ℕ) : ℚ) - 1 / ((4 : ℕ) : ℚ))⌉₊ = 20 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [h20]; norm_num
    · intro m hm
      have : (20 : ℚ) ≤ m := by norm_num at hm; exact_mod_cast hm
      refine ⟨⟨trivial, ?_⟩, ?_⟩ <;> simp only [Set.mem_singleton_iff] <;> rintro rfl <;>
        norm_num at this
  · intro m hm
    have : (3 : ℚ) < m := by norm_num at hm; linarith
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_singleton_iff]
    rintro rfl
    norm_num at this

-- The proof only needs every natural number `≥ 1 / x` to be available: e.g. it also runs with
-- `A = {n | 2 ≤ n}`, starting from any `x ∈ (0, 1)`.
example {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    _root_.Erdos282.greedyUnitFractionRem {n | 2 ≤ n} x =ᶠ[atTop] 0 := by
  obtain ⟨T, hT⟩ := ErdosSwarm.Erdos282.eventually_zero (x.num.toNat + 1) x (by omega) hx.1 hx.2
    {n | 2 ≤ n} (fun m hm => by
      have h1 : (1 : ℚ) < 1 / x := by rw [lt_div_iff₀ hx.1]; simpa using hx.2
      have : (1 : ℚ) < m := lt_of_lt_of_le h1 hm
      show 2 ≤ m
      exact_mod_cast this)
  exact eventually_atTop.2 ⟨T, hT⟩

-- Once the remainder is `≤ 0` it stays `0`.
example (A : Set ℕ) (t : ℕ) : _root_.Erdos282.greedyUnitFractionRem A 0 t = 0 :=
  ErdosSwarm.Erdos282.rem_of_nonpos A le_rfl t

#print axioms ErdosSwarm.Results.erdos_282_variants_fibonacci
#print axioms ErdosSwarm.Erdos282.fibonacci
#print axioms ErdosSwarm.Erdos282.eventually_zero
