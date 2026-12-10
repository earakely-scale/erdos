import ErdosSwarm.Erdos28Windows

/-!
# The first cap-five obstruction for Erdős Problem 28

Some set of naturals represents every target from zero through 69 using at most
five ordered pairs per target. Every set representing all targets through 70
has at least six ordered pairs at one of those targets.

To replay the finite search, encode a candidate set `S` by the integer
`∑ a ∈ S, b^a`. In its square the digit at position `n` counts ordered pairs
with sum `n` whenever `b > S.card`. This lets the kernel test a search node by
integer arithmetic while following the choices of the verified window search.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

private def encoding (b : ℕ) (S : Finset ℕ) : ℕ := ∑ a ∈ S, b ^ a

private theorem sum_digits_succ (b m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m + 1), f i * b ^ i =
      f 0 + b * ∑ i ∈ range m, f (i + 1) * b ^ i := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ, mul_comm, mul_assoc, add_comm]

private theorem read_digit {b m n : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < b) (hn : n < m) :
    (∑ i ∈ range m, f i * b ^ i) / b ^ n % b = f n := by
  induction n generalizing m f with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      rw [sum_digits_succ, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
      rw [sum_digits_succ, pow_succ' b n, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih _ (fun i => hf (i + 1)) (by omega)

private theorem encoding_digit {b k : ℕ} (S : Finset ℕ) (hS : S ⊆ range k) (hk : k < b) (n : ℕ) :
    encoding b S * encoding b S / b ^ n % b = cnt S n := by
  classical
  let length := 2 * k + n + 1
  have maps (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : p.1 + p.2 ∈ range length := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have := mem_range.mp (hS ha)
    have := mem_range.mp (hS hb)
    apply mem_range.mpr
    dsimp [length]
    omega
  have fiber (i : ℕ) : ((S ×ˢ S).filter (fun p => p.1 + p.2 = i)).card = cnt S i := by
    rw [cnt_eq_sumRep, sumRep_def]
    congr 1
    ext p
    simp [and_comm]
  have sq : encoding b S * encoding b S = ∑ i ∈ range length, cnt S i * b ^ i := calc
    _ = ∑ p ∈ S ×ˢ S, b ^ (p.1 + p.2) := by
      simp [encoding, sum_mul, mul_sum, sum_product, pow_add, mul_comm]
    _ = _ := by simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, fiber] using
      (sum_fiberwise_of_maps_to' maps (fun i => b ^ i)).symm
  rw [sq]
  apply read_digit
  · intro i
    exact (card_filter_le ..).trans_lt ((card_le_card hS).trans_lt (by simpa using hk))
  · dsimp [length]
    omega

/-- Search through the remaining positions, keeping the encoded set and the
place value of the next decision. -/
private def digitSearch (b B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m + 1, place, v =>
    let extend := fun w =>
      let count := w * w / place % b
      (decide (1 ≤ count) && decide (count ≤ B)) && digitSearch b B m (place * b) w
    extend (v + place) || extend v

private theorem digitSearch_eq_go {b : ℕ} (B m k : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (hb : k + m < b) :
    digitSearch b B m (b ^ k) (encoding b S) = go 0 B m k S := by
  induction m generalizing k S with
  | zero => rfl
  | succ m ih =>
    have hnext : insert k S ⊆ range (k + 1) := range_add_one ▸ insert_subset_insert k hS
    have hskip : S ⊆ range (k + 1) := (subset_insert k S).trans hnext
    have hnew : encoding b (insert k S) = encoding b S + b ^ k := by
      have hk : k ∉ S := fun h => (Nat.lt_irrefl k) (mem_range.mp (hS h))
      simp [encoding, hk, add_comm]
    have hbase : k + 1 < b := by omega
    simp only [digitSearch, go, ← hnew, ← pow_succ,
      encoding_digit _ hnext hbase k, encoding_digit _ hskip hbase k,
      ih _ _ hnext (by omega), ih _ _ hskip (by omega), ok, Nat.zero_le, decide_true,
      Bool.not_true, Bool.false_or]

/-- An explicit set representing every target from zero through 69 at cap five. -/
def witness69 : Finset ℕ := {0, 1, 2, 3, 4, 6, 11, 12, 18, 22, 26, 31, 39, 44, 52, 58, 65}

theorem witness69_cnt : ∀ n < 70, 1 ≤ cnt witness69 n ∧ cnt witness69 n ≤ 5 := by
  decide +kernel

theorem feasible_zero_five_sixtynine : Feasible 0 5 69 := by
  refine ⟨witness69, by decide +kernel, fun n _ hn => ?_⟩
  rw [← cnt_eq_sumRep]
  exact witness69_cnt n (by omega)

private theorem replay_seventy : digitSearch 72 5 71 1 0 = false := by
  -- Split the first six decisions so the kernel can replay smaller subtrees independently.
  iterate 6
    all_goals
      rw [digitSearch, Bool.or_eq_false_iff]
      constructor <;> apply Bool.and_eq_false_iff.mpr <;>
        first | exact Or.inl (by decide +kernel) | right
  all_goals decide +kernel

/-- No subset of `{0, …, 70}` realizes all targets through 70 at cap five. -/
theorem not_feasible_zero_five_seventy : ¬ Feasible 0 5 70 := by
  rw [← search_iff]
  change go 0 5 71 0 ∅ ≠ true
  rw [← digitSearch_eq_go (b := 72) 5 71 0 ∅ (by simp) (by decide)]
  change digitSearch 72 5 71 1 0 ≠ true
  simp [replay_seventy]

/-- A zero-start window admits between one and five ordered representations at
every target exactly when its endpoint is less than 70. -/
theorem feasible_zero_five_iff (N : ℕ) : Feasible 0 5 N ↔ N < 70 :=
  feasible_iff_lt_of_cutoff feasible_zero_five_sixtynine not_feasible_zero_five_seventy
    (by decide) N

end ErdosSwarm.Erdos28Windows
