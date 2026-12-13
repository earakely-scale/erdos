import ErdosSwarm.Erdos28BaseFiveRelativeWord

/-!
# Swapping equal-width base-five blocks inside a target for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie
in `{0, 1, 3}`. Put a word `w` of base-five digits above `k` low digits `u` and below an
arbitrary high part `h`. The carry pair of `u` passes through `w`, and the digits of `h`
then act on the result. The transitions are linear, so if the carry maps of two words
differ by a factor `c` on the incoming pair, the two counts differ by the factor `c`.

The equal-width word for `m` sends every incoming pair `(a, b)` to `(8m(2a + b), 0)`.
So in every context its count is `m` times the count of the word for `1`. The two-digit
words `[3, 3]` (value `18`) and `[3, 4]` (value `23`) both send `(a, b)` to `(4a + 2b, 0)`,
so they give equal counts in every context.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- The carry transitions are linear: scaling the incoming pair scales the outgoing pair. -/
theorem foldl_baseFiveStep_smul (w : List ℕ) (c : ℕ) (p : ℕ × ℕ) :
    w.foldl (fun p r => baseFiveStep r p) (c * p.1, c * p.2) =
      (c * (w.foldl (fun p r => baseFiveStep r p) p).1,
        c * (w.foldl (fun p r => baseFiveStep r p) p).2) := by
  let scale (p : ℕ × ℕ) : ℕ × ℕ := (c * p.1, c * p.2)
  have step (p : ℕ × ℕ) (r : ℕ) : baseFiveStep r (scale p) = scale (baseFiveStep r p) := by
    unfold baseFiveStep
    split <;> simp [scale, Nat.mul_add, Nat.mul_left_comm]
  exact List.foldl_hom scale (g₁ := fun p r => baseFiveStep r p)
    (g₂ := fun p r => baseFiveStep r p) (l := w) (init := p) step

/-- A target with low part `u < 5^k`, a middle word `w` and an arbitrary high part `h`:
its count is read by running the carry pair of `u` through `w` and then through the
digits of `h`. -/
theorem sumRep_baseFive_word_context (w : List ℕ) (hw : ∀ r ∈ w, r < 5) {k u : ℕ}
    (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (Nat.ofDigits 5 w + 5 ^ w.length * h)) =
      ((Nat.digits 5 h).foldl (fun p r => baseFiveStep r p)
        (w.foldl (fun p r => baseFiveStep r p) (baseFivePair k u))).1 := by
  let v := w ++ Nat.digits 5 h
  have hv : ∀ r ∈ v, r < 5 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hw r hr
    · exact Nat.digits_lt_base (by decide) hr
  have hval : Nat.ofDigits 5 v = Nat.ofDigits 5 w + 5 ^ w.length * h := by
    rw [Nat.ofDigits_append, Nat.ofDigits_digits]
  have hlt : u + 5 ^ k * Nat.ofDigits 5 v < 5 ^ (k + v.length) := by
    have hvlt := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hv
    calc
      u + 5 ^ k * Nat.ofDigits 5 v < 5 ^ k * (Nat.ofDigits 5 v + 1) := by
        rw [Nat.mul_succ]
        omega
      _ ≤ 5 ^ k * 5 ^ v.length := Nat.mul_le_mul_left _ hvlt
      _ = _ := (pow_add _ _ _).symm
  rw [← hval, sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hlt]
  change (baseFivePair (k + v.length) (u + 5 ^ k * Nat.ofDigits 5 v)).1 = _
  rw [baseFivePair_append_word v hv hu, List.foldl_append]

/-- If the carry map of `w` is `c` times that of `w'` on the incoming pair, then in every
context the count with `w` is `c` times the count with `w'`. -/
theorem sumRep_baseFive_word_swap {w w' : List ℕ} (hw : ∀ r ∈ w, r < 5)
    (hw' : ∀ r ∈ w', r < 5) {k u : ℕ} (hu : u < 5 ^ k) (c : ℕ)
    (hfold : w.foldl (fun p r => baseFiveStep r p) (baseFivePair k u) =
      (c * (w'.foldl (fun p r => baseFiveStep r p) (baseFivePair k u)).1,
        c * (w'.foldl (fun p r => baseFiveStep r p) (baseFivePair k u)).2)) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (Nat.ofDigits 5 w + 5 ^ w.length * h)) =
      c * sumRep (digitFamily 5 {0, 1, 3})
        (u + 5 ^ k * (Nat.ofDigits 5 w' + 5 ^ w'.length * h)) := by
  rw [sumRep_baseFive_word_context w hw hu, sumRep_baseFive_word_context w' hw' hu, hfold,
    foldl_baseFiveStep_smul]

/-- The lowest digit of every equal-width word is `3`, so its value is `3` modulo `5`. -/
theorem ofDigits_baseFiveRelativeWord_mod_five (C m : ℕ) :
    Nat.ofDigits 5 (baseFiveRelativeWord C m) % 5 = 3 := by
  simp only [baseFiveRelativeWord, baseFiveShortWord, List.cons_append, Nat.ofDigits_cons]
  omega

/-- Swapping the block for `m` into any context multiplies the count by `m`: for `k` low
digits `u`, the block `B_m` of width `L` and any high part `h`,
`R(u + 5^k (B_m + 5^L h)) = m R(u + 5^k (B_1 + 5^L h))`. -/
theorem sumRep_baseFiveRelativeWord_context {C m : ℕ} (hm : 1 ≤ m) (hmC : m ≤ C) {k u : ℕ}
    (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3})
        (u + 5 ^ k * (Nat.ofDigits 5 (baseFiveRelativeWord C m) +
          5 ^ baseFiveRelativeWidth C * h)) =
      m * sumRep (digitFamily 5 {0, 1, 3})
        (u + 5 ^ k * (Nat.ofDigits 5 (baseFiveRelativeWord C 1) +
          5 ^ baseFiveRelativeWidth C * h)) := by
  have hC : 1 ≤ C := hm.trans hmC
  have hswap := sumRep_baseFive_word_swap (w := baseFiveRelativeWord C m)
    (w' := baseFiveRelativeWord C 1) (fun _ => lt_five_of_mem_baseFiveRelativeWord)
    (fun _ => lt_five_of_mem_baseFiveRelativeWord) hu m (by
      rw [foldl_baseFiveRelativeWord C hm, foldl_baseFiveRelativeWord C le_rfl]
      ext
      · ring
      · rfl) h
  rwa [length_baseFiveRelativeWord hmC, length_baseFiveRelativeWord hC] at hswap

/-- The two-digit words `[3, 3]` and `[3, 4]` have the same carry map. -/
theorem foldl_baseFive_three_three_eq_three_four (p : ℕ × ℕ) :
    [3, 3].foldl (fun p r => baseFiveStep r p) p = (4 * p.1 + 2 * p.2, 0) ∧
      [3, 4].foldl (fun p r => baseFiveStep r p) p = (4 * p.1 + 2 * p.2, 0) := by
  constructor <;> simp only [List.foldl_cons, List.foldl_nil, baseFiveStep] <;>
    ext <;> simp only [Nat.mul_zero, Nat.add_zero] <;> ring

/-- The neutral pair: the blocks `18 = [3, 3]` and `23 = [3, 4]` give equal counts in every
context, `R(u + 5^k (18 + 25 h)) = R(u + 5^k (23 + 25 h))`. -/
theorem sumRep_baseFive_eighteen_context_eq_twentyThree {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (18 + 25 * h)) =
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (23 + 25 * h)) := by
  have hswap := sumRep_baseFive_word_swap (w := [3, 3]) (w' := [3, 4]) (by decide)
    (by decide) hu 1 (by
      rw [(foldl_baseFive_three_three_eq_three_four _).1,
        (foldl_baseFive_three_three_eq_three_four _).2, one_mul, one_mul]) h
  simpa [Nat.ofDigits] using hswap

end ErdosSwarm.Erdos28Windows
