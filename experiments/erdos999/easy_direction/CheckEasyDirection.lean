import ErdosSwarm

/-!
# Check: Erdős #999, the easy direction of the Duffin–Schaeffer conjecture

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos999/easy_direction/CheckEasyDirection.lean`
-/

open MeasureTheory

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos999.erdos_999.variants.easy_direction :=
  @ErdosSwarm.Results.erdos_999_variants_easy_direction

-- The same statement, written out token for token as in FC 999.lean:63-65.
section Literal

open Erdos999

example (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (h : ∀ᵐ x : ℝ, IsApproximable f x) :
    ¬ Summable fun q : ℕ ↦ (Nat.totient q : ℝ) * f q / q :=
  ErdosSwarm.Erdos999.easy_direction f hf h

end Literal

-- The Borel–Cantelli measure bound for one `q`: `vol(s q ∩ [1, 2]) ≤ 8 φ(q) f(q) / q`.
example (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (Q q : ℕ) (hr : f q / q < 1) :
    volume (ErdosSwarm.Erdos999.approxSet f Q q ∩ Set.Icc 1 2) ≤
      ENNReal.ofReal (8 * ((Nat.totient q : ℝ) * f q / q)) :=
  ErdosSwarm.Erdos999.volume_approxSet_le hf hr

-- Contrapositive instance: with `f(q) = 1/q²` the series `∑ φ(q)/q³` converges, so it is not the
-- case that almost every real has infinitely many reduced `p/q` with `|x − p/q| < 1/q³`.
example : ¬ ∀ᵐ x : ℝ, Erdos999.IsApproximable (fun q => 1 / (q : ℝ) ^ 2) x := by
  intro h
  refine ErdosSwarm.Erdos999.easy_direction _ (fun q => by positivity) h ?_
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [div_le_div_iff₀ hq' (by positivity)]
  calc (Nat.totient q : ℝ) * (1 / (q : ℝ) ^ 2) * (q : ℝ) ^ 2 = Nat.totient q := by
        field_simp
    _ ≤ q := ht
    _ = 1 * q := (one_mul _).symm

#print axioms ErdosSwarm.Results.erdos_999_variants_easy_direction
#print axioms ErdosSwarm.Erdos999.easy_direction
#print axioms ErdosSwarm.Erdos999.volume_approxSet_le
