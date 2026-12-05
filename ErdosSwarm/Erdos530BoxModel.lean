import ErdosSwarm.Erdos530SymbolSpace

/-!
# The box-model criterion for Erdős problem 530

The box-model corollary following Proposition 7.2 of the October 2026 sidon-palomar
report reduces integer coordinates modulo a prime `p`. If each coordinate has
diameter strictly less than `p`, this reduction preserves distinct points. The
result applies to arbitrary translates and any type of coordinate indices.

Lean checks the box criterion and finite inequality (8) at `h = B.card` from
§4 of `experiments/erdos530/lower-middle-energy/NOTES.md`. For a given prime sequence,
`Erdos530SymbolAsymptotic.lean` proves the conditional asymptotic bounds in §4.
The October report uses the prime number theorem to choose primes for its uniform
box-width corollary. That step has a paper proof. Deriving a suitable restriction
from popular differences remains open.

[October report, box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L796-L812).
-/

namespace ErdosSwarm.Erdos530SymbolSpace

/-- An injective, sum-preserving integer labelling of coordinate diameters less than
`p` distinguishes all symbols over `ZMod p`. -/
theorem classCount_eq_card_of_int_box {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) {ι : Type*} (f : B → ι → ℤ) (hf : PreservesSums B f)
    (hinj : Function.Injective f) (hbox : ∀ a b : B, ∀ i, |f a i - f b i| < (p : ℤ)) :
    classCount (ZMod p) B = B.card := by
  let g (a : B) (i : ι) : ZMod p := f a i
  apply classCount_eq_card_of_injective (ZMod p) B g
  · intro a b c d habcd
    funext i
    have hi : f a i + f b i = f c i + f d i := congrFun (hf a b c d habcd) i
    simpa only [Pi.add_apply, g, Int.cast_add] using
      congrArg (fun z : ℤ => (z : ZMod p)) hi
  · intro a b hab
    apply hinj
    funext i
    have hi : (f b i : ZMod p) = (f a i : ZMod p) := congrFun hab.symm i
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hi) (hbox a b i))

/-- Inequality (8) with every point of the box model counted, at an odd prime. -/
theorem exists_sidon_subset_of_int_box {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : Type*} [AddCommMonoid α]
    (B : Finset α) {ι : Type*} (f : B → ι → ℤ) (hf : PreservesSums B f)
    (hinj : Function.Injective f) (hbox : ∀ a b : B, ∀ i, |f a i - f b i| < (p : ℤ)) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ p ^ 2 * B.card ≤ p ^ 3 * S.card + B.card.choose 2 := by
  have h := classCount_eq_card_of_int_box B f hf hinj hbox
  simpa only [ZMod.card] using exists_sidon_subset_of_classCount
    (Erdos530PrimeField.two_ne_zero_zmod hp) B B.card h.ge

end ErdosSwarm.Erdos530SymbolSpace
