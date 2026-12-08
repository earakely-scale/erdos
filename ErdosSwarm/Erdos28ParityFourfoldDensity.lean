import ErdosSwarm.Erdos28FamilyFourfoldDensity
import ErdosSwarm.Erdos28MixedFourfoldMass

/-!
# Four ordered representations within each parity class

An odd sum from `A + A` uses one even and one odd summand. A cap on the
representations of even targets bounds all representation counts within each
parity class. Positive lower density of the mixed sumset then forces linear
fourfold square mass separately in both classes. Dividing by the squared cap
gives positive lower density for each class's fourfold targets.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- The odd targets of a sumset are exactly the sums of one even and one odd member. -/
theorem evenPart_add_oddPart (A : Set ℕ) :
    {a ∈ A | Even a} + {a ∈ A | Odd a} = (A + A) ∩ {s | Odd s} := by
  ext s
  constructor
  · rintro ⟨e, ⟨he, heven⟩, o, ⟨ho, hodd⟩, rfl⟩
    exact ⟨⟨e, he, o, ho, rfl⟩, heven.add_odd hodd⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hodd⟩
    rcases Nat.even_or_odd a with he | ho
    · exact ⟨a, ⟨ha, he⟩, b, ⟨hb, (Nat.odd_add'.mp hodd).mpr he⟩, rfl⟩
    · exact ⟨b, ⟨hb, (Nat.odd_add.mp hodd).mp ho⟩, a, ⟨ha, ho⟩, Nat.add_comm b a⟩

/-- If the sumset is cofinite, the sums with one summand of each parity have density one half. -/
theorem hasDensity_evenPart_add_oddPart_of_cofinite (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ({a ∈ A | Even a} + {a ∈ A | Odd a}).HasDensity (1 / 2) := by
  rw [evenPart_add_oddPart]
  have hper : Function.Periodic (Odd : ℕ → Prop) 2 := fun n => propext (by simp [Nat.odd_iff])
  have hodd : {s : ℕ | Odd s}.HasDensity (1 / 2) := by
    have hcount : Nat.count Odd 2 = 1 := by decide
    simpa only [hcount, Nat.cast_one, Nat.cast_ofNat] using
      Erdos929.hasDensity_of_periodic (by decide : 0 < 2) hper
  apply Erdos955.hasDensity_of_agree_off hodd (Nat.hasDensity_zero_of_finite hA)
  intro s hs
  exact and_iff_right (by simpa using hs : s ∈ A + A)

/-- A class whose internal sums are even inherits the cap at every target. -/
private theorem sumRep_le_of_even_internal_sums {A : Set ℕ} {P : ℕ → Prop} {M : ℕ}
    (hadd : ∀ ⦃a b⦄, P a → P b → Even (a + b))
    (hcap : ∀ s, Even s → sumRep A s ≤ M) (s : ℕ) :
    sumRep {a ∈ A | P a} s ≤ M := by
  classical
  rcases Nat.eq_zero_or_pos (sumRep {a ∈ A | P a} s) with hzero | hpos
  · exact hzero.trans_le (Nat.zero_le M)
  rw [sumRep_def] at hpos
  obtain ⟨⟨a, b⟩, hab⟩ := card_pos.mp hpos
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hab
  obtain ⟨rfl, ⟨_, ha⟩, _, hb⟩ := hab
  refine le_trans ?_ (hcap (a + b) (hadd ha hb))
  simp only [sumRep_def]
  apply card_le_card
  intro p hp
  simp only [mem_filter, Set.mem_ofPred_eq] at hp ⊢
  obtain ⟨hsum, ⟨ha, _⟩, hb, _⟩ := hp
  exact ⟨hsum, ha, hb⟩

/-- A cap of `M` bounds the square mass at each fourfold target by `M²`.
An eventual mass coefficient `c` therefore gives a lower density of at least `c/M²`. -/
theorem div_sq_le_lowerDensity_four_le_sumRep_of_mass (A : Set ℕ) {c : ℝ} {M : ℕ}
    (hmass : ∀ᶠ X : ℕ in atTop, c * X ≤ (fourfoldSquareMass A X : ℝ))
    (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M) :
    c / (M : ℝ) ^ 2 ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  let H := {s : ℕ | 4 ≤ sumRep A s}
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (H.partialDensity_le_one Set.univ)) ?_
  filter_upwards [hmass, eventually_gt_atTop 0] with X hmassX hX
  have hcount : fourfoldSquareMass A X ≤ M ^ 2 * prefixCount H X := by
    simpa [H] using
      sum_fourfoldSquareMass_le_mul_prefixCount (fun _ : Fin 1 => A) (fun _ => hcap) X
  have hbound : (fourfoldSquareMass A X : ℝ) ≤ (M : ℝ) ^ 2 * prefixCount H X := by
    exact_mod_cast hcount
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hX)).mpr
  simpa only [mul_comm ((M : ℝ) ^ 2), prefixCount] using hmassX.trans hbound

/-- A dense mixed sumset with both internal representation functions bounded has
a positive lower density of fourfold targets in the first summand. -/
theorem lowerDensity_four_le_sumRep_pos_of_add (A B : Set ℕ) {K M : ℕ}
    (hmix : 0 < (A + B).lowerDensity) (hA : ∀ s, sumRep A s ≤ K)
    (hB : ∀ s, sumRep B s ≤ M) : 0 < {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨c, hc, hmass⟩ := exists_pos_eventually_le_fourfoldSquareMass_of_add A B hmix hB
  exact (div_pos hc (by positivity)).trans_le
    (div_sq_le_lowerDensity_four_le_sumRep_of_mass A hmass (Nat.succ_pos K)
      fun s => (hA s).trans (Nat.le_succ K))

/-- If the odd represented sums have positive lower density and the even targets
have bounded representation counts, each parity class has a positive lower
density of targets with four ordered representations within that class. -/
theorem lowerDensity_four_le_sumRep_parity_parts_pos (A : Set ℕ) {M : ℕ}
    (hodd : 0 < ((A + A) ∩ {s | Odd s}).lowerDensity)
    (hcap : ∀ s, Even s → sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Even a} s}.lowerDensity ∧
      0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Odd a} s}.lowerDensity := by
  let E := {a ∈ A | Even a}
  let O := {a ∈ A | Odd a}
  have hmix : 0 < (E + O).lowerDensity := (evenPart_add_oddPart A) ▸ hodd
  have hE : ∀ s, sumRep E s ≤ M :=
    sumRep_le_of_even_internal_sums (fun {_ _} ha hb => ha.add hb) hcap
  have hO : ∀ s, sumRep O s ≤ M :=
    sumRep_le_of_even_internal_sums (fun {_ _} ha hb => ha.add_odd hb) hcap
  exact ⟨lowerDensity_four_le_sumRep_pos_of_add E O hmix hE hO,
    lowerDensity_four_le_sumRep_pos_of_add O E (by rwa [add_comm]) hO hE⟩

/-- For a cofinite basis a cap on even targets suffices for the separate
positive lower densities of fourfold sums within its even and odd parts. -/
theorem lowerDensity_four_le_sumRep_parity_parts_pos_of_cofinite (A : Set ℕ) {M : ℕ}
    (hA : (A + A)ᶜ.Finite) (hcap : ∀ s, Even s → sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Even a} s}.lowerDensity ∧
      0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Odd a} s}.lowerDensity := by
  apply lowerDensity_four_le_sumRep_parity_parts_pos A _ hcap
  rw [← evenPart_add_oddPart, Set.lowerDensity,
    (hasDensity_evenPart_add_oddPart_of_cofinite A hA).liminf_eq]
  norm_num

end ErdosSwarm.Erdos28
