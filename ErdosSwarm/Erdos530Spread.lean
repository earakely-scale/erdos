import ErdosSwarm.Erdos530Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The spread bound for Sidon subsets of `ZMod (L * q)` (Erdős Problem 530)

Lean version of the first proposition of `experiments/erdos530/dense-structured/NOTES.md` §3.
Write `π : ZMod (L * q) → ZMod q` for reduction. If `ZMod q` has a Sidon set of size `b`, then
every `D ⊆ ZMod (L * q)` has a Sidon subset `T` with `|π(D)| * b ≤ q * |T|`.

* `isSidon_image_add_left`: a translate of a Sidon set is Sidon.
* `exists_card_mul_card_le_card_mul_card_filter_sub_mem`: averaging over translates. Since
  `∑ t, |A ∩ (t + B)| = |A| * |B|`, some translate `t + B` meets `A` in at least the average number
  of points.
* `exists_sidon_subset_of_quotient_sidon`: the proposition. Translate `U` until it meets `π(D)` in
  at least the average number of points, then lift each of those points to a member of `D`. The
  lifts form a Sidon set by `isSidon_image_of_section`.

The short-box bound in §2 of the same notes also uses translation and averaging.
Translation requires only a cancellative commutative monoid.
-/

namespace ErdosSwarm.Erdos530

open Finset

/-- A translate of a Sidon set is Sidon. -/
theorem isSidon_image_add_left {G : Type*} [AddCancelCommMonoid G] (t : G) {A : Set G}
    (hA : IsSidon A) : IsSidon ((fun x => t + x) '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h
  have h' : a + b = c + d := by
    have h2 : t + t + (a + b) = t + t + (c + d) := by
      rw [add_add_add_comm t t a b, add_add_add_comm t t c d]
      exact h
    exact add_left_cancel h2
  rcases hA a ha c hc b hb d hd h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Averaging over translates: for finite subsets `A`, `B` of a finite commutative group there is
a `t` such that `A ∩ (t + B)` has at least `|A| * |B| / |G|` elements. -/
theorem exists_card_mul_card_le_card_mul_card_filter_sub_mem {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (A B : Finset G) :
    ∃ t : G, A.card * B.card ≤ Fintype.card G * (A.filter fun a => a - t ∈ B).card := by
  -- For each `a`, the translates `t` with `a - t ∈ B` are in bijection with `B`.
  have hfib : ∀ a : G, ((univ : Finset G).filter fun t => a - t ∈ B).card = B.card := by
    intro a
    have himg : ((univ : Finset G).filter fun t => a - t ∈ B) = B.image fun b => a - b := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro ht
        exact ⟨a - t, ht, sub_sub_cancel a t⟩
      · rintro ⟨b, hb, rfl⟩
        rwa [sub_sub_cancel]
    rw [himg, card_image_of_injective _ sub_right_injective]
  -- Double counting the pairs `(t, a)` with `a ∈ A` and `a - t ∈ B`.
  have hsum : ∑ t : G, (A.filter fun a => a - t ∈ B).card = A.card * B.card := by
    calc
      ∑ t : G, (A.filter fun a => a - t ∈ B).card
          = ∑ t : G, ∑ a ∈ A, if a - t ∈ B then 1 else 0 := by
            simp only [card_filter]
      _ = ∑ a ∈ A, ∑ t : G, if a - t ∈ B then 1 else 0 := sum_comm
      _ = ∑ a ∈ A, B.card := by
            refine sum_congr rfl fun a _ => ?_
            rw [← card_filter, hfib a]
      _ = A.card * B.card := by rw [sum_const, smul_eq_mul]
  obtain ⟨t, -, ht⟩ := exists_max_image (univ : Finset G)
    (fun t => (A.filter fun a => a - t ∈ B).card) ⟨0, mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    A.card * B.card = ∑ t : G, (A.filter fun a => a - t ∈ B).card := hsum.symm
    _ ≤ ∑ _t : G, (A.filter fun a => a - t ∈ B).card := sum_le_sum fun x hx => ht x hx
    _ = Fintype.card G * (A.filter fun a => a - t ∈ B).card := by
          rw [sum_const, smul_eq_mul, card_univ]

/-- The spread bound: if `U ⊆ ZMod q` is Sidon, then every `D ⊆ ZMod (L * q)` contains a Sidon
set `T` with `|π(D)| * |U| ≤ q * |T|`, where `π` is reduction modulo `q`. -/
theorem exists_sidon_subset_of_quotient_sidon {q : ℕ} [NeZero q] (L : ℕ)
    (D : Finset (ZMod (L * q))) (U : Finset (ZMod q)) (hU : IsSidon (U : Set (ZMod q))) :
    ∃ T ⊆ D, IsSidon (T : Set (ZMod (L * q))) ∧
      (D.image (ZMod.castHom (dvd_mul_left q L) (ZMod q))).card * U.card ≤ q * T.card := by
  classical
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q) with hπ
  set R := D.image π with hR
  -- A translate `t + U` meeting `R` in at least the average number of points.
  obtain ⟨t, ht⟩ := exists_card_mul_card_le_card_mul_card_filter_sub_mem R U
  rw [ZMod.card] at ht
  set V := R.filter fun r => r - t ∈ U with hV
  have hVR : V ⊆ R := filter_subset _ _
  have hVsidon : IsSidon (V : Set (ZMod q)) := by
    refine Set.IsSidon.subset (isSidon_image_add_left t hU) ?_
    intro r hr
    have hr' : r - t ∈ U := (mem_filter.mp (mem_coe.mp hr)).2
    exact ⟨r - t, mem_coe.mpr hr', add_sub_cancel t r⟩
  -- Lift each point of `R` to a member of `D`.
  have hlift : ∀ r : ZMod q, ∃ d : ZMod (L * q), r ∈ R → d ∈ D ∧ π d = r := by
    intro r
    by_cases hr : r ∈ R
    · obtain ⟨d, hd, hdr⟩ := mem_image.mp hr
      exact ⟨d, fun _ => ⟨hd, hdr⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose s hs using hlift
  have hsV : ∀ r ∈ (V : Set (ZMod q)), π.toAddMonoidHom (s r) = r := fun r hr =>
    (hs r (hVR (mem_coe.mp hr))).2
  have hinj : Set.InjOn s (V : Set (ZMod q)) := by
    intro x hx y hy hxy
    rw [← hsV x hx, ← hsV y hy, hxy]
  refine ⟨V.image s, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hd
    exact (hs r (hVR hr)).1
  · rw [coe_image]
    exact isSidon_image_of_section π.toAddMonoidHom s hsV hVsidon
  · rw [card_image_of_injOn hinj]
    exact ht

end ErdosSwarm.Erdos530
