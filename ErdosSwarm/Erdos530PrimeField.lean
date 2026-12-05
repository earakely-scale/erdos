import ErdosSwarm.Erdos530Parabola
import ErdosSwarm.Erdos530Projection
import ErdosSwarm.Erdos530Spread
import Mathlib.Algebra.Field.ZMod

/-!
# The finite-field test for Erdős problem 530: inequality (8)

Lean version of inequality (8) of Theorem 4 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §4 (after Proposition 7.2 of the
October 2026 sidon-palomar report). Let `F` be a finite field with `2 ≠ 0` and `q = |F|` (in the
note, `F = ZMod p` for an odd prime `p`), and let `f` map a finite set `B` of an additive
commutative monoid into a finite-dimensional vector space `V` over `F`, taking equal pair sums in
`B` to equal pair sums. If `f` has at least `h` distinct values on `B`, then `B` has a Sidon
subset `S` with

  `|S| ≥ (h - (h choose 2) / q ^ 2) / q`.

* `exists_sidon_of_image_sidon`: a Sidon set inside the image of a sum-preserving map pulls
  back, one preimage per point, to a Sidon set of the same size.
* `exists_sidon_subset_of_plane_map`: a sum-preserving map `g` into the plane `F × F` gives a
  Sidon subset with `|g(B)| ≤ q * |S|`. The `q` vertical translates of the parabola partition
  the plane, each is Sidon by `Erdos530Parabola.parabola_isSidon`, and one of them contains at
  least the average number of points of `g(B)`.
* `exists_sidon_subset_of_modular_classes`: inequality (8), cleared of divisions, as
  `q ^ 2 * h ≤ q ^ 3 * |S| + h choose 2`. The linear map to the plane applied to `h`
  representatives is `Erdos530Projection.exists_plane_projection`.
* `exists_sidon_subset_of_modular_classes_zmod` and
  `exists_sidon_subset_real_of_modular_classes`: the case `F = ZMod p`, `p` an odd prime, with
  `p` in place of `|F|`, and its real form as written in (8).

## What is and is not Lean-checked

Lean-checked: the finite inequality (8) for a given map into an `F`-vector space that preserves
equal pair sums. Not Lean-checked: that the note's symbol map into `V_p(B)` is such a map with
`d_p(B)` distinct values (this file takes `V` and `f` as given and does not construct them); the
asymptotic consequences stated after (8), namely the threshold `ρ > 1/2` at `p ~ √(3N/4)` and
the gain `c₀(ε - 2ε²)`; and the remaining implication of the open task on the middle-energy
lower bound, which is open. Nothing here is the Formal Conjectures statement of problem 530.
-/

namespace ErdosSwarm.Erdos530PrimeField

open Finset
open scoped BigOperators

/-- A Sidon set inside the image of a map that preserves equal pair sums on `B` pulls back to a
Sidon subset of `B` of the same size: choose one preimage for each of its points. -/
theorem exists_sidon_of_image_sidon {α G : Type*} [AddCommMonoid α] [AddCommMonoid G]
    [DecidableEq G] (B : Finset α) (g : α → G)
    (hg : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → g a + g b = g c + g d)
    (T : Finset G) (hT : T ⊆ B.image g) (hS : IsSidon (T : Set G)) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ S.card = T.card := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨a0, -⟩
  · have hTe : T = ∅ := by simpa using hT
    refine ⟨∅, subset_rfl, ?_, by simp [hTe]⟩
    intro a ha
    simp at ha
  have : Nonempty α := ⟨a0⟩
  have hex : ∀ y ∈ B.image g, ∃ a, a ∈ B ∧ g a = y := fun y hy => by simpa using hy
  choose! s hsB hsg using hex
  have hinj : Set.InjOn s T := by
    intro y hy z hz hyz
    have := congrArg g hyz
    rwa [hsg y (hT hy), hsg z (hT hz)] at this
  refine ⟨T.image s, ?_, ?_, card_image_of_injOn hinj⟩
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact hsB y (hT hy)
  · intro a ha c hc b hb d hd h
    rw [mem_coe, mem_image] at ha hb hc hd
    obtain ⟨y1, h1, rfl⟩ := ha
    obtain ⟨y3, h3, rfl⟩ := hc
    obtain ⟨y2, h2, rfl⟩ := hb
    obtain ⟨y4, h4, rfl⟩ := hd
    have h' := hg _ (hsB _ (hT h1)) _ (hsB _ (hT h2)) _ (hsB _ (hT h3)) _ (hsB _ (hT h4)) h
    rw [hsg _ (hT h1), hsg _ (hT h2), hsg _ (hT h3), hsg _ (hT h4)] at h'
    rcases hS y1 h1 y3 h3 y2 h2 y4 h4 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- A map into the plane over a finite field `F` with `2 ≠ 0` that preserves equal pair sums on
`B` gives a Sidon subset of `B` of size at least `|g(B)| / |F|`: the `|F|` vertical translates of
the parabola partition the plane, so some translate of the parabola contains at least that many
points of `g(B)`. -/
theorem exists_sidon_subset_of_plane_map {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α : Type*} [AddCommMonoid α] (B : Finset α) (g : α → F × F)
    (hg : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → g a + g b = g c + g d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ (B.image g).card ≤ Fintype.card F * S.card := by
  classical
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  let P : Finset (F × F) := univ.image fun r : F => (r, r ^ 2)
  have hPcard : P.card = Fintype.card F := by
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ]
  obtain ⟨t, ht⟩ :=
    Erdos530.exists_card_mul_card_le_card_mul_card_filter_sub_mem (B.image g) P
  have hTsidon :
      IsSidon (((B.image g).filter fun a => a - t ∈ P : Finset (F × F)) : Set (F × F)) := by
    have hpar := Erdos530Parabola.parabola_isSidon (F := F) h2
    have hm : ∀ y ∈ (((B.image g).filter fun a => a - t ∈ P : Finset (F × F)) : Set (F × F)),
        y - t ∈ Set.range fun r : F => (r, r ^ 2) := by
      intro y hy
      rw [mem_coe, mem_filter] at hy
      obtain ⟨r, -, hr⟩ := mem_image.mp hy.2
      exact ⟨r, hr⟩
    intro a ha c hc b hb d hd h
    have h' : (a - t) + (b - t) = (c - t) + (d - t) := by
      rw [sub_add_sub_comm, sub_add_sub_comm, h]
    rcases hpar _ (hm a ha) _ (hm c hc) _ (hm b hb) _ (hm d hd) h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨sub_left_inj.mp e1, sub_left_inj.mp e2⟩
    · exact Or.inr ⟨sub_left_inj.mp e1, sub_left_inj.mp e2⟩
  obtain ⟨S, hSB, hS, hcard⟩ :=
    exists_sidon_of_image_sidon B g hg _ (filter_subset _ _) hTsidon
  refine ⟨S, hSB, hS, ?_⟩
  rw [hPcard, Fintype.card_prod, ← hcard] at ht
  exact Nat.le_of_mul_le_mul_left (by linarith) hq0

/-- **Inequality (8) of Theorem 4.** Let `F` be a finite field with `2 ≠ 0`, `q = |F|`, and `f`
a map from `B` into a finite-dimensional `F`-vector space that preserves equal pair sums in `B`.
If `f` takes at least `h` distinct values on `B`, then `B` has a Sidon subset `S` with
`q ^ 2 * h ≤ q ^ 3 * |S| + h choose 2`, that is `|S| ≥ (h - (h choose 2) / q ^ 2) / q`.

The space `V` and the map `f` are hypotheses: that the note's symbol map into `V_p(B)` is such a
map with `d_p(B)` distinct values is not Lean-checked, and neither are the asymptotic
consequences of (8). -/
theorem exists_sidon_subset_of_modular_classes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α V : Type*} [AddCommMonoid α] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq V] (B : Finset α) (f : α → V)
    (hf : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → f a + f b = f c + f d)
    (h : ℕ) (hh : h ≤ (B.image f).card) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      (Fintype.card F) ^ 2 * h ≤ (Fintype.card F) ^ 3 * S.card + h.choose 2 := by
  classical
  -- `h` representatives with distinct values
  obtain ⟨H, hHsub, hHcard⟩ := exists_subset_card_eq hh
  obtain ⟨R, hRB, hRinj, hRimg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) (B : Set α) H (by
      intro u hu
      have := hHsub hu
      rw [mem_image] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, ha, rfl⟩)
  obtain ⟨L, hL⟩ := Erdos530Projection.exists_plane_projection (F := F) H
  have hgL : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
      a + b = c + d → L (f a) + L (f b) = L (f c) + L (f d) := by
    intro a ha b hb c hc d hd habcd
    rw [← map_add, ← map_add, hf a (hRB ha) b (hRB hb) c (hRB hc) d (hRB hd) habcd]
  obtain ⟨S, hSR, hS, hScard⟩ := exists_sidon_subset_of_plane_map h2 R (fun a => L (f a)) hgL
  refine ⟨S, fun a ha => hRB (hSR ha), hS, ?_⟩
  have himg : R.image (fun a => L (f a)) = H.image L := by
    rw [← hRimg, image_image]
    rfl
  rw [himg] at hScard
  rw [hHcard] at hL
  have h1 : (Fintype.card F) ^ 2 * (H.image L).card ≤
      (Fintype.card F) ^ 2 * (Fintype.card F * S.card) := Nat.mul_le_mul_left _ hScard
  have h4 : (Fintype.card F) ^ 2 * (Fintype.card F * S.card) =
      (Fintype.card F) ^ 3 * S.card := by ring
  omega

/-- In `ZMod p` with `p` a prime other than `2`, `2 ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

/-- The parabola-translate extraction for `F = ZMod p`, `p` an odd prime: a map into
`ZMod p × ZMod p` preserving equal pair sums on `B` gives a Sidon `S ⊆ B` with
`|g(B)| ≤ p * |S|`. -/
theorem exists_sidon_subset_of_plane_map_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : Type*} [AddCommMonoid α] (B : Finset α) (g : α → ZMod p × ZMod p)
    (hg : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → g a + g b = g c + g d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ (B.image g).card ≤ p * S.card := by
  have h := exists_sidon_subset_of_plane_map (two_ne_zero_zmod hp) B g hg
  rwa [ZMod.card] at h

/-- Inequality (8) of Theorem 4 for `F = ZMod p`, `p` an odd prime, cleared of divisions:
`p ^ 2 * h ≤ p ^ 3 * |S| + h choose 2`. As in `exists_sidon_subset_of_modular_classes`, the
space `V` and the sum-preserving map `f` are hypotheses. -/
theorem exists_sidon_subset_of_modular_classes_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α V : Type*} [AddCommMonoid α] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] [DecidableEq V] (B : Finset α) (f : α → V)
    (hf : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → f a + f b = f c + f d)
    (h : ℕ) (hh : h ≤ (B.image f).card) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧ p ^ 2 * h ≤ p ^ 3 * S.card + h.choose 2 := by
  have h' := exists_sidon_subset_of_modular_classes (two_ne_zero_zmod hp) B f hf h hh
  rwa [ZMod.card] at h'

/-- Inequality (8) of Theorem 4 for a finite real set and an odd prime `p`, in the note's form
`s(A) ≥ (h - (h choose 2) / p ^ 2) / p`. As in `exists_sidon_subset_of_modular_classes`, the
space `V` and the sum-preserving map `f` are hypotheses. -/
theorem exists_sidon_subset_real_of_modular_classes {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [DecidableEq V] (B : Finset ℝ) (f : ℝ → V)
    (hf : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → f a + f b = f c + f d)
    (h : ℕ) (hh : h ≤ (B.image f).card) :
    ∃ S ⊆ B, IsSidon (S : Set ℝ) ∧
      ((h : ℝ) - (h.choose 2 : ℝ) / (p : ℝ) ^ 2) / p ≤ S.card := by
  obtain ⟨S, hSB, hS, hcard⟩ := exists_sidon_subset_of_modular_classes_zmod hp B f hf h hh
  refine ⟨S, hSB, hS, ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ((p : ℝ) ^ 2 * h) ≤ (p : ℝ) ^ 3 * S.card + h.choose 2 := by exact_mod_cast hcard
  rw [div_le_iff₀ hp0, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [hc]

end ErdosSwarm.Erdos530PrimeField
