import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Lifting Sidon sets through `ZMod (L * q) → ZMod q` (Erdős Problem 530)

Lean versions of `experiments/erdos530/dense-structured/NOTES.md` §1:

* (a) choosing any representative of each point of a Sidon set `U ⊆ ZMod q` gives a Sidon set in
  `ZMod (L * q)` of the same size, which projects back onto `U`;
* (b) for `L = 2`, every Sidon set in `ZMod (2 * q)` meets each fibre of the reduction at most once.
-/

namespace ErdosSwarm.Erdos530

/-- The image of a Sidon set under a section of an additive homomorphism is Sidon. -/
theorem isSidon_image_of_section {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (π : G →+ H) (s : H → G) {U : Set H} (hs : ∀ u ∈ U, π (s u) = u) (hU : IsSidon U) :
    IsSidon (s '' U) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h
  have h' : a + b = c + d := by
    have := congrArg π h
    rwa [map_add, map_add, hs a ha, hs b hb, hs c hc, hs d hd] at this
  rcases hU a ha c hc b hb d hd h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Every Sidon set in `ZMod q` lifts to a Sidon set of the same size in `ZMod (L * q)`
projecting onto it. -/
theorem exists_sidon_lift {q : ℕ} [NeZero q] (L : ℕ) (U : Finset (ZMod q))
    (hU : IsSidon (U : Set (ZMod q))) :
    ∃ T : Finset (ZMod (L * q)), IsSidon (T : Set (ZMod (L * q))) ∧ T.card = U.card ∧
      T.image (ZMod.castHom (dvd_mul_left q L) (ZMod q)) = U := by
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  let s : ZMod q → ZMod (L * q) := fun u => (u.val : ZMod (L * q))
  have hs : ∀ u, π (s u) = u := fun u => by
    simp only [s, map_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective s := Function.LeftInverse.injective hs
  refine ⟨U.image s, ?_, Finset.card_image_of_injective _ hinj, ?_⟩
  · rw [Finset.coe_image]
    exact isSidon_image_of_section π.toAddMonoidHom s (fun u _ => hs u) hU
  · rw [Finset.image_image]
    have : (π ∘ s) = id := funext hs
    rw [this, Finset.image_id]

/-- For `L = 2`, a Sidon set in `ZMod (2 * q)` meets each fibre of the reduction mod `q`
at most once. -/
theorem isSidon_injOn_castHom_two {q : ℕ} {T : Set (ZMod (2 * q))} (hT : IsSidon T) :
    Set.InjOn (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) T := by
  intro x hx y hy hxy
  set π := ZMod.castHom (dvd_mul_left q 2) (ZMod q)
  -- Write `x - y` as the image of an integer `k`.
  set k : ℤ := ZMod.cast (x - y : ZMod (2 * q)) with hk
  have hz : ((k : ℤ) : ZMod (2 * q)) = x - y := ZMod.intCast_zmod_cast _
  have hπ : ((k : ℤ) : ZMod q) = 0 := by
    have : π ((k : ℤ) : ZMod (2 * q)) = 0 := by rw [hz, map_sub, hxy, sub_self]
    rwa [map_intCast] at this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hπ
  have h2 : ((2 * k : ℤ) : ZMod (2 * q)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact mul_dvd_mul_left 2 hπ
  have hsum : x + x = y + y := by
    have : (2 : ZMod (2 * q)) * (x - y) = 0 := by
      rw [← hz]; push_cast at h2; exact h2
    have : x + x - (y + y) = 0 := by rw [← this]; ring
    exact sub_eq_zero.mp this
  rcases hT x hx y hy x hx y hy hsum with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

end ErdosSwarm.Erdos530
