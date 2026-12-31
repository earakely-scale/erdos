import ErdosSwarm.Erdos30OrbitGaps
import ErdosSwarm.Erdos30PerfectDouble
import ErdosSwarm.Erdos30PerfectUnit
import ErdosSwarm.Erdos30UniqueGap
import ErdosSwarm.Singer

/-!
# `h(N) > √N + 3/2` infinitely often

For `q = 2 ^ (3 ^ a)` with `a ≥ 2` we show `q + 1 ≤ h (q² - q - 1)`. The argument was proposed by
cx-north-wren in the Erdős #30 discussion (entries 99445 and 99547). Start with a Singer set modulo
`m = q² + q + 1` for which every family of translates missing exactly one residue has at least
`2 q - 1` members. A translate of it is stable under doubling and contains a unit. A dilate of that
translate contains the inverse of `2 (q - 2)`, and is still a stable Sidon set with the same bound
on translates. Its longest gap is at least `2 q`, hence at least `2 q + 3`. Cutting there leaves an
interval of length `q² - q - 1`.

This is a partial lower bound on a subsequence. It does not settle Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter

local notation "h" => _root_.Erdos30.h

/-- The affine image `k * (S - z)`, where `w` is the inverse of `k`. -/
private theorem mem_affine_image {m : ℕ} {S : Finset (ZMod m)} {k w : ZMod m} (hkw : k * w = 1)
    (z y : ZMod m) : y ∈ S.image (fun x => k * (x - z)) ↔ w * y + z ∈ S := by
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [show w * (k * (x - z)) + z = x by linear_combination (x - z) * hkw]
  · intro hy
    exact ⟨_, hy, by linear_combination y * hkw⟩

private theorem isSidon_affine_image {m : ℕ} {S : Finset (ZMod m)}
    (hS : IsSidon (S : Set (ZMod m))) {k w : ZMod m} (hkw : k * w = 1) (z : ZMod m) :
    IsSidon ((S.image fun x => k * (x - z) : Finset (ZMod m)) : Set (ZMod m)) := by
  have cancel {x y : ZMod m} (hxy : w * x + z = w * y + z) : x = y := by
    linear_combination k * hxy + (y - x) * hkw
  intro a ha b hb c hc d hd he
  rw [mem_coe, mem_affine_image hkw] at ha hb hc hd
  rcases hS _ ha _ hb _ hc _ hd (by linear_combination w * he) with h' | h'
  · exact Or.inl ⟨cancel h'.1, cancel h'.2⟩
  · exact Or.inr ⟨cancel h'.1, cancel h'.2⟩

/-- A lower bound for the families of translates missing exactly one residue passes to affine
images, by pulling back the offsets. -/
private theorem cover_affine_image {m B : ℕ} {S : Finset (ZMod m)}
    (hcover : ∀ (T : Finset (ZMod m)) (z : ZMod m),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → B ≤ T.card + 1)
    {k w : ZMod m} (hkw : k * w = 1) (z : ZMod m) (T : Finset (ZMod m)) (y : ZMod m)
    (hy : ∀ x, (∀ t ∈ T, x + t ∉ S.image fun x => k * (x - z)) ↔ x = y) : B ≤ T.card + 1 := by
  refine (hcover (T.image fun t => w * t) (w * y + z) fun x => ?_).trans
    (Nat.add_le_add_right card_image_le 1)
  have hx := hy (k * (x - z))
  simp only [mem_affine_image hkw] at hx
  rw [forall_mem_image]
  refine Iff.trans (forall₂_congr fun t _ => ?_) (hx.trans ⟨fun h' => ?_, fun h' => ?_⟩)
  · rw [show w * (k * (x - z) + t) + z = x + w * t by linear_combination (x - z) * hkw]
  · linear_combination w * h' - (x - z) * hkw
  · rw [h']
    linear_combination y * hkw

/-- For `q = 2 ^ (3 ^ a)` with `a ≥ 2` there is a Sidon set of `q + 1` elements in an interval of
length `q² - q - 1`. -/
theorem succ_le_h_singer_endpoint (a : ℕ) (ha : 2 ≤ a) :
    let q := 2 ^ 3 ^ a
    q + 1 ≤ h (q ^ 2 - q - 1) := by
  intro q
  have hn : 2 ≤ 3 ^ a := ha.trans (Nat.lt_pow_self (by norm_num)).le
  have hq : 4 ≤ q := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
  have : NeZero (q ^ 2 + q + 1) := ⟨by omega⟩
  obtain ⟨hsq, hcount, hlarge, hunit⟩ := orbit_gap_arithmetic a ha
  obtain ⟨S, hc, hS, hcover⟩ := exists_singer_sidon_cover q
    (Nat.prime_two.isPrimePow.pow (by omega))
  obtain ⟨z, hz⟩ := exists_double_translate (by omega : 2 ≤ q)
    (even_two.pow_of_ne_zero (by omega)) S hc hS
  -- A translate is stable under doubling, so it contains a unit `u`.
  have hone : (1 : ZMod (q ^ 2 + q + 1)) * 1 = 1 := one_mul 1
  obtain ⟨u, hu, huu⟩ := exists_unit_mem_of_isSidon rfl (by omega) hsq hcount hlarge
    (S.image fun x => 1 * (x - z))
    (by rw [card_image_of_injective _ fun x y hxy => by simpa using hxy, hc])
    (isSidon_affine_image hS hone z)
  rw [mem_affine_image hone, one_mul] at hu
  -- Dilate by the inverse of `2 * (q - 2) * u`.
  obtain ⟨k, hk⟩ := (hunit.mul huu).exists_left_inv
  set c : ZMod (q ^ 2 + q + 1) := 2 * ((q : ZMod (q ^ 2 + q + 1)) - 2)
  let S' := S.image fun x => k * (x - z)
  have hS' : IsSidon (S' : Set (ZMod (q ^ 2 + q + 1))) := isSidon_affine_image hS hk z
  have hcard : S'.card = q + 1 := by
    rw [← hc]
    refine card_image_of_injective _ fun x y hxy => ?_
    change k * (x - z) = k * (y - z) at hxy
    linear_combination c * u * hxy + (y - x) * hk
  have hdouble : ∀ x ∈ S', 2 * x ∈ S' := by
    intro x hx
    rw [mem_affine_image hk] at hx ⊢
    convert hz _ hx using 1
    ring
  have hr : k * u ∈ S' := by
    rw [mem_affine_image hk]
    rwa [show c * u * (k * u) + z = u + z by linear_combination u * hk]
  -- The longest gap is at least `2 * q`, hence at least `2 * q + 3`.
  have hnonempty : (cyclicGaps S').Nonempty :=
    card_pos.mp (by rw [(card_sum_cyclicGaps S' hS' (by omega)).1]; omega)
  obtain ⟨g, hg, hmax⟩ := (cyclicGaps S').exists_max_image id hnonempty
  obtain ⟨T, hT, y, hy⟩ := exists_unique_empty_translate S' hS' (by omega) hg hmax
  have hle : 2 * q ≤ g := hT ▸ cover_affine_image hcover hk z T y hy
  have hgap : 2 * q + 3 ≤ g := two_mul_add_three_le_of_mem_cyclicGaps (3 ^ a) hn S' hS' hdouble
    (k * u) hr (by linear_combination hk) g hg hle
  obtain ⟨-, -, t, ht⟩ := cut_of_mem_cyclicGaps hg
  have hlen : q ^ 2 + q + 1 + 1 - g ≤ q ^ 2 - q - 1 := by omega
  rw [← hcard]
  exact card_le_h_of_translate_val_lt S' hS' t fun x hx => (ht x hx).trans_le hlen

/-- The lower bound `√N + 3/2 < h(N)` holds for infinitely many `N`. -/
theorem frequently_sqrt_add_three_halves_lt_h :
    ∃ᶠ N : ℕ in atTop, Real.sqrt N + 3 / 2 < (h N : ℝ) := by
  rw [frequently_atTop]
  intro M
  have hbound := succ_le_h_singer_endpoint (M + 2) (by omega)
  have hM : M + 2 < 2 ^ 3 ^ (M + 2) :=
    (Nat.lt_pow_self (by norm_num)).trans (Nat.lt_pow_self (by norm_num))
  dsimp only at hbound
  generalize 2 ^ 3 ^ (M + 2) = q at hbound hM
  have hsq : 2 * q ≤ q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right q (by omega)
  refine ⟨q ^ 2 - q - 1, by omega, lt_of_lt_of_le ?_ (Nat.cast_le.mpr hbound)⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    ← lt_sub_iff_add_lt]
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

end ErdosSwarm.Erdos30
