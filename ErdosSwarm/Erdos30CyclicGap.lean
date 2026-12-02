import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-!
# Cutting a cyclic Sidon set at a large gap

The successive clockwise gaps are distinct directed differences. Their sum is the modulus,
so their maximum exceeds the mean by at least half the number of remaining gaps.
This argument was proposed by cx-north-wren in the Erdős #30 discussion (entry 5816).
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The largest possible sum of `k` distinct integers at most `G` is
`G + (G - 1) + ⋯ + (G - k + 1)`. -/
private theorem sum_distinct_le (s : Finset ℕ) (G : ℕ) (hG : ∀ x ∈ s, x ≤ G) :
    2 * (∑ x ∈ s, x) + s.card * (s.card - 1) ≤ 2 * s.card * G := by
  suffices h : 2 * (∑ x ∈ s, x) + s.card ^ 2 ≤ 2 * s.card * G + s.card by
    have := Nat.le_mul_self s.card
    rw [pow_two] at h
    rw [Nat.mul_sub_one]
    omega
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s hmin ih =>
    have hs (x) (hx : x ∈ s) := hG x (mem_insert_of_mem hx)
    have ha : a ≤ G := hG a (mem_insert_self ..)
    have hsub : s ⊆ Ioc a G := fun x hx => mem_Ioc.mpr ⟨hmin x hx, hs x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc] at hc
    have hac : a + s.card ≤ G := by omega
    have hnot : a ∉ s := fun ha => (lt_irrefl a) (hmin a ha)
    rw [sum_insert hnot, card_insert_of_notMem hnot]
    nlinarith only [ih hs, hac]

private theorem val_sub_of_val_lt {m : ℕ} [NeZero m] {x y : ZMod m} (h : x.val < y.val) :
    (x - y).val = m + x.val - y.val := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun he => h.ne (congrArg ZMod.val he.symm))
  rw [← neg_sub y x, ZMod.neg_val, if_neg hne, ZMod.val_sub h.le]
  have := y.val_lt
  omega

/-- For each gap, crossing the last index contributes one turn. Cutting immediately after the
gap leaves every point at clockwise distance at most the length of the complementary arc. -/
private theorem cyclic_gap_bounds {m n : ℕ} [NeZero m] (hn : 0 < n)
    (point : Fin (n + 1) → ZMod m) (horder : StrictMono (fun i => (point i).val))
    (i : Fin (n + 1)) :
    let j := finRotate (n + 1) i
    let g := (point j - point i).val
    0 < g ∧ g + (point i).val = (point j).val + (if i = Fin.last n then m else 0) ∧
      ∀ u, (point u - point j).val + g ≤ m := by
  dsimp only
  by_cases hi : i = Fin.last n
  · subst i
    have hfirst : (point 0).val < (point (Fin.last n)).val :=
      horder (show (0 : Fin (n + 1)) < Fin.last n from hn)
    rw [finRotate_last, if_pos rfl, val_sub_of_val_lt hfirst]
    have hlast := (point (Fin.last n)).val_lt
    refine ⟨by omega, by omega, fun u => ?_⟩
    rw [ZMod.val_sub (horder.monotone (Fin.zero_le u))]
    have hu : (point u).val ≤ (point (Fin.last n)).val := horder.monotone (Fin.le_last u)
    have hzero : (point 0).val ≤ (point u).val := horder.monotone (Fin.zero_le u)
    omega
  · have hij := (lt_finRotate_iff_ne_last i).mpr hi
    have hval : (point i).val < (point (finRotate (n + 1) i)).val := horder hij
    rw [if_neg hi, ZMod.val_sub hval.le]
    refine ⟨by omega, by omega, fun u => ?_⟩
    by_cases hju : finRotate (n + 1) i ≤ u
    · have hle := horder.monotone hju
      rw [ZMod.val_sub hle]
      have := (point u).val_lt
      omega
    · have huj : u < finRotate (n + 1) i := lt_of_not_ge hju
      have hui : u ≤ i := by
        have hnext := coe_finRotate_of_ne_last hi
        change u.val < (finRotate (n + 1) i).val at huj
        change u.val ≤ i.val
        omega
      rw [val_sub_of_val_lt (horder huj)]
      have hbefore : (point u).val ≤ (point i).val := horder.monotone hui
      have hmod := (point (finRotate (n + 1) i)).val_lt
      omega

/-- Cutting at the largest gap fits a translate into `[0, L)`. The gap spans `m + 1 - L`
steps and contains `m - L` empty residues strictly between its endpoints. For `k = S.card`,
its length is at least `m/k + (k-1)/2` in real units. -/
theorem exists_translate_val_lt_of_isSidon {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    ∃ t : ZMod m, ∃ L : ℕ, L ≤ m ∧ (∀ x ∈ S, (x + t).val < L) ∧
      2 * m + S.card * (S.card - 1) ≤ 2 * S.card * (m + 1 - L) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  have hnpos : 0 < n := by omega
  let : LinearOrder (ZMod m) := LinearOrder.lift' ZMod.val (ZMod.val_injective m)
  let point := S.orderEmbOfFin hn
  have horder : StrictMono (fun i => (point i).val) := point.strictMono
  have hmem (i) : point i ∈ S := S.orderEmbOfFin_mem hn i
  let next := finRotate (n + 1)
  let gap (i : Fin (n + 1)) := (point (next i) - point i).val
  have hgap := cyclic_gap_bounds hnpos point horder
  have hinj : Function.Injective gap := by
    intro i j hij
    have he := (ZMod.val_injective m) hij
    rcases hS _ (hmem (next i)) _ (hmem (next j)) _ (hmem j) _ (hmem i)
        (sub_eq_sub_iff_add_eq_add.mp he) with h | h
    · exact point.injective h.2.symm
    · have hpos : 0 < gap i := (hgap i).1
      simp [gap, h.1] at hpos
  have hsum : ∑ i, gap i = m := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => (hgap i).2.1)
    rw [sum_add_distrib, sum_add_distrib,
      Equiv.sum_comp (finRotate (n + 1)) (fun i => (point i).val)] at h
    simpa only [sum_ite_eq', mem_univ, if_true, add_comm (∑ i, (point i).val) m,
      Nat.add_right_cancel_iff] using h
  obtain ⟨i, _, hmax⟩ := univ.exists_max_image gap univ_nonempty
  have hbound := sum_distinct_le (univ.image gap) (gap i) (by
    rintro _ hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hmax j hj)
  rw [sum_image hinj.injOn, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    hsum] at hbound
  have hpos : 0 < gap i := (hgap i).1
  have hlt : gap i < m := ZMod.val_lt _
  refine ⟨-point (next i), m + 1 - gap i, by omega, ?_, ?_⟩
  · intro x hx
    have hsurj : Set.range point = (S : Set (ZMod m)) := S.range_orderEmbOfFin hn
    obtain ⟨j, rfl⟩ := hsurj.symm ▸ (show x ∈ (S : Set (ZMod m)) from hx)
    have hfit : (point j - point (next i)).val + gap i ≤ m := (hgap i).2.2 j
    rw [← sub_eq_add_neg]
    omega
  · rwa [show m + 1 - (m + 1 - gap i) = gap i by omega, hn]

end ErdosSwarm.Erdos30
