import ErdosSwarm.Erdos530BoxModel
import ErdosSwarm.Erdos530Scaffolding
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# The base-16 digit restriction in Erdős problem 530

Encode vectors of digits from 0 to 7 in base 16. Equal sums of two encoded points give
equal sums of their digit vectors, because the largest sum of two digits is 14. The
coordinate labels modulo any prime greater than 7 therefore distinguish every point of
every subset of the box in the modular relation space. This is the digit-box case of
the box-model corollary following Proposition 7.2 of the October 2026 sidon-palomar report.

The example in §6 of `experiments/erdos530/lower-middle-energy/NOTES.md` takes a most
frequent level of the squared norm. Mathlib's Behrend sphere gives its size bound and
the absence of nonconstant three-term arithmetic progressions. Adjoining both progressions
at scale `4 ^ r` gives exactly `p` classes when the initial interval covers all residues.
-/

namespace ErdosSwarm.Erdos530DigitLevel

open Finset Erdos530SymbolSpace

/-- The integers with at most `r` base-16 digits, each between 0 and 7. -/
def digitBox (r : ℕ) : Finset ℕ :=
  (Behrend.box r 8).image (Behrend.map 16)

/-- The points of the digit box whose squared digits sum to `t`. -/
def digitLevel (r t : ℕ) : Finset ℕ :=
  (Behrend.sphere r 8 t).image (Behrend.map 16)

theorem digitLevel_subset_box (r t : ℕ) : digitLevel r t ⊆ digitBox r :=
  image_subset_image Behrend.sphere_subset_box

private theorem encode_injOn_box (r : ℕ) :
    Set.InjOn (Behrend.map 16) (Behrend.box r 8 : Set (Fin r → ℕ)) := by
  apply Behrend.map_injOn.mono
  intro x hx i
  exact (Behrend.mem_box.mp hx i).trans (by decide : 8 < 16)

theorem card_digitBox (r : ℕ) : (digitBox r).card = 8 ^ r := by
  rw [digitBox, card_image_of_injOn (encode_injOn_box r), Behrend.card_box]

theorem card_digitLevel (r t : ℕ) : (digitLevel r t).card = (Behrend.sphere r 8 t).card := by
  rw [digitLevel, card_image_of_injOn ((encode_injOn_box r).mono Behrend.sphere_subset_box)]

theorem card_digitLevel_le (r t : ℕ) : (digitLevel r t).card ≤ 8 ^ r :=
  (card_le_card (digitLevel_subset_box r t)).trans_eq (card_digitBox r)

private theorem encode_lt_pow {r : ℕ} {x : Fin r → ℕ} (hx : ∀ i, x i < 16) :
    Behrend.map 16 x < 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Behrend.map_succ', pow_succ]
    have htail := ih (x := x ∘ Fin.succ) (fun i => hx i.succ)
    have hhead := hx 0
    omega

theorem lt_pow_of_mem_digitBox {r n : ℕ} (hn : n ∈ digitBox r) : n < 16 ^ r := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
  exact encode_lt_pow fun i => (Behrend.mem_box.mp hx i).trans (by decide)

/-- Base-16 encoding reflects pair-sum equalities throughout the digit box. -/
theorem digit_sums_eq {r : ℕ} {a b c d : Fin r → ℕ}
    (ha : a ∈ Behrend.box r 8) (hb : b ∈ Behrend.box r 8)
    (hc : c ∈ Behrend.box r 8) (hd : d ∈ Behrend.box r 8)
    (h : Behrend.map 16 a + Behrend.map 16 b = Behrend.map 16 c + Behrend.map 16 d) :
    a + b = c + d := by
  have hlt {x y : Fin r → ℕ} (hx : x ∈ Behrend.box r 8) (hy : y ∈ Behrend.box r 8) :
      ∀ i, (x + y) i < 16 := by
    intro i
    exact Nat.add_lt_add (Behrend.mem_box.mp hx i) (Behrend.mem_box.mp hy i)
  exact Behrend.map_injOn (hlt ha hb) (hlt hc hd) (by simpa only [map_add] using h)

/-- The base-16 representatives of a restriction give an injective, sum-preserving
integer digit map. Choosing the representatives on a sphere also keeps their squared norm. -/
theorem digit_model_of_encoding {r : ℕ} {S : Finset ℕ} (digits : S → Fin r → ℕ)
    (hbox : ∀ a, digits a ∈ Behrend.box r 8) (hencode : ∀ a, Behrend.map 16 (digits a) = a.val) :
    Function.Injective (fun a i => (digits a i : ℤ)) ∧
      (∀ a i, 0 ≤ (digits a i : ℤ) ∧ (digits a i : ℤ) ≤ 7) ∧
      PreservesSums S (fun a i => (digits a i : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    rw [← hencode a, ← hencode b]
    apply congrArg (Behrend.map 16)
    funext i
    exact Nat.cast_injective (R := ℤ) (congrFun hab i)
  · intro a i
    have := Behrend.mem_box.mp (hbox a) i
    omega
  · intro a b c d h
    have hs := digit_sums_eq (hbox a) (hbox b) (hbox c) (hbox d) (by simpa only [hencode] using h)
    funext i
    simpa only [Pi.add_apply, Nat.cast_add] using congrArg (Nat.cast (R := ℤ)) (congrFun hs i)

/-- Reducing each digit modulo `p` gives injective sum-preserving labels on any restriction. -/
theorem classCount_of_subset_digitBox {r p : ℕ} [Fact p.Prime] (hp : 7 < p)
    {S : Finset ℕ} (hS : S ⊆ digitBox r) : classCount (ZMod p) S = S.card := by
  classical
  have repr (a : S) : ∃ x ∈ Behrend.box r 8, Behrend.map 16 x = a.val :=
    mem_image.mp (hS a.property)
  choose digits hbox hencode using repr
  obtain ⟨hinj, hdigit, hsums⟩ := digit_model_of_encoding digits hbox hencode
  apply classCount_eq_card_of_int_box S _ hsums hinj
  intro a b i
  rw [abs_lt]
  have ha := hdigit a i
  have hb := hdigit b i
  omega

theorem classCount_digitLevel (r t p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    classCount (ZMod p) (digitLevel r t) = (digitLevel r t).card :=
  classCount_of_subset_digitBox hp (digitLevel_subset_box r t)

theorem threeAPFree_digitLevel (r t : ℕ) : ThreeAPFree (digitLevel r t : Set ℕ) := by
  intro a ha b hb c hc habc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  have he := digit_sums_eq (Behrend.sphere_subset_box hx) (Behrend.sphere_subset_box hz)
    (Behrend.sphere_subset_box hy) (Behrend.sphere_subset_box hy) habc
  exact congrArg (Behrend.map 16) (Behrend.threeAPFree_sphere hx hy hz he)

private theorem index_le_of_mem_digitLevel {r t n : ℕ} (hn : n ∈ digitLevel r t) : t ≤ 49 * r := by
  obtain ⟨x, hx, _⟩ := mem_image.mp hn
  have hsq : ∑ i, x i ^ 2 = t := (mem_filter.mp hx).2
  simpa only [← hsq, show (8 - 1) ^ 2 = 49 by decide, Nat.mul_comm r 49] using
    Behrend.sum_sq_le_of_mem_box (Behrend.sphere_subset_box hx)

/-- A largest squared-norm level contains at least an average share of the digit box.
The inequality is stated with integer multiplication to retain the full real-valued bound. -/
theorem exists_max_digitLevel (r : ℕ) :
    ∃ t ≤ 49 * r, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) ∧
      8 ^ r ≤ (49 * r + 1) * (digitLevel r t).card := by
  obtain ⟨t, ht, hmax⟩ := exists_max_image (range (49 * r + 1))
    (fun s => (digitLevel r s).card) nonempty_range_add_one
  have hmax_all (s : ℕ) : (digitLevel r s).card ≤ (digitLevel r t).card := by
    by_cases hs : s ∈ range (49 * r + 1)
    · exact hmax s hs
    · have he : digitLevel r s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hn =>
        hs (mem_range.mpr (Nat.lt_succ_of_le (index_le_of_mem_digitLevel hn)))
      simp [he]
  refine ⟨t, Nat.le_of_lt_succ (mem_range.mp ht), hmax_all, ?_⟩
  obtain ⟨s, _, hmean⟩ := Behrend.exists_large_sphere_aux r 8
  rw [← card_digitLevel] at hmean
  have hb : (8 : ℝ) ^ r ≤ (digitLevel r s).card * (r * 49 + 1 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mp
    norm_num at hmean ⊢
    exact hmean
  have hnat : 8 ^ r ≤ (digitLevel r s).card * (r * 49 + 1) := by exact_mod_cast hb
  rw [Nat.mul_comm r 49, Nat.mul_comm] at hnat
  exact hnat.trans (Nat.mul_le_mul_left _ (hmax_all s))

/-- Adjoin the interval `[0,H]` and its multiples by `H = 4^r` to the digit level. -/
def augmentedDigitLevel (r t : ℕ) : Finset ℕ :=
  let H := 4 ^ r
  digitLevel r t ∪ range (H + 1) ∪ (range (H + 1)).image (H * ·)

/-- The two progressions force affine labels, and the initial interval supplies every residue. -/
theorem classCount_augmentedDigitLevel (r t p : ℕ) [Fact p.Prime] (hp : p ≤ 4 ^ r + 1) :
    classCount (ZMod p) (augmentedDigitLevel r t) = p := by
  let H : ℕ := 4 ^ r
  have hH : 1 ≤ H := by
    change 0 < 4 ^ r
    positivity
  have hsq : H ^ 2 = 16 ^ r := by
    change (4 ^ r) ^ 2 = 16 ^ r
    rw [← Nat.pow_mul, Nat.mul_comm r 2, Nat.pow_mul]
  have low (j : ℕ) (hj : j ≤ H) : j ∈ augmentedDigitLevel r t :=
    mem_union_left _ (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hj)))
  have mul (i : ℕ) (hi : i ≤ H) : H * i ∈ augmentedDigitLevel r t :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)))
  have bound (n : ℕ) (hn : n ∈ augmentedDigitLevel r t) : n ≤ H ^ 2 := by
    rcases mem_union.mp hn with h | h
    · rcases mem_union.mp h with h | h
      · exact (lt_pow_of_mem_digitBox (digitLevel_subset_box r t h)).le.trans_eq hsq.symm
      · apply (Nat.le_of_lt_succ (mem_range.mp h)).trans
        simpa [sq] using Nat.mul_le_mul_left H hH
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      rw [sq]
      exact Nat.mul_le_mul_left H (Nat.le_of_lt_succ (mem_range.mp hi))
  have residues : (augmentedDigitLevel r t).image (Nat.cast : ℕ → ZMod p) = univ :=
    eq_univ_of_forall fun z => mem_image.mpr ⟨z.val, low _ (Nat.le_of_lt_succ (z.val_lt.trans_le hp)),
      ZMod.natCast_zmod_val z⟩
  rw [classCount_scaffolding hH low mul bound p, residues, card_univ, ZMod.card]

section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : digitLevel 2 25 = {5, 52, 67, 80} ∧ classCount (ZMod 11) (digitLevel 2 25) = 4 := by
  refine ⟨by decide, ?_⟩
  rw [classCount_digitLevel 2 25 11 (by decide)]
  decide

/-- The level of squared norm 41 has 15 classes modulo 11. Adjoining both progressions
with step parameter 64 reduces its class count to 11. -/
theorem classCounts_digitLevel_three :
    classCount (ZMod 11) (digitLevel 3 41) = 15 ∧
    classCount (ZMod 11) (augmentedDigitLevel 3 41) = 11 := by
  refine ⟨?_, classCount_augmentedDigitLevel 3 41 11 (by decide)⟩
  rw [classCount_digitLevel 3 41 11 (by decide)]
  decide

end

end ErdosSwarm.Erdos530DigitLevel
