import ErdosSwarm.Erdos530DigitLevel
import ErdosSwarm.Erdos530KernelDifferences
import ErdosSwarm.Erdos530ParabolaConcentration

/-!
# The largest Sidon subset above a sampled parabola

For a sampled plane map and parabola, let `M` be the largest size of a Sidon
subset of the full integer preimage and `H` the number of occupied graph
points. Each extra point costs two distinct nonzero source differences in
the kernel. In the dense digit model, `(M - H) / p` tends uniformly to zero
in mean absolute value, and `M / p` concentrates at `1 - exp(-|X| / p²)`.
-/

namespace ErdosSwarm.Erdos530ParabolaPreimage

open Finset Filter Erdos530DigitTuple Erdos530DigitMoments Erdos530DigitLevel
  Erdos530KernelDifferences Erdos530ParabolaSlice Erdos530ParabolaConcentration
open scoped BigOperators Pointwise Topology

/-- The base-16 integer with the given digits in positions zero through `r - 1`. -/
def encodeRow {r : ℕ} (x : Fin r → Fin 8) : ℤ :=
  (Behrend.map 16 (fun i => (x i).val) : ℕ)

private theorem encodeRow_injective {r : ℕ} : Function.Injective (encodeRow (r := r)) := by
  intro x y h
  simp only [encodeRow, Nat.cast_inj] at h
  have he := Behrend.map_injOn (fun i => (x i).isLt.trans (by decide : 8 < 16))
    (fun i => (y i).isLt.trans (by decide : 8 < 16)) h
  exact funext fun i => Fin.ext (congrFun he i)

/-- Pair sums agree in the prime-field digit space exactly when the encoded
integer sums agree. Repetitions among the four rows are allowed. -/
theorem modRow_add_eq_iff {r p : ℕ} [Fact p.Prime] (hp : 14 < p) (a b c d : Fin r → Fin 8) :
    modRow p a + modRow p b = modRow p c + modRow p d ↔
      encodeRow a + encodeRow b = encodeRow c + encodeRow d := by
  unfold encodeRow
  rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]
  constructor
  · intro h
    have hs : (fun i => (a i).val) + (fun i => (b i).val) =
        (fun i => (c i).val) + (fun i => (d i).val) := by
      funext i
      have hlt (x y : Fin 8) : x.val + y.val < p := by
        have := x.isLt
        have := y.isLt
        omega
      have hi := congrArg ZMod.val (congrFun h i)
      simpa only [modRow, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast_of_lt (hlt _ _)] using hi
    simpa only [map_add] using congrArg (Behrend.map 16) hs
  · intro h
    have box (x : Fin r → Fin 8) : (fun i => (x i).val) ∈ Behrend.box r 8 :=
      Behrend.mem_box.mpr fun i => (x i).isLt
    have hs := digit_sums_eq (box a) (box b) (box c) (box d) h
    funext i
    simpa only [modRow, Pi.add_apply, Nat.cast_add] using
      congrArg (Nat.cast (R := ZMod p)) (congrFun hs i)

private theorem card_le_max_of_subset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {S A : Finset α} (hSA : S ⊆ A) (hs : IsSidon (S : Set α)) : S.card ≤ A.maxSidonSubsetCard :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSA, hs⟩)

/-- Transport a maximum through two labelings of the same rows, in the
direction in which Sidon subsets pull back. -/
private theorem max_image_le {ι α β : Type*} [Nonempty ι] [AddCommMonoid α] [DecidableEq α]
    [AddCommMonoid β] [DecidableEq β] (Y : Finset ι) (f : ι → α) (g : ι → β)
    (hg : Function.Injective g)
    (hsum : ∀ a b c d, g a + g b = g c + g d → f a + f b = f c + f d) :
    (Y.image f).maxSidonSubsetCard ≤ (Y.image g).maxSidonSubsetCard := by
  classical
  let k := f ∘ Function.invFun g
  have hk (x) : k (g x) = f x := congrArg f (Function.leftInverse_invFun hg x)
  have him : (Y.image g).image k = Y.image f := by rw [image_image, show k ∘ g = f from funext hk]
  apply Finset.sup_le
  intro S hS
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hS
  obtain ⟨R, hR, hRs, hcard⟩ := Erdos530PrimeField.exists_sidon_of_image_sidon (Y.image g) k
    (by
      intro a ha b hb c hc d hd heq
      obtain ⟨a, _, rfl⟩ := mem_image.mp ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp hb
      obtain ⟨c, _, rfl⟩ := mem_image.mp hc
      obtain ⟨d, _, rfl⟩ := mem_image.mp hd
      simpa only [hk] using hsum a b c d heq)
    S (him ▸ mem_powerset.mp hsub) hsid
  exact hcard ▸ card_le_max_of_subset hR hRs

/-- The two encodings have the same true Sidon maximum on every row subset. -/
theorem maxSidonSubsetCard_encodeRow_eq {r p : ℕ} [Fact p.Prime] (hp : 14 < p)
    (Y : Finset (Fin r → Fin 8)) :
    (Y.image encodeRow).maxSidonSubsetCard = (Y.image (modRow p)).maxSidonSubsetCard :=
  le_antisymm
    (max_image_le Y _ _ (modRow_injective (by omega : 7 < p))
      (fun a b c d => (modRow_add_eq_iff hp a b c d).mp))
    (max_image_le Y _ _ encodeRow_injective (fun a b c d => (modRow_add_eq_iff hp a b c d).mpr))

/-- All occupied cells in a Sidon slice of the target have simultaneous Sidon
representatives in the full source preimage. -/
theorem occupied_le_maxSidonSubsetCard {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq V] [DecidableEq W] (A : Finset V) (L : V →+ W) (T : Finset W)
    (hs : IsSidon (↑(A.image L ∩ T) : Set W)) :
    (A.image L ∩ T).card ≤ (A.filter fun x => L x ∈ T).maxSidonSubsetCard := by
  obtain ⟨S, hS, hsid, hcard⟩ := Erdos530PrimeField.exists_sidon_of_image_sidon
    (A.filter fun x => L x ∈ T) L
    (fun a _ b _ c _ d _ h => by simpa only [← map_add] using congrArg L h) (A.image L ∩ T)
    (by
      intro y hy
      obtain ⟨hyA, hyT⟩ := mem_inter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyA
      exact mem_image_of_mem L (mem_filter.mpr ⟨hx, hyT⟩)) hs
  exact hcard ▸ card_le_max_of_subset hS hsid

/-- Every encoded row over an occupied point of the sampled parabola, including
all rows with the same image. -/
def integerPreimage {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : Finset ℤ :=
  (X.filter fun x => u.1 (modRow p x) ∈ projectedSlice X u).image encodeRow

/-- The occupied count and the integer maximum use exactly the same triple. -/
theorem preimage_comparison {r p : ℕ} [Fact p.Prime] (hp : 14 < p)
    (X : Finset (Fin r → Fin 8)) (u : ParabolaSample r p) :
    let H := (projectedSlice X u).card
    let M := (integerPreimage X u).maxSidonSubsetCard
    H ≤ M ∧ 2 * (M - H) ≤ (kernelDifferences (X.image (modRow p)) u.1.toAddMonoidHom).card := by
  let A := X.image (modRow p)
  let T := projectedSlice X u
  let L := u.1.toAddMonoidHom
  have hinter : A.image L ∩ T = T := inter_eq_right.mpr (filter_subset _ _)
  have hs : IsSidon (T : Set (ZMod p × ZMod p)) :=
    isSidon_parabolaSlice (Erdos530PrimeField.two_ne_zero_zmod (by omega : p ≠ 2)) _ _
  have hM : (integerPreimage X u).maxSidonSubsetCard =
      (A.filter fun x => L x ∈ T).maxSidonSubsetCard := by
    unfold integerPreimage
    rw [maxSidonSubsetCard_encodeRow_eq hp, show A = X.image (modRow p) from rfl, filter_image]
    rfl
  have lower := occupied_le_maxSidonSubsetCard A L T (hinter.symm ▸ hs)
  have upper := maxSidonSubsetCard_preimage_le A L T
  rw [hinter, ← hM] at lower upper
  refine ⟨lower, ?_⟩
  change 2 * (_ - T.card) ≤ (kernelDifferences A L).card
  omega

/-- Each coordinate difference belongs to the fifteen-element interval
from `-7` to `7` after reduction, and the zero vector is excluded. -/
theorem card_nonzero_digit_differences_le {r p : ℕ} [Fact p.Prime]
    (X : Finset (Fin r → Fin 8)) :
    let A := X.image (modRow p)
    ((A - A).erase 0).card ≤ 15 ^ r - 1 := by
  let offset (z : Fin r → Fin 15) (i : Fin r) : ZMod p := ((z i).val : ZMod p) - 7
  let C := univ.image offset
  have h0 : (0 : Fin r → ZMod p) ∈ C := by
    exact mem_image.mpr ⟨fun _ => 7, mem_univ _, funext fun i => by simp [offset]⟩
  have hC : C.card ≤ 15 ^ r := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      (card_image_le (s := univ) (f := offset))
  have hsub : X.image (modRow p) - X.image (modRow p) ⊆ C := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    let w (i : Fin r) : Fin 15 := ⟨(x i).val + 7 - (y i).val, by have := (x i).isLt; omega⟩
    refine mem_image.mpr ⟨w, mem_univ _, funext fun i => ?_⟩
    have hle : (y i).val ≤ (x i).val + 7 := by have := (y i).isLt; omega
    simp only [offset, w, Nat.cast_sub hle, Nat.cast_add, Nat.cast_ofNat, Pi.sub_apply, modRow]
    ring
  exact (card_le_card (erase_subset_erase 0 hsub)).trans (by rw [card_erase_of_mem h0]; omega)

/-- Expected difference between the maximum and the occupied count, averaging
over all maps, slopes and intercepts. -/
theorem expect_preimage_excess_le {r p : ℕ} [hp' : Fact p.Prime] (hp : 14 < p)
    [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)) :
    (𝔼 u : ParabolaSample r p,
      (((integerPreimage X u).maxSidonSubsetCard : ℝ) - (projectedSlice X u).card)) ≤
      ((15 : ℝ) ^ r - 1) / (2 * (p : ℝ) ^ 2) := by
  let A := X.image (modRow p)
  have point (u : ParabolaSample r p) :
      2 * (((integerPreimage X u).maxSidonSubsetCard : ℝ) - (projectedSlice X u).card) ≤
        (kernelDifferences A u.1.toAddMonoidHom).card := by
    obtain ⟨hlo, hhi⟩ := preimage_comparison hp X u
    rw [← Nat.cast_sub hlo]
    exact_mod_cast hhi
  have hmean := expect_le_expect (s := univ) (fun u _ => point u)
  have hk : (𝔼 u : ParabolaSample r p, ((kernelDifferences A u.1.toAddMonoidHom).card : ℝ)) =
      (((A - A).erase 0).card : ℝ) / (p : ℝ) ^ 2 := by
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const]
    simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq] using
      expect_card_kernelDifferences (W := ZMod p × ZMod p) (ZMod p) A
  rw [← mul_expect, hk] at hmean
  have hcard : (((A - A).erase 0).card : ℝ) ≤ (15 : ℝ) ^ r - 1 := by
    have h := (show (((A - A).erase 0).card : ℝ) ≤ ((15 ^ r - 1 : ℕ) : ℝ) by
      exact_mod_cast card_nonzero_digit_differences_le (p := p) X)
    simpa only [Nat.cast_sub (Nat.one_le_pow r 15 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] using h
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.out.pos
  apply (le_div_iff₀ (by positivity)).2
  linarith only [(le_div_iff₀ (sq_pos_of_pos hpR)).mp hmean, hcard]

/-- The maximum in the integer preimage normalized by the field size. -/
noncomputable def preimageFraction {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : ℝ :=
  ((integerPreimage X u).maxSidonSubsetCard : ℝ) / p

private theorem expect_abs_gap_le {r p : ℕ} [hp' : Fact p.Prime] (hp : 14 < p)
    [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)) :
    (𝔼 u : ParabolaSample r p, |preimageFraction X u - sliceFraction X u|) ≤
      (15 : ℝ) ^ r / (2 * (p : ℝ) ^ 3) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.out.pos
  have gap (u : ParabolaSample r p) : |preimageFraction X u - sliceFraction X u| =
      (((integerPreimage X u).maxSidonSubsetCard : ℝ) - (projectedSlice X u).card) / p := by
    rw [preimageFraction, sliceFraction, ← sub_div, abs_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (preimage_comparison hp X u).1)) hpR.le
  simp_rw [gap]
  rw [← expect_div]
  calc
    _ ≤ (((15 : ℝ) ^ r - 1) / (2 * (p : ℝ) ^ 2)) / p :=
      div_le_div_of_nonneg_right (expect_preimage_excess_le hp X) hpR.le
    _ ≤ _ := by
      rw [div_div, show 2 * (p : ℝ) ^ 2 * p = 2 * p ^ 3 by ring]
      gcongr
      linarith

/-- Counting Markov inequality for the absolute value of a finite random variable. -/
theorem mul_fraction_ge_le_expect_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) (δ : ℝ) :
    δ * (((univ.filter fun i => δ ≤ |f i|).card : ℝ) / Fintype.card ι) ≤ 𝔼 i, |f i| := by
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let bad := univ.filter fun i => δ ≤ |f i|
  calc
    δ * (bad.card : ℝ) = ∑ _i ∈ bad, δ := by simp [mul_comm]
    _ ≤ ∑ i ∈ bad, |f i| := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => abs_nonneg (f i)

section GeneralPlane

variable {F V : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V]
  [DecidableEq V]

/-- Signed normalized excess for any plane target and any linear map. -/
noncomputable def planeExcess (A : Finset V) (L : V →ₗ[F] F × F) (T : Finset (F × F)) : ℝ :=
  (((A.filter fun x => L x ∈ T).maxSidonSubsetCard : ℝ) - (A.image L ∩ T).card) / Fintype.card F

/-- A Sidon target can be chosen after the map. The expected absolute excess
after division by the field size costs at most half the nonzero difference
count divided by the cube of the field size. -/
theorem expect_abs_planeExcess_le [Fintype (V →ₗ[F] F × F)] (A : Finset V)
    (T : (V →ₗ[F] F × F) → Finset (F × F))
    (hT : ∀ L : V →ₗ[F] F × F, IsSidon (↑(A.image L ∩ T L) : Set (F × F))) :
    (𝔼 L, |planeExcess A L (T L)|) ≤
      (((A - A).erase 0).card : ℝ) / (2 * (Fintype.card F : ℝ) ^ 3) := by
  have point (L : V →ₗ[F] F × F) : |planeExcess A L (T L)| =
      (((A.filter fun x => L x ∈ T L).maxSidonSubsetCard - (A.image L ∩ T L).card : ℕ) : ℝ) /
        Fintype.card F := by
    have h : (A.image L ∩ T L).card ≤ (A.filter fun x => L x ∈ T L).maxSidonSubsetCard :=
      occupied_le_maxSidonSubsetCard A L.toAddMonoidHom (T L) (hT L)
    unfold planeExcess
    rw [← Nat.cast_sub h, abs_of_nonneg (by positivity)]
  simp_rw [point]
  rw [← expect_div]
  calc
    _ ≤ ((((A - A).erase 0).card : ℝ) / (2 * Fintype.card (F × F))) / Fintype.card F :=
      div_le_div_of_nonneg_right (expect_excess_preimage_le F A T) (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.card_prod, Nat.cast_mul, div_div]; ring

end GeneralPlane

/-- Along any family of finite-field planes, `o(|F|³)` distinct nonzero
differences suffice for convergence in mean absolute value and in probability,
even when the Sidon slice is selected as a function of the map. -/
theorem tendsto_planeExcess_of_sparse_differences {ι : Type*} {l : Filter ι} (K V : ι → Type*)
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (V i →ₗ[K i] K i × K i)] (A : ∀ i, Finset (V i))
    (T : ∀ i, (V i →ₗ[K i] K i × K i) → Finset (K i × K i))
    (hT : ∀ i (L : V i →ₗ[K i] K i × K i), IsSidon (↑((A i).image L ∩ T i L) : Set (K i × K i)))
    (hΔ : Tendsto (fun i => ((((A i - A i).erase 0).card : ℝ) / (Fintype.card (K i) : ℝ) ^ 3))
      l (𝓝 0)) :
    let f := fun i (L : V i →ₗ[K i] K i × K i) => planeExcess (A i) L (T i L)
    Tendsto (fun i => 𝔼 L, |f i L|) l (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ((univ.filter fun L => δ ≤ |f i L|).card : ℝ) /
        Fintype.card (V i →ₗ[K i] K i × K i)) l (𝓝 0) := by
  let f := fun i (L : V i →ₗ[K i] K i × K i) => planeExcess (A i) L (T i L)
  have hE : Tendsto (fun i => 𝔼 L, |f i L|) l (𝓝 0) := by
    apply squeeze_zero (fun i => expect_nonneg fun L _ => abs_nonneg (f i L))
      (fun i => (expect_abs_planeExcess_le (A i) (T i) (hT i)).trans_eq ?_)
      (by simpa only [zero_div] using hΔ.div_const 2)
    ring
  refine ⟨hE, fun δ hδ => ?_⟩
  apply squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    (by simpa only [zero_div] using hE.div_const δ)
  intro i
  exact (le_div_iff₀ hδ).2 ((mul_comm ..).le.trans (mul_fraction_ge_le_expect_abs (f i) δ))

/-- Under the two density hypotheses the prime is eventually at least `(5/2)^r`.
The slack between `(5/2)^2` and eight absorbs the linear factor. -/
private theorem eventually_pow_le_prime {B : ℝ} (hB : 0 < B) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
      (5 / 2 : ℝ) ^ r ≤ p := by
  let q : ℝ := 25 / 32
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hpoly : Tendsto (fun r : ℕ => (49 * (r : ℝ) + 1) * B * q ^ r) atTop (𝓝 0) := by
    have h := ((tendsto_self_mul_const_pow_of_lt_one hq hq').const_mul (49 * B)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul B)
    convert h using 1
    · ext r
      ring
    · simp
  filter_upwards [hpoly.eventually_lt_const zero_lt_one] with r hsmall p hp X hX hρ
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hd : (8 : ℝ) ^ r ≤ (49 * (r : ℝ) + 1) * X.card := by exact_mod_cast hX
  have hsize := (div_le_iff₀ (sq_pos_of_pos hpR)).mp hρ
  have hsq : ((5 / 2 : ℝ) ^ r) ^ 2 ≤ (p : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (49 * (r : ℝ) + 1) * B by positivity)).mp
    calc
      (49 * (r : ℝ) + 1) * B * ((5 / 2 : ℝ) ^ r) ^ 2 =
          ((49 * (r : ℝ) + 1) * B * q ^ r) * 8 ^ r := by
        rw [mul_assoc _ (q ^ r), ← mul_pow, ← pow_mul, Nat.mul_comm r 2, pow_mul]
        norm_num [q]
      _ ≤ 8 ^ r := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ (8 : ℝ) ^ r by positivity)
      _ ≤ (49 * (r : ℝ) + 1) * X.card := hd
      _ ≤ (49 * (r : ℝ) + 1) * B * (p : ℝ) ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsize (by positivity)
  exact (sq_le_sq₀ (by positivity) hpR.le).mp hsq

/-- The normalized digit-difference bound tends to zero uniformly over eligible samples and primes. -/
theorem eventually_digit_difference_bound_lt {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
      (15 : ℝ) ^ r / (2 * (p : ℝ) ^ 3) < η := by
  have hdecay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (24 / 25 : ℝ)) (by norm_num)
  filter_upwards [eventually_pow_le_prime hB,
    hdecay.eventually_lt_const (show 0 < 2 * η by positivity)] with r hbase hsmall p _ X hX hρ
  calc
    _ ≤ (15 : ℝ) ^ r / (2 * ((5 / 2 : ℝ) ^ r) ^ 3) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      exact hbase p X hX hρ
    _ = (24 / 25 : ℝ) ^ r / 2 := by
      rw [← pow_mul, Nat.mul_comm r 3, pow_mul, mul_comm (2 : ℝ), ← div_div, ← div_pow]
      norm_num
    _ < η := by linarith

private theorem expect_abs_lt_of_expect_sq_lt {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    {η : ℝ} (hη : 0 < η) (hs : (𝔼 i, f i ^ 2) < η ^ 2) : (𝔼 i, |f i|) < η := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at h
  nlinarith only [h, hs, hη, expect_nonneg (s := univ) (fun i _ => abs_nonneg (f i))]

/-- One dimension threshold controls the mean absolute error and every fixed
deviation probability for the normalized excess and for the normalized
integer maximum about the moving center `1 - exp(-|X| / p²)`. -/
theorem eventually_preimage_concentration {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
      let gap := fun u : ParabolaSample r p => preimageFraction X u - sliceFraction X u
      let err := fun u : ParabolaSample r p =>
        preimageFraction X u - (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))
      (𝔼 u, |gap u|) < ε ∧
        ((univ.filter fun u => δ ≤ |gap u|).card : ℝ) / Fintype.card (ParabolaSample r p) < ε ∧
        (𝔼 u, |err u|) < ε ∧
        ((univ.filter fun u => δ ≤ |err u|).card : ℝ) / Fintype.card (ParabolaSample r p) < ε := by
  let η := min ε (δ * ε) / 2
  have hη : 0 < η := half_pos (lt_min hε (mul_pos hδ hε))
  filter_upwards [eventually_digit_difference_bound_lt hB hη, eventually_lt_prime 14 hB,
    eventually_sliceFraction_concentration hB (sq_pos_of_pos hη) hδ] with r hgap hp hslice p _ _ X hX hρ
  let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
  let gap := fun u : ParabolaSample r p => preimageFraction X u - sliceFraction X u
  let err := fun u : ParabolaSample r p => preimageFraction X u - a
  have hg : (𝔼 u, |gap u|) < η :=
    (expect_abs_gap_le (hp p X hX hρ) X).trans_lt (hgap p X hX hρ)
  have hs := expect_abs_lt_of_expect_sq_lt (fun u => sliceFraction X u - a) hη (hslice p X hX hρ).1
  have he : (𝔼 u, |err u|) < min ε (δ * ε) := calc
    _ ≤ 𝔼 u, (|gap u| + |sliceFraction X u - a|) :=
      expect_le_expect fun u _ => abs_sub_le (preimageFraction X u) (sliceFraction X u) a
    _ < η + η := by rw [expect_add_distrib]; exact add_lt_add hg hs
    _ = _ := add_halves _
  have bounds (f : ParabolaSample r p → ℝ) (h : (𝔼 u, |f u|) < min ε (δ * ε)) :
      (𝔼 u, |f u|) < ε ∧ ((univ.filter fun u => δ ≤ |f u|).card : ℝ) /
        Fintype.card (ParabolaSample r p) < ε := by
    refine ⟨h.trans_le (min_le_left ..), (mul_lt_mul_iff_right₀ hδ).mp ?_⟩
    exact (mul_fraction_ge_le_expect_abs f δ).trans_lt (h.trans_le (min_le_right ..))
  have gb := bounds gap (hg.trans_le ((le_add_of_nonneg_right hη.le).trans_eq (add_halves _)))
  exact ⟨gb.1, gb.2, bounds err he⟩

end ErdosSwarm.Erdos530ParabolaPreimage
