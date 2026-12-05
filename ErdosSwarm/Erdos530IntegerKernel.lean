import Mathlib
import ErdosSwarm.Erdos530IntegerModel

/-!
# Erdős problem 530: an integer model for real row labels

"An integer model for arbitrary row labels" in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2: `k` real labels `x_1, …, x_k` can be
replaced by integers `y_1, …, y_k` that satisfy every relation `x_a + x_b = x_c + x_d` of the
real labels, are distinct where the real labels are, and have diameter `D` with `log D = O(k)`.

Lean-checked here, with no hypothesis on the labels:

* `exists_int_model_of_real_labels`: for `x : ι → ℝ`, `k = Fintype.card ι`, an integer vector `y`
  with `y i ≠ y j` whenever `x i ≠ x j`, `y i + y j = y s + y t` whenever
  `x i + x j = x s + x t`, and `y j - y i ≤ 2 k² C(k,2) 4^k`.
* `exists_int_vector_of_real_labels`: for one pair `x i ≠ x j`, such a `y` with `y i ≠ y j` and
  `|y l| ≤ 4^k`.
* `exists_int_kernel_vector`: the general statement behind it — a system of integer rows of
  `ℓ¹` norm at most `H` with a real solution off the hyperplane `lam = 0` has an integer solution
  off that hyperplane with entries at most `H^k`.
* `exists_large_fibre`, `exists_coords_injective`: the two counting steps.

The route differs from the note's.  The note takes a basis of the kernel of the relation matrix
by Cramer's rule and bounds its entries by `4^r` with Hadamard's inequality.  Here each pair of
labels gets its own kernel vector by the pigeonhole principle on the grid `{0, …, 4^r}^k`
(as in Siegel's lemma, with a side condition), with the same bound `4^r ≤ 4^k`; the vectors are
then combined by `Erdos530IntegerModel.exists_int_model_of_family`.  The family has `k²` members
rather than at most `k`, so the diameter bound is `2 k² C(k,2) 4^k ≤ k⁴ 4^k` in place of the
note's `k³ 4^k`; `log D = O(k)` either way.

Status.  The integer model is Lean-checked as stated above.  Its use in the row estimates,
that is, (4′) and (4) of the note for real row labels when `k³ = o(L)`, is in
`Erdos530RealRows`.
-/

namespace ErdosSwarm.Erdos530IntegerKernel

open Finset

/-- **A large fibre.**  For integer rows `ρ q : ι → ℤ`, `q : κ`, with `Σ_l |ρ q l| ≤ H`, some value
`w` of the map `z ↦ (Σ_l ρ q l · z l)_q` on the grid `{0, …, B}^ι` has a fibre `F` with
`(B + 1)^k ≤ (H B + 1)^{|κ|} · |F|`: the `q`-th coordinate of the map takes at most `H B + 1`
values. -/
theorem exists_large_fibre {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : κ → ι → ℤ) (H : ℕ)
    (hρ : ∀ a, ∑ l, |ρ a l| ≤ H) (B : ℕ) :
    ∃ w : κ → ℤ, (B + 1) ^ Fintype.card ι ≤ (H * B + 1) ^ Fintype.card κ *
      ((Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) B).filter
        fun z => ∀ a, ∑ l, ρ a l * z l = w a).card := by
  classical
  set S : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) B with hS
  set f : (ι → ℤ) → κ → ℤ := fun z a => ∑ l, ρ a l * z l with hf
  have hScard : S.card = (B + 1) ^ Fintype.card ι := by
    rw [hS, Fintype.card_piFinset]
    simp [Int.card_Icc]
  have hSne : S.Nonempty := ⟨fun _ => 0, by simp [hS, Fintype.mem_piFinset]⟩
  set T := S.image f with hTdef
  have hTne : T.Nonempty := hSne.image f
  have hT : T.card ≤ (H * B + 1) ^ Fintype.card κ := by
    have hsub : T ⊆ Fintype.piFinset fun a : κ =>
        Finset.Icc (-(∑ l, max (-ρ a l) 0) * B) ((∑ l, max (ρ a l) 0) * B) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [Fintype.mem_piFinset]
      intro a
      have hz' : ∀ l, 0 ≤ z l ∧ z l ≤ B := fun l =>
        Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz l)
      rw [Finset.mem_Icc]
      constructor
      · rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        rcases le_total 0 (ρ a l) with h | h
        · rw [max_eq_right (by linarith)]
          have := mul_nonneg h (hz' l).1
          linarith
        · rw [max_eq_left (by linarith)]
          nlinarith [(hz' l).1, (hz' l).2]
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        rcases le_total 0 (ρ a l) with h | h
        · rw [max_eq_left h]
          exact mul_le_mul_of_nonneg_left (hz' l).2 h
        · rw [max_eq_right h, zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg h (hz' l).1
    calc T.card ≤ _ := Finset.card_le_card hsub
      _ = ∏ a : κ, (Finset.Icc (-(∑ l, max (-ρ a l) 0) * B)
            ((∑ l, max (ρ a l) 0) * B)).card := Fintype.card_piFinset _
      _ ≤ ∏ _a : κ, (H * B + 1) := by
          refine Finset.prod_le_prod' fun a _ => ?_
          rw [Int.card_Icc, Int.toNat_le]
          have hsum : (∑ l, max (ρ a l) 0) + ∑ l, max (-ρ a l) 0 = ∑ l, |ρ a l| := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rcases le_total 0 (ρ a l) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
            · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
          have h1 := hρ a
          have h2 : (∑ l, |ρ a l|) * (B : ℤ) ≤ H * B :=
            mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
          rw [← hsum] at h2
          push_cast
          linarith
      _ = (H * B + 1) ^ Fintype.card κ := by simp
  obtain ⟨w, -, hmax⟩ := Finset.exists_max_image T
    (fun w => (S.filter fun z => f z = w).card) hTne
  refine ⟨w, ?_⟩
  have h1 : S.card ≤ (S.filter fun z => f z = w).card * T.card :=
    Finset.card_le_mul_card_image S _ fun a ha => hmax a ha
  have hfib : (S.filter fun z => f z = w)
      = S.filter fun z => ∀ a, ∑ l, ρ a l * z l = w a :=
    Finset.filter_congr fun z _ => funext_iff
  rw [← hfib, ← hScard]
  calc S.card ≤ (S.filter fun z => f z = w).card * T.card := h1
    _ ≤ (S.filter fun z => f z = w).card * (H * B + 1) ^ Fintype.card κ := Nat.mul_le_mul_left _ hT
    _ = _ := Nat.mul_comm _ _


/-- **Coordinates of a subspace.**  A subspace `K` of `ι → 𝕜` of dimension `d` has `d`
coordinates `J ⊆ ι` on which every vector of `K` is determined: a vector of `K` vanishing on
`J` is zero.  (The coordinate functionals span the dual of `K`; `J` indexes a basis among
them.) -/
theorem exists_coords_injective {ι : Type*} [Fintype ι] {𝕜 : Type*} [Field 𝕜]
    (K : Submodule 𝕜 (ι → 𝕜)) :
    ∃ J : Finset ι, J.card = Module.finrank 𝕜 K ∧ ∀ y ∈ K, (∀ l ∈ J, y l = 0) → y = 0 := by
  classical
  let g : ι → Module.Dual 𝕜 K := fun l => (LinearMap.proj l).comp K.subtype
  have hspan : Submodule.span 𝕜 (Set.range g) = ⊤ := by
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span 𝕜 (Set.range g))
    rw [← h]
    have hco : (Submodule.span 𝕜 (Set.range g)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_dualCoannihilator] at hy
      rw [Submodule.mem_bot]
      apply Subtype.ext
      funext l
      exact hy (g l) (Submodule.subset_span ⟨l, rfl⟩)
    rw [hco, Submodule.dualAnnihilator_bot]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' 𝕜 g
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hsp' : ⊤ ≤ Submodule.span 𝕜 (Set.range (g ∘ a)) := by rw [hsp, hspan]
  let b := Module.Basis.mk hli hsp'
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ,
      ← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  · intro y hy hJ
    funext l
    have hφ : g l ∈ Submodule.span 𝕜 (Set.range (g ∘ a)) := hsp' Submodule.mem_top
    have hzero : ∀ φ ∈ Submodule.span 𝕜 (Set.range (g ∘ a)), φ ⟨y, hy⟩ = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨c, rfl⟩ := hφ
        exact hJ (a c) (Finset.mem_image_of_mem a (Finset.mem_univ c))
      | zero => rfl
      | add φ ψ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
      | smul c φ _ h => rw [LinearMap.smul_apply, h, smul_zero]
    exact hzero (g l) hφ

/-- **A bounded integer solution off a hyperplane.**  Let `ρ q : ι → ℤ`, `q : κ`, be integer
rows with `Σ_l |ρ q l| ≤ H` (`H ≥ 1`) and `lam : ι → ℤ` one more row.  If some real vector `x`
satisfies `ρ q · x = 0` for all `q` and `lam · x ≠ 0`, then so does an integer vector `y` with
`|y l| ≤ H^k`, `k = Fintype.card ι`.

Proof (pigeonhole; no determinants).  Let `r` be the rank of the rows and `d = k - r` the
dimension of their real kernel `K`; `K ∩ ker lam` has dimension `d' < d` because of `x`.  Put
`B = H^r`.  By `exists_coords_injective` the values of the rows on the grid `{0, …, B}^ι` are
determined by `r` of them, so some fibre `F` has `(B+1)^k ≤ (H B + 1)^r |F|`
(`exists_large_fibre`).  If `lam` were constant on `F`, the differences of points of `F` would
lie in `K ∩ ker lam`, so `F` would inject into `d'` coordinates and `|F| ≤ (B+1)^{d'}`; but
`(H B + 1)^r ≤ B (B+1)^r < (B+1)^{r+1}`.  So `y = z - z'` for two points of `F`. -/
theorem exists_int_kernel_vector {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ρ : κ → ι → ℤ) (H : ℕ) (hH : 1 ≤ H) (hρ : ∀ q, ∑ l, |ρ q l| ≤ H) (lam : ι → ℤ)
    (x : ι → ℝ) (hx : ∀ q, ∑ l, (ρ q l : ℝ) * x l = 0) (hlam : ∑ l, (lam l : ℝ) * x l ≠ 0) :
    ∃ y : ι → ℤ, (∀ q, ∑ l, ρ q l * y l = 0) ∧ ∑ l, lam l * y l ≠ 0 ∧
      ∀ l, |y l| ≤ (H : ℤ) ^ Fintype.card ι := by
  classical
  let Φ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) := LinearMap.pi fun q => ∑ l, (ρ q l : ℝ) • LinearMap.proj l
  have hΦ : ∀ v q, Φ v q = ∑ l, (ρ q l : ℝ) * v l := by
    intro v q
    simp [Φ, LinearMap.sum_apply]
  let Lam : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ l, (lam l : ℝ) • LinearMap.proj l
  have hLam : ∀ v, Lam v = ∑ l, (lam l : ℝ) * v l := by
    intro v
    simp [Lam, LinearMap.sum_apply]
  have hxK : x ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker]
    funext q
    rw [hΦ]
    exact hx q
  have hxK' : x ∉ LinearMap.ker Φ ⊓ LinearMap.ker Lam := fun h =>
    hlam (by rw [← hLam]; exact LinearMap.mem_ker.mp h.2)
  have hlt : Module.finrank ℝ ↥(LinearMap.ker Φ ⊓ LinearMap.ker Lam)
      < Module.finrank ℝ ↥(LinearMap.ker Φ) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun h => hxK' (h.symm ▸ hxK))
  have hrn : Module.finrank ℝ ↥(LinearMap.range Φ) + Module.finrank ℝ ↥(LinearMap.ker Φ)
      = Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h
  obtain ⟨JW, hJW, hJWinj⟩ := exists_coords_injective (LinearMap.range Φ)
  obtain ⟨J', hJ', hJ'inj⟩ := exists_coords_injective (LinearMap.ker Φ ⊓ LinearMap.ker Lam)
  generalize Module.finrank ℝ ↥(LinearMap.range Φ) = r at hJW hrn
  generalize Module.finrank ℝ ↥(LinearMap.ker Φ) = d at hlt hrn
  generalize Module.finrank ℝ ↥(LinearMap.ker Φ ⊓ LinearMap.ker Lam) = d' at hJ' hlt
  obtain ⟨w, hw⟩ := exists_large_fibre (κ := JW) (fun q => ρ q.1) H (fun q => hρ q.1) (H ^ r)
  rw [Fintype.card_coe, hJW] at hw
  generalize hB : H ^ r = B at hw
  generalize hF : ((Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) B).filter
        fun z => ∀ a : JW, ∑ l, ρ a.1 l * z l = w a) = F at hw
  have hmemF : ∀ z ∈ F, (∀ l, 0 ≤ z l ∧ z l ≤ B) ∧ ∀ a : JW, ∑ l, ρ a.1 l * z l = w a := by
    intro z hz
    rw [← hF] at hz
    exact ⟨fun l => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hz).1 l),
      (Finset.mem_filter.mp hz).2⟩
  have hdiffK : ∀ z ∈ F, ∀ z' ∈ F, (fun l => ((z l - z' l : ℤ) : ℝ)) ∈ LinearMap.ker Φ := by
    intro z hz z' hz'
    rw [LinearMap.mem_ker]
    apply hJWinj _ (LinearMap.mem_range_self Φ _)
    intro q hq
    rw [hΦ]
    have h1 := (hmemF z hz).2 ⟨q, hq⟩
    have h2 := (hmemF z' hz').2 ⟨q, hq⟩
    have h3 : ∑ l, ρ q l * (z l - z' l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h1, h2, sub_self]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h3
  by_contra hcon
  push Not at hcon
  have hrk : r ≤ Fintype.card ι := by omega
  have hBle : (B : ℤ) ≤ (H : ℤ) ^ Fintype.card ι := by
    rw [← hB]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hH) hrk
  have hdiffK' : ∀ z ∈ F, ∀ z' ∈ F,
      (fun l => ((z l - z' l : ℤ) : ℝ)) ∈ LinearMap.ker Φ ⊓ LinearMap.ker Lam := by
    intro z hz z' hz'
    refine ⟨hdiffK z hz z' hz', ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hLam]
    by_contra hne
    have hrel : ∀ q, ∑ l, ρ q l * (z l - z' l) = 0 := by
      intro q
      have hk := hdiffK z hz z' hz'
      rw [LinearMap.mem_ker] at hk
      have h := congrFun hk q
      rw [hΦ, Pi.zero_apply] at h
      exact_mod_cast h
    have hl0 : ∑ l, lam l * (z l - z' l) ≠ 0 := by
      intro h0
      apply hne
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h0
    obtain ⟨l, hl⟩ := hcon (fun l => z l - z' l) hrel hl0
    have h1 := (hmemF z hz).1 l
    have h2 := (hmemF z' hz').1 l
    have h3 : |z l - z' l| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hFcard : F.card ≤ (B + 1) ^ d' := by
    rw [← hJ']
    have h : F.card ≤ (Fintype.piFinset fun _ : J' => Finset.Icc (0 : ℤ) B).card := by
      refine Finset.card_le_card_of_injOn (fun z (l : J') => z l.1) ?_ ?_
      · intro z hz
        exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun l =>
          Finset.mem_Icc.mpr ((hmemF z hz).1 l.1))
      · intro z hz z' hz' hzz
        have h0 := hJ'inj _ (hdiffK' z hz z' hz') (fun l hl => by
          have h := congrFun hzz ⟨l, hl⟩
          simp only at h
          rw [h, sub_self, Int.cast_zero])
        funext l
        have h := congrFun h0 l
        rw [Pi.zero_apply] at h
        have h' : z l - z' l = 0 := by exact_mod_cast h
        linarith
    rw [Fintype.card_piFinset] at h
    simpa [Int.card_Icc] using h
  have h1 : (H * B + 1) ^ r ≤ B * (B + 1) ^ r := by
    calc (H * B + 1) ^ r ≤ (H * (B + 1)) ^ r := Nat.pow_le_pow_left (by nlinarith) r
      _ = B * (B + 1) ^ r := by rw [mul_pow, hB]
  have h2 : (B + 1) ^ (r + d) ≤ B * (B + 1) ^ r * (B + 1) ^ d' := by
    calc (B + 1) ^ (r + d) = (B + 1) ^ Fintype.card ι := by rw [hrn]
      _ ≤ (H * B + 1) ^ r * F.card := hw
      _ ≤ B * (B + 1) ^ r * (B + 1) ^ d' := Nat.mul_le_mul h1 hFcard
  have h3 : B * (B + 1) ^ r * (B + 1) ^ d' < (B + 1) ^ (r + d) := by
    calc B * (B + 1) ^ r * (B + 1) ^ d' < (B + 1) * (B + 1) ^ r * (B + 1) ^ d' := by
          have hpos : 0 < (B + 1) ^ r * (B + 1) ^ d' := by positivity
          nlinarith
      _ = (B + 1) ^ (r + 1 + d') := by ring
      _ ≤ (B + 1) ^ (r + d) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **One pair of real labels.**  For real labels `x : ι → ℝ` and `x i ≠ x j` there is an
integer vector `y` with `y i ≠ y j`, entries of absolute value at most `4^k`
(`k = Fintype.card ι`), that preserves every equality `x a + x b = x c + x d`.  (The rows are
`e_a + e_b - e_c - e_d`, of `ℓ¹` norm at most `4`; `exists_int_kernel_vector`.) -/
theorem exists_int_vector_of_real_labels {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (i j : ι) (hij : x i ≠ x j) :
    ∃ y : ι → ℤ, (∀ a b c d, x a + x b = x c + x d → y a + y b = y c + y d) ∧ y i ≠ y j ∧
      ∀ l, |y l| ≤ 4 ^ Fintype.card ι := by
  classical
  let κ := {q : ι × ι × ι × ι // x q.1 + x q.2.1 = x q.2.2.1 + x q.2.2.2}
  let ρ : κ → ι → ℤ := fun q l =>
    (if l = q.1.1 then 1 else 0) + (if l = q.1.2.1 then 1 else 0)
      - (if l = q.1.2.2.1 then 1 else 0) - (if l = q.1.2.2.2 then 1 else 0)
  have hρ : ∀ q : κ, ∑ l, |ρ q l| ≤ ((4 : ℕ) : ℤ) := by
    intro q
    calc ∑ l, |ρ q l| ≤ ∑ l, (((if l = q.1.1 then 1 else 0) + (if l = q.1.2.1 then 1 else 0)
            + (if l = q.1.2.2.1 then 1 else 0) + (if l = q.1.2.2.2 then 1 else 0) : ℤ)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          simp only [ρ]
          split_ifs <;> norm_num
      _ = ((4 : ℕ) : ℤ) := by simp [Finset.sum_add_distrib]
  have hx : ∀ q : κ, ∑ l, (ρ q l : ℝ) * x l = 0 := by
    intro q
    have hq := q.2
    simp [ρ, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hl : ∑ l, (((if l = i then 1 else 0) - (if l = j then 1 else 0) : ℤ) : ℝ) * x l ≠ 0 := by
    simpa [sub_mul, Finset.sum_sub_distrib] using sub_ne_zero.mpr hij
  obtain ⟨y, hy, hlam, hbound⟩ := exists_int_kernel_vector ρ 4 (by norm_num) hρ
    (fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)) x hx hl
  refine ⟨y, ?_, ?_, by simpa using hbound⟩
  · intro a b c d h
    have h' := hy ⟨(a, b, c, d), h⟩
    simp [ρ, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h'
    linarith
  · intro h
    apply hlam
    simp [sub_mul, Finset.sum_sub_distrib, h]

/-- **An integer model for real labels.**  For real labels `x : ι → ℝ`, `k = Fintype.card ι`,
there are integer labels `y : ι → ℤ` that are distinct wherever the real labels are, satisfy
`y i + y j = y s + y t` whenever `x i + x j = x s + x t`, and have diameter at most
`2 k² C(k,2) 4^k` (so `log D = O(k)`). -/
theorem exists_int_model_of_real_labels {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ y : ι → ℤ, (∀ i j, x i ≠ x j → y i ≠ y j) ∧
      (∀ i j k l, x i + x j = x k + x l → y i + y j = y k + y l) ∧
      (∀ i j, y j - y i ≤
        ((2 * Fintype.card ι ^ 2 * (Fintype.card ι).choose 2 * 4 ^ Fintype.card ι : ℕ) : ℤ)) := by
  classical
  have hpair : ∀ b : ι × ι, ∃ y : ι → ℤ,
      (∀ a b' c d, x a + x b' = x c + x d → y a + y b' = y c + y d) ∧
      (x b.1 ≠ x b.2 → y b.1 ≠ y b.2) ∧ ∀ l, |y l| ≤ 4 ^ Fintype.card ι := by
    intro b
    by_cases h : x b.1 = x b.2
    · exact ⟨0, fun _ _ _ _ _ => rfl, fun h' => absurd h h', fun l => by simp⟩
    · obtain ⟨y, h1, h2, h3⟩ := exists_int_vector_of_real_labels x b.1 b.2 h
      exact ⟨y, h1, fun _ => h2, h3⟩
  choose v hv1 hv2 hv3 using hpair
  obtain ⟨y, hy1, hy2, hy3⟩ := Erdos530IntegerModel.exists_int_model_of_family x
    (Finset.univ : Finset (ι × ι)) v (4 ^ Fintype.card ι)
    (fun b _ l => by simpa using hv3 b l)
    (fun i j hij => ⟨(i, j), Finset.mem_univ _, hv2 (i, j) hij⟩)
    (fun b _ i j k l h => hv1 b i j k l h)
  refine ⟨y, hy1, hy2, fun i j => ?_⟩
  have h := hy3 i j
  rw [Finset.card_univ, Fintype.card_prod] at h
  have e : 2 * (Fintype.card ι * Fintype.card ι) * (Fintype.card ι).choose 2
      * 4 ^ Fintype.card ι
      = 2 * Fintype.card ι ^ 2 * (Fintype.card ι).choose 2 * 4 ^ Fintype.card ι := by ring
  rw [e] at h
  exact h

/-- An instance: any four real labels have integer labels with the same equal pair sums and the
same coincidences, of diameter at most `2 · 16 · 6 · 256 = 49152`. -/
theorem exists_int_model_of_four_labels (x : Fin 4 → ℝ) :
    ∃ y : Fin 4 → ℤ, (∀ i j, x i ≠ x j → y i ≠ y j) ∧
      (∀ i j k l, x i + x j = x k + x l → y i + y j = y k + y l) ∧
      ∀ i j, y j - y i ≤ 49152 := by
  obtain ⟨y, h1, h2, h3⟩ := exists_int_model_of_real_labels x
  refine ⟨y, h1, h2, fun i j => ?_⟩
  have h := h3 i j
  have h4 : Nat.choose 4 2 = 6 := by decide
  rw [Fintype.card_fin, h4] at h
  exact h

/-- A use of the model with irrational labels: for `0, 1, √2, 1 + √2` the integer labels it
gives are four distinct integers with `y 0 + y 3 = y 1 + y 2`.  (The statement alone also has the
direct witness `0, 1, 2, 3`; the point is that it follows from `exists_int_model_of_real_labels`
with no information on `√2` beyond `1 < √2`.) -/
theorem exists_int_model_sqrt_two_labels :
    ∃ y : Fin 4 → ℤ, Function.Injective y ∧ y 0 + y 3 = y 1 + y 2 := by
  obtain ⟨y, h1, h2, -⟩ := exists_int_model_of_real_labels (![0, 1, √2, 1 + √2] : Fin 4 → ℝ)
  have h2lt : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨y, fun i j hij => ?_, h2 0 3 1 2 (by simp)⟩
  by_contra hne
  refine h1 i j ?_ hij
  fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;> first | positivity | linarith

end ErdosSwarm.Erdos530IntegerKernel
