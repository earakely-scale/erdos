import ErdosSwarm.Erdos530Marginal.CliqueOccupancy

/-!
# Erdős #530 P9fw: neighbourhoods whose clique number grows with `K`

`CliqueOccupancy.lean` treats sites whose neighbours have bounded clique number, with a constant `α`
that is not explicit. Here `α` is explicit and small enough for the clique bound to grow with `K`.

* `localOccupancy_of_clique_le`: if the cliques in `T` have at most `r` elements, `t ≥ 1` and
  `k = (r + 1) t`, then `LocalOccupancy G T ((16 k) ^ (2 k)) (2 / t)`.
* `GrowthOK r C K`: the condition `8 (16 k) ^ (2 k) ≤ K` for `k = (r + 1) (16 C + 1)`.
* `eventually_growthOK_log`: for fixed `C` it holds for every large `K` with
  `r = ⌊log K / ((64 C + 4) log log K)⌋`.
* `limsup_le_of_deletion_clique_growth`: the weighted deletion hypothesis is needed only for
  weightings with more than an `η_K`-fraction on `cliqueSites (r K) (C K) K`, for any `r` and `C`
  with `GrowthOK (r K) (C K) K` for large `K`, and also more than an `η_K`-fraction on the sites
  failing the local Reed condition.
* `limsup_le_of_deletion_clique_log`: the case of fixed `C` and
  `r = ⌊log K / ((64 C + 4) log log K)⌋`.

The hypothesis for these weightings is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- An explicit range in which `2 ^ a` beats the polynomial of `exists_forall_mul_pow_le_two_pow`:
`a ≥ 64 k ^ 2` with `k = (r + 1) t`. -/
lemma mul_pow_le_two_pow {r t a : ℕ} (ht : 0 < t) (ha : 64 * ((r + 1) * t) ^ 2 ≤ a) :
    2 * (t * ((2 * a) ^ r + 1) ^ t) ≤ 2 ^ a := by
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 1) * t := ⟨_, rfl⟩
  rw [← hk] at ha
  have hk1 : 1 ≤ k := hk ▸ Nat.mul_pos (Nat.succ_pos r) ht
  have htk : t ≤ k := hk ▸ Nat.le_mul_of_pos_left t (Nat.succ_pos r)
  have ha1 : 1 ≤ a := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = a / (2 * k) := ⟨_, rfl⟩
  have hq1 : 2 * k * q ≤ a := hq ▸ Nat.mul_div_le a (2 * k)
  have hq2 : a < 2 * k * (q + 1) := by
    rw [hq]; exact Nat.lt_mul_div_succ a (by omega)
  have hq3 : 32 * k ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hsq : q ^ 2 ≤ 2 ^ q := by
    have h4 : 4 ≤ q := by omega
    clear * - h4
    induction q, h4 using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  have h4a : 4 * a ≤ 2 ^ q := by
    refine le_trans ?_ hsq
    nlinarith
  have h2t : 2 * t ≤ 2 ^ (q * k) := by
    calc 2 * t ≤ q := by omega
      _ ≤ 2 ^ q := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (q * k) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right q hk1)
  have h2 : (2 * a) ^ r + 1 ≤ (4 * a) ^ (r + 1) := by
    have h3 : (2 * a) ^ r ≤ (4 * a) ^ r := Nat.pow_le_pow_left (by omega) r
    have h4 : 1 ≤ (4 * a) ^ r := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : ((2 * a) ^ r + 1) ^ t ≤ 2 ^ (q * k) := by
    refine (Nat.pow_le_pow_left h2 t).trans ?_
    rw [← pow_mul, ← hk, pow_mul]
    exact Nat.pow_le_pow_left h4a k
  calc 2 * (t * ((2 * a) ^ r + 1) ^ t) = 2 * t * ((2 * a) ^ r + 1) ^ t := by ring
    _ ≤ 2 ^ (q * k) * 2 ^ (q * k) := Nat.mul_le_mul h2t h3
    _ = 2 ^ (2 * k * q) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos hq1

/-- The size of the constant: `2 t (n + 1) ^ t ≤ (16 k) ^ (2 k)` for `n ≤ (128 k ^ 2) ^ r`. -/
lemma two_mul_pow_le {r t n : ℕ} (ht : 0 < t) (hn : n ≤ (2 * (64 * ((r + 1) * t) ^ 2)) ^ r) :
    2 * (t * (n + 1) ^ t) ≤ (16 * ((r + 1) * t)) ^ (2 * ((r + 1) * t)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 1) * t := ⟨_, rfl⟩
  rw [← hk] at hn ⊢
  have hk1 : 1 ≤ k := hk ▸ Nat.mul_pos (Nat.succ_pos r) ht
  have htk : t ≤ k := hk ▸ Nat.le_mul_of_pos_left t (Nat.succ_pos r)
  have hB : 2 ≤ 2 * (64 * k ^ 2) := by nlinarith
  have h1 : n + 1 ≤ (2 * (64 * k ^ 2)) ^ (r + 1) := by
    have : 1 ≤ (2 * (64 * k ^ 2)) ^ r := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h2 : (n + 1) ^ t ≤ (2 * (64 * k ^ 2)) ^ k := by
    refine (Nat.pow_le_pow_left h1 t).trans_eq ?_
    rw [← pow_mul, ← hk]
  have h3 : 2 * t ≤ 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this
      omega
    · clear * - h htk
      refine (Nat.mul_le_mul_left 2 htk).trans ?_
      clear htk
      induction k, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
  calc 2 * (t * (n + 1) ^ t) = 2 * t * (n + 1) ^ t := by ring
    _ ≤ 2 ^ k * (2 * (64 * k ^ 2)) ^ k := Nat.mul_le_mul h3 h2
    _ = (16 * k) ^ (2 * k) := by rw [← mul_pow, pow_mul]; congr 1; ring

/-- **An explicit occupancy constant.** If every clique in `T` has at most `r` elements, `t ≥ 1` and
`k = (r + 1) t`, then `LocalOccupancy G T ((16 k) ^ (2 k)) (2 / t)`. -/
theorem localOccupancy_of_clique_le {G : SimpleGraph V} {T : Finset V} {r t : ℕ} (ht : 0 < t)
    (hT : ∀ Q ⊆ T, G.IsClique (Q : Set V) → Q.card ≤ r) :
    LocalOccupancy G T (((16 * ((r + 1) * t)) ^ (2 * ((r + 1) * t)) : ℕ) : ℚ) (2 / t) := by
  intro F hF
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hS0 : 0 ≤ ∑ U ∈ indepSets G F, (U.card : ℚ) := sum_nonneg fun U _ => by positivity
  have hsub : indepSets G F ⊆ F.powerset := fun U hU => mem_powerset.2 (mem_indepSets.1 hU).1
  have hsmall : ((indepSets G F).filter fun U => U.card < t).card ≤ t * (F.card + 1) ^ t :=
    (card_le_card (filter_subset_filter _ hsub)).trans (card_filter_card_lt_le_pow F t)
  rcases lt_or_ge (indepSets G F).card
    (2 * ((indepSets G F).filter fun U => U.card < t).card) with hlt | hle
  · -- mostly small independent sets: then there are few vertices, and few independent sets
    obtain ⟨I, hI, hmax⟩ := exists_max_image (indepSets G F) card
      ⟨∅, mem_indepSets.2 ⟨empty_subset _, by simp⟩⟩
    obtain ⟨hIF, hIi⟩ := mem_indepSets.1 hI
    have hn := card_le_of_clique_le r F (fun Q hQ => hT Q (hQ.trans hF)) hmax
    have h1 : 2 ^ I.card ≤ (indepSets G F).card := by
      rw [← card_powerset]
      refine card_le_card fun U hU => mem_indepSets.2 ?_
      have hU := mem_powerset.1 hU
      exact ⟨hU.trans hIF, fun u hu w hw => hIi u (hU hu) w (hU hw)⟩
    have hcount := hlt.trans_le (Nat.mul_le_mul_left 2 hsmall)
    have hIle : F.card ≤ (2 * (64 * ((r + 1) * t) ^ 2)) ^ r := by
      rcases le_total I.card (64 * ((r + 1) * t) ^ 2) with h | h
      · exact hn.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) r)
      · have h5 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t
          (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) t))
        exact absurd (h1.trans_lt hcount) (not_lt.2 (h5.trans (mul_pow_le_two_pow ht h)))
    have h2 : ((indepSets G F).card : ℚ) + 1 ≤
        ((16 * ((r + 1) * t)) ^ (2 * ((r + 1) * t)) : ℕ) := by
      exact_mod_cast (Nat.succ_le_of_lt hcount).trans (two_mul_pow_le ht hIle)
    have := mul_nonneg (by positivity : (0 : ℚ) ≤ 2 / t) hS0
    linarith
  -- at least half of the independent sets have `t` or more elements
  have h3 := card_filter_add_card_filter_not (s := indepSets G F) fun U => U.card < t
  have h4 : (indepSets G F).card ≤ 2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by
    omega
  have h4' : ((indepSets G F).card : ℚ) ≤
      2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by exact_mod_cast h4
  have hbig : (t : ℚ) * ((indepSets G F).filter fun U => ¬ U.card < t).card ≤
      ∑ U ∈ indepSets G F, (U.card : ℚ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun U => ¬ U.card < t) _) fun U _ _ => by positivity)
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun U hU => by exact_mod_cast not_lt.1 (mem_filter.1 hU).2
  have h5 := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℚ) ≤ 2 / t)
  have h6 : (2 : ℚ) / t * (t * ((indepSets G F).filter fun U => ¬ U.card < t).card) =
      2 * ((indepSets G F).filter fun U => ¬ U.card < t).card := by field_simp
  have h7 : (1 : ℚ) ≤ (((16 * ((r + 1) * t)) ^ (2 * ((r + 1) * t)) : ℕ) : ℚ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by positivity)
  linarith

/-- The condition under which cliques of `r` neighbours are harmless at level `K`, for vertices with
at most `C K` neighbours: `8 (16 k) ^ (2 k) ≤ K` with `k = (r + 1) (16 C + 1)`. -/
def GrowthOK (r C K : ℕ) : Prop :=
  8 * (16 * ((r + 1) * (16 * C + 1))) ^ (2 * ((r + 1) * (16 * C + 1))) ≤ K

/-- **Failing sites, explicit form.** If `GrowthOK r C K` and `a ≥ 1/2`, then in every graph each
vertex that fails the occupancy condition for `(b (2 - b), a)`, `b = 1/K`, has more than `C K`
neighbours or a clique of more than `r` neighbours. -/
theorem occupancyExcess_subset_of_growthOK [DecidableEq V] (G : SimpleGraph V) (Z : Finset V)
    {r C K : ℕ} {a : ℚ} (h : GrowthOK r C K) (ha : 1 / 2 ≤ a) :
    occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z ⊆ cliqueSites r C K G Z := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) h
  exact occupancyExcess_subset_cliqueSites hK rfl (by exact_mod_cast h) ha
    fun T hT => localOccupancy_of_clique_le (Nat.succ_pos _) hT

/-- For fixed `C`, cliques of up to `log K / ((64 C + 4) log log K)` neighbours are harmless for
every large `K`. -/
theorem eventually_growthOK_log (C : ℕ) : ∀ᶠ K : ℕ in atTop,
    GrowthOK ⌊Real.log K / ((64 * C + 4) * Real.log (Real.log K))⌋₊ C K := by
  have hL : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hL
  have hD : (0 : ℝ) < 16 * C + 1 := by positivity
  have ho := hL.eventually (Real.isLittleO_log_id_atTop.bound
    (by positivity : (0 : ℝ) < 1 / (8 * (16 * C + 1))))
  filter_upwards [hL.eventually_ge_atTop (32 * (16 * C + 1)), hl.eventually_ge_atTop 8, ho,
    eventually_gt_atTop 0] with K h1 h2 h3 hK
  simp only [Function.comp_apply] at h2
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log K := ⟨_, rfl⟩
  rw [← hLd] at h1 h2 h3 ⊢
  obtain ⟨l, hld⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  rw [← hld] at h2 h3 ⊢
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hL0 : 0 < L := by nlinarith
  have hl0 : 0 < l := by linarith
  have h3' : 8 * (16 * C + 1) * l ≤ L := by
    simp only [id, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hL0] at h3
    rwa [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at h3
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊L / ((64 * C + 4) * l)⌋₊ := ⟨_, rfl⟩
  rw [← hr]
  have hrle : (r : ℝ) ≤ L / ((64 * C + 4) * l) := hr ▸ Nat.floor_le (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 1) * (16 * C + 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos _)
  have hkl : 4 * (k * l) ≤ L + 4 * (16 * C + 1) * l := by
    rw [le_div_iff₀ (by positivity)] at hrle
    rw [hk]
    push_cast
    nlinarith
  have hkL : 16 * (k : ℝ) ≤ L := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hk0 : (0 : ℝ) < 16 * k := by positivity
  have hlog : Real.log (16 * k) ≤ l := hld ▸ Real.log_le_log hk0 hkL
  have h8 : Real.log 8 ≤ 7 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hmain : Real.log (8 * (16 * k) ^ (2 * k)) ≤ Real.log K := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, ← hLd]
    push_cast
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * k)
    nlinarith
  have := (Real.log_le_log_iff (by positivity) (by exact_mod_cast hK)).1 hmain
  unfold GrowthOK
  rw [← hk]
  exact_mod_cast this

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Clique and degree bounds that grow with `K`.** Let `GrowthOK (r K) (C K) K` hold for every
large `K`, let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that,
for infinitely many `K`, every final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting
of the live sites of total at least `ε_K m` that puts more than an `η_K`-fraction of it on the sites
failing the local Reed condition, and more than an `η_K`-fraction on the sites with more than
`C_K K` neighbours or a clique of more than `r_K` neighbours. Then some set `X` of live sites
carries at most `η_K` of the weight, and the graph without `X` is `(b (2 - b), a_K)`-tight,
`b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_clique_growth {r C₀ : ℕ → ℕ}
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) (C₀ K) K) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K * ∑ v ∈ P.live, w v < ∑ v ∈ cliqueSites (r K) (C₀ K) K P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_occupancy hε ha hη hlim halim hηlim
    ((h.and_eventually (hrC.and (halim.eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hG, haK⟩ := hK
  have haK' : (1 / 2 : ℚ) < a K := by
    have : (((1 / 2 : ℚ)) : ℝ) < a K := by push_cast; exact haK
    exact_mod_cast this
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB h1 h2
  exact hM C hC hcard P hP w hw0 hw1 hwB h1
    (h2.trans_le (sum_le_sum_of_subset_of_nonneg
      (occupancyExcess_subset_of_growthOK P.graph P.live hG haK'.le) fun v _ _ => hw0 v))

/-- **Cliques of size `log K / log log K`.** `limsup_le_of_deletion_clique_growth` for a fixed `C`
and `r_K = ⌊log K / ((64 C + 4) log log K)⌋`. The hypothesis is open. -/
theorem limsup_le_of_deletion_clique_log (C₀ : ℕ) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ cliqueSites ⌊Real.log K / ((64 * C₀ + 4) * Real.log (Real.log K))⌋₊ C₀ K
            P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 :=
  limsup_le_of_deletion_clique_growth (C₀ := fun _ => C₀) (eventually_growthOK_log C₀)
    hε ha hη hlim halim hηlim h

end ErdosSwarm.Erdos530Marginal
