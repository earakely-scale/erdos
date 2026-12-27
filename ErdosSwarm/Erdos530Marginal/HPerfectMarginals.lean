import ErdosSwarm.Erdos530Marginal.SquaredMarginals
import ErdosSwarm.Erdos530Marginal.ThresholdBound
import ErdosSwarm.Erdos530HPerfect

/-!
# Erdős #530 P9eg: marginals on h-perfect graphs have the clique value, given odd cycles

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/CONDITIONAL.md`, facts (H) and (R).
Let `sel` be a selection rule on `U` at retention `b`, with marginals `p_v = marg U b sel v`, and
let `c = b / (2 - b)`.

* `sum_sq_marg_clique`: `∑_{v ∈ K} p_v² ≤ c` for every clique `K ⊆ U`. At most one vertex of a
  subset `A ⊆ K` is selected, and only if `A` meets the retained set, so
  `∑_{v ∈ A} p_v ≤ 1 - (1 - b)^|A|`; `sum_sq_le_of_subset_sums` turns these bounds into the claim.
* `sum_sq_marg_hPerfect`: if `b = 1/K` with `K ≥ 2`, `G[Y]` is h-perfect and `OddCycleValue b`
  holds, then `∑_{v ∈ Y} w_v p_v² ≤ c α_w(G[Y])` for all weights `w : ℕ → ℕ`. A rule on `U` is an
  average of rules on the cycle (`bern_union`), and Jensen's inequality (`sq_bern_le`) moves the
  cycle bound to `U`. So `p² / c` satisfies all the rows of `InHStab`, hence lies in `stab`.

**Assumed, not Lean-checked:** `OddCycleValue b`, the bound `∑ p_v² ≤ c k` for every rule on the
cycle of length `2k + 1 ≥ 5`. It is an explicit hypothesis of `sum_sq_marg_hPerfect`. No bound for
Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Finset ErdosSwarm.Erdos530HPerfect
open scoped Classical

/-- Every rule on every odd cycle of length `2k + 1 ≥ 5` satisfies `∑ p_v² ≤ k b / (2 - b)`. -/
def OddCycleValue (b : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ sel : Finset ℕ → Finset ℕ,
    Selection ((SimpleGraph.cycleGraph (2 * k + 1)).map Fin.valEmbedding)
        (range (2 * k + 1)) sel →
      ∑ v ∈ range (2 * k + 1), marg (range (2 * k + 1)) b sel v ^ 2 ≤ b / (2 - b) * k

/-! ### Bernoulli sums -/

lemma bern_insert {T : Finset ℕ} {v : ℕ} (hv : v ∉ T) (b : ℝ) (f : Finset ℕ → ℝ) :
    bern (insert v T) b f = (1 - b) * bern T b f + b * bern T b fun S => f (insert v S) := by
  unfold bern
  rw [sum_powerset_insert hv, card_insert_of_notMem hv, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun S hS => ?_
  · have := card_le_card (mem_powerset.1 hS)
    rw [Nat.sub_add_comm this, pow_succ]
    ring
  · rw [card_insert_of_notMem fun h => hv (mem_powerset.1 hS h), Nat.add_sub_add_right, pow_succ]
    ring

/-- Retention on a disjoint union is independent retention on the two parts. -/
lemma bern_union {C T : Finset ℕ} (h : Disjoint C T) (b : ℝ) (f : Finset ℕ → ℝ) :
    bern (C ∪ T) b f = bern T b fun R => bern C b fun S => f (S ∪ R) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [bern]
  | insert v T hv ih =>
    rw [disjoint_insert_right] at h
    have hv' : v ∉ C ∪ T := by simp [h.1, hv]
    rw [union_insert, bern_insert hv', bern_insert hv, ih h.2, ih h.2]
    simp only [union_insert]

lemma bern_image {R : Finset ℕ} {u : ℕ → ℕ} (hu : Set.InjOn u R) (b : ℝ) (f : Finset ℕ → ℝ) :
    bern (R.image u) b f = bern R b fun S => f (S.image u) := by
  unfold bern
  rw [powerset_image, sum_image, card_image_of_injOn hu]
  · refine sum_congr rfl fun S hS => ?_
    rw [card_image_of_injOn (hu.mono (coe_subset.2 (mem_powerset.1 hS)))]
  · intro S hS S' hS' e
    rw [mem_coe, mem_powerset] at hS hS'
    have e' : u '' (S : Set ℕ) = u '' (S' : Set ℕ) := by
      rw [← coe_image, ← coe_image]
      exact congrArg _ e
    exact coe_injective ((hu.image_eq_image_iff (coe_subset.2 hS) (coe_subset.2 hS')).1 e')

/-- Jensen's inequality for the square. -/
lemma sq_bern_le (U : Finset ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (f : Finset ℕ → ℝ) :
    bern U b f ^ 2 ≤ bern U b fun S => f S ^ 2 := by
  set m := bern U b f with hm
  have h : 0 ≤ bern U b fun S => (f S - m) ^ 2 :=
    (bern_const U b 0).symm.le.trans (bern_mono U hb0 hb1 fun _ _ => sq_nonneg _)
  have e : (bern U b fun S => (f S - m) ^ 2) =
      (bern U b fun S => f S ^ 2) - 2 * m * bern U b f + bern U b fun _ => m ^ 2 := by
    unfold bern
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, bern_const, ← hm] at h
  linarith

/-! ### Cliques -/

/-- If `∑_A p ≤ 1 - (1 - b)^|A|` for all `A ⊆ s`, then `∑ p² ≤ b / (2 - b)`. The induction adds
the vertices in decreasing order of `p` and keeps the slack of the last row, times `2y`. -/
lemma sum_sq_le_of_subset_sums {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (p : ℕ → ℝ) (s : Finset ℕ)
    (h : ∀ A ⊆ s, ∑ v ∈ A, p v ≤ 1 - (1 - b) ^ A.card) :
    ∀ y, 0 ≤ y → (∀ v ∈ s, y ≤ p v) →
      2 * y * (1 - (1 - b) ^ s.card - ∑ v ∈ s, p v) + ∑ v ∈ s, p v ^ 2 ≤
        b / (2 - b) * (1 - ((1 - b) ^ s.card) ^ 2) := by
  induction s using Finset.induction_on_min_value p with
  | empty => simp
  | insert a s ha hmin ih =>
    intro y hy hys
    have hya := hys a (mem_insert_self a s)
    have h1 := ih (fun A hA => h A (hA.trans (subset_insert a s))) (p a) (hy.trans hya) hmin
    have h2 := h _ Subset.rfl
    rw [card_insert_of_notMem ha, sum_insert ha, pow_succ] at h2 ⊢
    rw [sum_insert ha]
    set r := (1 - b) ^ s.card
    have e : b / (2 - b) * (1 - (r * (1 - b)) ^ 2) = b / (2 - b) * (1 - r ^ 2) + (b * r) ^ 2 := by
      have : (2 - b) ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hya) (sub_nonneg.2 h2), sq_nonneg (b * r - p a)]

/-- A set `A ⊆ U` misses the retained set with probability `(1 - b)^|A|`. -/
lemma bern_disjoint {A U : Finset ℕ} (hA : A ⊆ U) (b : ℝ) :
    bern U b (fun S => if Disjoint S A then 1 else 0) = (1 - b) ^ A.card := by
  conv_lhs => rw [← union_sdiff_of_subset hA]
  rw [bern_union disjoint_sdiff]
  have : ∀ R ∈ (U \ A).powerset,
      bern A b (fun S => if Disjoint (S ∪ R) A then (1 : ℝ) else 0) = (1 - b) ^ A.card := by
    intro R hR
    have hR' : Disjoint R A := disjoint_of_subset_left (mem_powerset.1 hR) sdiff_disjoint
    unfold bern
    rw [sum_eq_single_of_mem ∅ (empty_mem_powerset A)]
    · simp [hR']
    · intro S hS hne
      refine mul_eq_zero_of_right _ (if_neg fun hd => ?_)
      exact hne (disjoint_self_iff_empty S |>.1
        (disjoint_of_subset_right (mem_powerset.1 hS) (disjoint_union_left.1 hd).1))
  exact (bern_congr _ b fun R hR => this R (mem_powerset.2 hR)).trans (bern_const _ _ _)

/-- **The clique row**: `∑_{v ∈ K} p_v² ≤ b / (2 - b)` for a clique `K ⊆ U`. -/
theorem sum_sq_marg_clique {G : SimpleGraph ℕ} {U K : Finset ℕ} (hKU : K ⊆ U)
    (hK : G.IsClique (K : Set ℕ)) {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∑ v ∈ K, marg U b sel v ^ 2 ≤ b / (2 - b) := by
  have hrow : ∀ A ⊆ K, ∑ v ∈ A, marg U b sel v ≤ 1 - (1 - b) ^ A.card := by
    intro A hA
    rw [← bern_disjoint (hA.trans hKU) b]
    unfold marg
    rw [← bern_sum, le_sub_iff_add_le]
    rw [← bern_add]
    refine (bern_mono U hb0.le hb1.le fun S hS => ?_).trans (bern_const U b 1).le
    obtain ⟨hs, hi⟩ := hsel S hS
    rw [sum_boole]
    split_ifs with hd
    · rw [filter_eq_empty_iff.2 fun v hv hv' => disjoint_left.1 hd (hs hv') hv]
      simp
    · have : (A.filter (· ∈ sel S)).card ≤ 1 := by
        refine card_le_one.2 fun a ha c hc => ?_
        rw [mem_filter] at ha hc
        by_contra hac
        exact hi ha.2 hc.2 hac (hK (hA ha.1) (hA hc.1) hac)
      rw [add_zero]
      exact_mod_cast this
  have h := sum_sq_le_of_subset_sums hb0 hb1 _ K hrow 0 le_rfl fun v hv =>
    (marg_mem_Icc hsel hb0.le hb1.le (hKU hv)).1
  have hc : 0 ≤ b / (2 - b) := div_nonneg hb0.le (by linarith)
  nlinarith [mul_nonneg hc (sq_nonneg ((1 - b) ^ K.card))]

/-! ### Odd cycles -/

/-- The odd-cycle bound for a cycle `u 0, …, u (2k)` of `G` inside `U`. -/
lemma sum_sq_marg_cycle {G : SimpleGraph ℕ} {U : Finset ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hodd : OddCycleValue b) {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel)
    {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℕ} (hu : Set.InjOn u (range (2 * k + 1)))
    (huU : ∀ i ∈ range (2 * k + 1), u i ∈ U) (hadj : ∀ i < 2 * k, G.Adj (u i) (u (i + 1)))
    (hlast : G.Adj (u (2 * k)) (u 0)) :
    ∑ i ∈ range (2 * k + 1), marg U b sel (u i) ^ 2 ≤ b / (2 - b) * k := by
  set R := range (2 * k + 1) with hR
  set C := R.image u with hC
  have hCU : C ⊆ U := image_subset_iff.2 huU
  let s : Finset ℕ → Finset ℕ → Finset ℕ := fun T S => R.filter fun i => u i ∈ sel (S.image u ∪ T)
  have hs : ∀ T ⊆ U \ C, Selection ((SimpleGraph.cycleGraph (2 * k + 1)).map Fin.valEmbedding)
      R (s T) := by
    intro T hT S hS
    obtain ⟨h1, h2⟩ := hsel (S.image u ∪ T)
      (union_subset ((image_subset_image hS).trans hCU) (hT.trans sdiff_subset))
    refine ⟨fun i hi => ?_, fun i hi j hj _ hij => ?_⟩
    · obtain ⟨hiR, hi⟩ := mem_filter.1 hi
      rcases mem_union.1 (h1 hi) with h | h
      · obtain ⟨j, hj, e⟩ := mem_image.1 h
        rwa [← hu (hS hj) hiR e]
      · exact absurd (mem_image_of_mem u hiR) (mem_sdiff.1 (hT h)).2
    · have hi' := (mem_filter.1 (mem_coe.1 hi)).2
      have hj' := (mem_filter.1 (mem_coe.1 hj)).2
      have key : ∀ x y : Fin (2 * k + 1), (y - x).val = 1 → G.Adj (u x) (u y) := by
        intro x y h
        rw [Fin.sub_def] at h
        have hx := x.isLt
        have hy := y.isLt
        change (2 * k + 1 - (x : ℕ) + y) % (2 * k + 1) = 1 at h
        rcases lt_or_ge (2 * k + 1 - (x : ℕ) + y) (2 * k + 1) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h
          have e1 : (x : ℕ) = 2 * k := by omega
          have e2 : (y : ℕ) = 0 := by omega
          rw [e1, e2]
          exact hlast
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
          have e : (y : ℕ) = x + 1 := by omega
          rw [e]
          exact hadj _ (by omega)
      rw [SimpleGraph.map_adj] at hij
      obtain ⟨x, y, hxy, rfl, rfl⟩ := hij
      have hG : G.Adj (u x) (u y) := by
        rcases SimpleGraph.cycleGraph_adj'.1 hxy with h | h
        · exact (key y x h).symm
        · exact key x y h
      exact h2 hi' hj' hG.ne hG
  have hm : ∀ i ∈ R, marg U b sel (u i) = bern (U \ C) b fun T => marg R b (s T) i := by
    intro i hi
    unfold marg
    conv_lhs => rw [← union_sdiff_of_subset hCU]
    rw [bern_union disjoint_sdiff]
    refine congrArg _ (funext fun T => ?_)
    rw [hC, bern_image hu]
    simp only [s, mem_filter, hi, true_and]
  calc ∑ i ∈ R, marg U b sel (u i) ^ 2
      ≤ ∑ i ∈ R, bern (U \ C) b fun T => marg R b (s T) i ^ 2 :=
        sum_le_sum fun i hi => by rw [hm i hi]; exact sq_bern_le _ hb0 hb1 _
    _ = bern (U \ C) b fun T => ∑ i ∈ R, marg R b (s T) i ^ 2 := (bern_sum _ _ _ _).symm
    _ ≤ bern (U \ C) b fun _ => b / (2 - b) * k :=
        bern_mono _ hb0 hb1 fun T hT => hodd k hk _ (hs T hT)
    _ = _ := bern_const _ _ _

/-- The tail of a walk's support, listed by position. -/
lemma sum_support_tail {V : Type*} {G : SimpleGraph V} {v w : V} (c : G.Walk v w) (x : V → ℚ) :
    (c.support.tail.map x).sum = ∑ i ∈ range c.length, x (c.getVert (i + 1)) := by
  have e : c.support.tail = (List.range c.length).map fun i => c.getVert (i + 1) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [SimpleGraph.Walk.getVert_eq_support_getElem c (show i + 1 ≤ c.length by simpa using h2)]
  rw [e, List.map_map]
  rfl

/-! ### h-perfect graphs -/

/-- Marginals at a rational retention are rational. -/
lemma exists_rat_marg (U : Finset ℕ) (q : ℚ) (sel : Finset ℕ → Finset ℕ) (v : ℕ) :
    ∃ p : ℚ, (p : ℝ) = marg U q sel v :=
  ⟨∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) * (if v ∈ sel S then 1 else 0), by
    unfold marg bern
    push_cast
    exact sum_congr rfl fun S _ => by split_ifs <;> simp⟩

/-- A linear functional with weights `w` is at most `α_w` on the stable-set polytope. -/
lemma sum_le_alphaW {G : SimpleGraph ℕ} {Y : Finset ℕ} (w : ℕ → ℕ) {x : ↥(Y : Set ℕ) → ℚ}
    (hx : x ∈ stab (G.induce (Y : Set ℕ))) : ∑ v : ↥(Y : Set ℕ), (w v : ℚ) * x v ≤ alphaW G w Y := by
  have key : stab (G.induce (Y : Set ℕ)) ⊆ {y | ∑ v : ↥(Y : Set ℕ), (w v : ℚ) * y v ≤ alphaW G w Y} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨S, hS, rfl⟩
      have h := le_alphaW G w (S := S.toFinset.map (Function.Embedding.subtype _)) (T := Y)
        (fun v hv => by
          obtain ⟨a, _, rfl⟩ := mem_map.1 hv
          exact a.2)
        (by
          intro a ha b hb hab hadj
          obtain ⟨a, ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
          obtain ⟨d, hd', rfl⟩ := mem_map.1 (mem_coe.1 hb)
          exact hS (Set.mem_toFinset.1 ha') (Set.mem_toFinset.1 hd') (fun e => hab (by rw [e])) hadj)
      rw [sum_map] at h
      have h' : ∑ v ∈ S.toFinset, (w v : ℚ) ≤ alphaW G w Y := by exact_mod_cast h
      refine le_of_eq_of_le ?_ h'
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
      have h1 : univ.filter (· ∈ S) = S.toFinset := by ext; simp
      rw [h1, sum_congr rfl fun v hv => by
          rw [Set.indicator_of_mem (Set.mem_toFinset.1 hv), Pi.one_apply, mul_one],
        sum_eq_zero (s := univ.filter (· ∉ S)) fun v hv => by
          rw [Set.indicator_of_notMem (mem_filter.1 hv).2, mul_zero], add_zero]
    · intro y hy z hz s t hs ht hst
      simp only [Set.mem_ofPred_eq] at *
      have e : ∑ v : ↥(Y : Set ℕ), (w v : ℚ) * (s • y + t • z) v =
          s * ∑ v : ↥(Y : Set ℕ), (w v : ℚ) * y v + t * ∑ v : ↥(Y : Set ℕ), (w v : ℚ) * z v := by
        simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun _ _ => by ring
      rw [e]
      calc _ ≤ s * (alphaW G w Y : ℚ) + t * alphaW G w Y :=
            add_le_add (mul_le_mul_of_nonneg_left hy hs) (mul_le_mul_of_nonneg_left hz ht)
        _ = _ := by rw [← add_mul, hst, one_mul]
  exact key hx

/-- **Marginals on h-perfect graphs have the clique value, given the odd-cycle case**:
`∑_{v ∈ Y} w_v p_v² ≤ b / (2 - b) · α_w(G[Y])` at `b = 1/K`, if `G[Y]` is h-perfect. -/
theorem sum_sq_marg_hPerfect {G : SimpleGraph ℕ} {U Y : Finset ℕ} (hYU : Y ⊆ U)
    (hG : HPerfect (G.induce (Y : Set ℕ))) {K : ℕ} (hK : 2 ≤ K)
    (hodd : OddCycleValue (1 / (K : ℝ))) {sel : Finset ℕ → Finset ℕ}
    (hsel : Selection G U sel) (w : ℕ → ℕ) :
    ∑ v ∈ Y, (w v : ℝ) * marg U (1 / (K : ℝ)) sel v ^ 2 ≤
      (1 / (K : ℝ)) / (2 - 1 / (K : ℝ)) * alphaW G w Y := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set b : ℝ := 1 / (K : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by
    rw [hb, div_lt_one (by linarith)]
    linarith
  have hbq : ((1 / (K : ℚ) : ℚ) : ℝ) = b := by rw [hb]; push_cast; rfl
  set c : ℝ := b / (2 - b) with hc
  have hc0 : 0 < c := div_pos hb0 (by linarith)
  have hcq : ((1 / (K : ℚ) / (2 - 1 / (K : ℚ)) : ℚ) : ℝ) = c := by
    rw [hc, ← hbq]
    push_cast
    rfl
  set cq : ℚ := 1 / (K : ℚ) / (2 - 1 / (K : ℚ))
  have hp : ∀ v, ∃ p : ℚ, (p : ℝ) = marg U b sel v := fun v => by
    rw [← hbq]
    exact exists_rat_marg U _ sel v
  choose p hp using hp
  have hcq0 : 0 < cq := by exact_mod_cast hcq ▸ hc0
  -- the point `p² / c`
  have hx : InHStab (G.induce (Y : Set ℕ)) fun v => p v ^ 2 / cq := by
    refine ⟨fun v => by positivity, fun A hA => ?_, fun v d hd ho => ?_⟩
    · rw [← sum_div, div_le_one hcq0, ← Rat.cast_le (K := ℝ), hcq]
      push_cast
      simp only [hp]
      have := sum_sq_marg_clique (K := A.map (Function.Embedding.subtype _)) (b := b)
        (fun v hv => by
          obtain ⟨a, _, rfl⟩ := mem_map.1 hv
          exact hYU a.2)
        (by
          intro a ha b hb hab
          obtain ⟨a, ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
          obtain ⟨d, hd', rfl⟩ := mem_map.1 (mem_coe.1 hb)
          exact hA ha' hd' fun e => hab (by rw [e])) hsel hb0 hb1
      rwa [sum_map] at this
    · obtain ⟨k, hk⟩ := ho
      have h3 := hd.three_le_length
      let u : ℕ → ℕ := fun i => (d.getVert (i + 1) : ℕ)
      have huU : ∀ i ∈ range (2 * k + 1), u i ∈ U := fun i _ => hYU (d.getVert (i + 1)).2
      have hadj : ∀ i < 2 * k, G.Adj (u i) (u (i + 1)) := fun i hi =>
        d.adj_getVert_succ (i := i + 1) (by omega)
      have hlast : G.Adj (u (2 * k)) (u 0) := by
        have h := d.adj_getVert_succ (i := 0) (by omega)
        have e : d.getVert (2 * k + 1) = d.getVert 0 := by
          rw [← hk, d.getVert_length, d.getVert_zero]
        change G.Adj (d.getVert (2 * k + 1) : ℕ) (d.getVert (0 + 1) : ℕ)
        rw [e]
        exact h
      have hu : Set.InjOn u (range (2 * k + 1)) := by
        intro i hi j hj e
        rw [mem_coe, mem_range] at hi hj
        have := hd.getVert_injOn (x₁ := i + 1) (x₂ := j + 1) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ (Subtype.ext e)
        omega
      have hmain : ∑ i ∈ range (2 * k + 1), marg U b sel (u i) ^ 2 ≤ c * k := by
        rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
        · have hcl : G.IsClique (((range (2 * 1 + 1)).image u : Finset ℕ) : Set ℕ) := by
            have h01 := hadj 0 (by omega)
            have h12 := hadj 1 (by omega)
            intro a ha b hb hab
            obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 ha)
            obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hb)
            rw [mem_range] at hi hj
            interval_cases i <;> interval_cases j <;>
              first
              | exact absurd rfl hab
              | exact h01
              | exact h01.symm
              | exact h12
              | exact h12.symm
              | exact hlast
              | exact hlast.symm
          have := sum_sq_marg_clique (image_subset_iff.2 huU) hcl hsel hb0 hb1
          rw [sum_image hu] at this
          simpa using this
        · exact sum_sq_marg_cycle hb0.le hb1.le hodd hsel hk2 hu huU hadj hlast
      rw [sum_support_tail, hk, ← sum_div, div_le_iff₀ hcq0, ← Rat.cast_le (K := ℝ)]
      push_cast
      rw [hcq]
      simp only [hp]
      calc _ ≤ c * k := hmain
        _ = _ := by ring
  have h := sum_le_alphaW w (hG _ hx)
  have h' : (∑ v : ↥(Y : Set ℕ), (w v : ℝ) * (marg U b sel v ^ 2 / c)) ≤ alphaW G w Y := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    simp only [hp, hcq] at this
    exact this
  rw [sum_subtype Y (p := (· ∈ (Y : Set ℕ))) (fun _ => Iff.rfl)]
  have e : ∑ v : ↥(Y : Set ℕ), (w v : ℝ) * marg U b sel v ^ 2 =
      c * ∑ v : ↥(Y : Set ℕ), (w v : ℝ) * (marg U b sel v ^ 2 / c) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    field_simp
  exact e.trans_le (mul_le_mul_of_nonneg_left h' hc0.le)

end ErdosSwarm.Erdos530Marginal
