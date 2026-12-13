import ErdosSwarm.Erdos1084Line
import FormalConjectures.ErdosProblems.«1085»

/-!
# Erdős Problem 1085: Lenz's lower bound for `d ≥ 4`

FC's `Erdos1085.f d n` is the largest number of unit-distance pairs among `n` points of `ℝ^d`.
FC's `erdos_1085.variants.lower_d4_lenz` says that for `d ≥ 4`, with `p = ⌊d/2⌋`,
`f_d(n) ≥ (p - 1)/(2p) · n² - C` for some constant `C`. We prove it with `C = p/2`.

* Lenz's construction (`pt`): point `k < n` lies on circle `k % p`, which has radius `1/√2` in the
  coordinate plane `(e_{2r}, e_{2r+1})`, at angle `k/(n+1) ∈ [0, 1)`.
* Points on different circles are orthogonal vectors of squared norm `1/2`, so they are exactly
  `1` apart (`dist_pt_of_mod_ne`). Points on the same circle differ in their first coordinate,
  because `cos` is injective on `[0, π]` (`pt_injOn`).
* The pairs `k < k' < n` with `k % p ≠ k' % p` (`pairs p n`) give distinct unit pairs. There are
  exactly `((p - 1)n² - r(p - r))/(2p)` of them, where `r = n % p` (`card_pairs`, by induction
  using `#{k < n | k ≡ n} = n / p`). Since `r(p - r) ≤ p²`, this is at least
  `(p - 1)/(2p) · n² - p/2`.
-/

namespace ErdosSwarm.Erdos1085

open Finset Real
open scoped EuclideanGeometry

-- The points.

/-- The point with coordinate `u` at index `a`, `v` at index `a + 1`, and `0` elsewhere. -/
noncomputable def vec (d a : ℕ) (u v : ℝ) : ℝ^d :=
  WithLp.toLp 2 fun i : Fin d => if (i : ℕ) = a then u else if (i : ℕ) = a + 1 then v else 0

theorem sum_ite_val {d a : ℕ} (ha : a < d) (c : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) = a then c else 0) = c := by
  have : ∀ i : Fin d, ((i : ℕ) = a ↔ i = ⟨a, ha⟩) := fun i => by simp [Fin.ext_iff]
  simp_rw [this]
  simp

/-- Two such points with index pairs `{a, a + 1}` and `{b, b + 1}` that are disjoint. -/
theorem dist_vec_sq {d a b : ℕ} (ha : a + 1 < d) (hb : b + 1 < d) (hab : a + 1 < b ∨ b + 1 < a)
    (u v u' v' : ℝ) :
    dist (vec d a u v) (vec d b u' v') ^ 2 = u ^ 2 + v ^ 2 + (u' ^ 2 + v' ^ 2) := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h : ∀ i : Fin d, dist ((vec d a u v) i) ((vec d b u' v') i) ^ 2 =
      (if (i : ℕ) = a then u ^ 2 else 0) + (if (i : ℕ) = a + 1 then v ^ 2 else 0) +
      ((if (i : ℕ) = b then u' ^ 2 else 0) + (if (i : ℕ) = b + 1 then v' ^ 2 else 0)) := by
    intro i
    rw [Real.dist_eq, sq_abs]
    simp only [vec, PiLp.toLp_apply]
    split_ifs <;> first | omega | ring
  simp_rw [h, Finset.sum_add_distrib, sum_ite_val (by omega : a < d), sum_ite_val ha,
    sum_ite_val (by omega : b < d), sum_ite_val hb]

/-- The first coordinate of `vec d a u v`. -/
theorem vec_apply_self {d a : ℕ} (ha : a < d) (u v : ℝ) : (vec d a u v) ⟨a, ha⟩ = u := by
  simp [vec]

/-- The radius `1/√2`. -/
noncomputable def c : ℝ := √(1 / 2)

theorem c_sq : c ^ 2 = 1 / 2 := sq_sqrt (by norm_num)

/-- The angle of point `k` when there are `n` points. -/
noncomputable def θ (n k : ℕ) : ℝ := k / (n + 1)

/-- Lenz's point `k`: on circle `k % p`, at angle `k / (n + 1)`. -/
noncomputable def pt (d p n k : ℕ) : ℝ^d :=
  vec d (2 * (k % p)) (c * cos (θ n k)) (c * sin (θ n k))

theorem sq_add_sq (n k : ℕ) : (c * cos (θ n k)) ^ 2 + (c * sin (θ n k)) ^ 2 = 1 / 2 := by
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, c_sq, mul_one]

/-- Points on different circles are exactly `1` apart. -/
theorem dist_pt_of_mod_ne {d p n k k' : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) (h : k % p ≠ k' % p) :
    dist (pt d p n k) (pt d p n k') = 1 := by
  have hk := Nat.mod_lt k hp
  have hk' := Nat.mod_lt k' hp
  have h2 := dist_vec_sq (d := d) (a := 2 * (k % p)) (b := 2 * (k' % p)) (by omega) (by omega)
    (by omega) (c * cos (θ n k)) (c * sin (θ n k)) (c * cos (θ n k')) (c * sin (θ n k'))
  rw [sq_add_sq, sq_add_sq] at h2
  unfold pt
  have h0 := dist_nonneg (x := vec d (2 * (k % p)) (c * cos (θ n k)) (c * sin (θ n k)))
    (y := vec d (2 * (k' % p)) (c * cos (θ n k')) (c * sin (θ n k')))
  nlinarith

theorem θ_mem {n k : ℕ} (hk : k < n) : θ n k ∈ Set.Icc 0 π := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk' : (k : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_lt hk
  refine ⟨div_nonneg (Nat.cast_nonneg k) hn.le, ?_⟩
  rw [θ, div_le_iff₀ hn]
  nlinarith [pi_gt_three]

/-- Lenz's points `0, …, n - 1` are distinct. -/
theorem pt_injOn {d p n : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) :
    Set.InjOn (pt d p n) (range n : Set ℕ) := by
  intro k hk k' hk' h
  rw [mem_coe, mem_range] at hk hk'
  by_cases hm : k % p = k' % p
  · have hlt : 2 * (k % p) < d := by have := Nat.mod_lt k hp; omega
    have h1 := congrArg (fun x : ℝ^d => x ⟨2 * (k % p), hlt⟩) h
    simp only [pt] at h1
    rw [vec_apply_self hlt] at h1
    simp_rw [hm] at h1
    rw [vec_apply_self (by rw [← hm]; exact hlt)] at h1
    have hcos : cos (θ n k) = cos (θ n k') := by
      have hc : c ≠ 0 := by rw [c]; positivity
      exact mul_left_cancel₀ hc h1
    have hθ := injOn_cos (θ_mem hk) (θ_mem hk') hcos
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [θ, θ, div_left_inj' hn] at hθ
    exact_mod_cast hθ
  · have := dist_pt_of_mod_ne (n := n) hp hd hm
    rw [h, dist_self] at this
    exact absurd this zero_ne_one

-- Counting the pairs.

/-- The pairs `k < k' < n` with `k % p ≠ k' % p`. -/
def pairs (p : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | n + 1 => pairs p n ∪ ({k ∈ range n | k % p ≠ n % p}).image fun k => (k, n)

theorem mem_pairs {p n : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs p n) :
    x.1 < x.2 ∧ x.2 < n ∧ x.1 % p ≠ x.2 % p := by
  induction n with
  | zero => simp [pairs] at hx
  | succ n ih =>
    rw [pairs, mem_union] at hx
    rcases hx with hx | hx
    · have := ih hx
      exact ⟨this.1, by omega, this.2.2⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      rw [mem_filter, mem_range] at hk
      exact ⟨hk.1, by omega, hk.2⟩

theorem card_filter_mod_ne {p : ℕ} (hp : 0 < p) (n : ℕ) :
    #({k ∈ range n | k % p ≠ n % p}) = n - n / p := by
  have h1 := Finset.card_filter_add_card_filter_not (s := range n) (fun k => k ≡ n [MOD p])
  have h2 : #({k ∈ range n | k ≡ n [MOD p]}) = n / p := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (b := n) hp]
    simp
  have h3 : #({k ∈ range n | k % p ≠ n % p}) = #({k ∈ range n | ¬k ≡ n [MOD p]}) := rfl
  rw [card_range, h2] at h1
  omega

theorem card_pairs_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    #(pairs p (n + 1)) = #(pairs p n) + (n - n / p) := by
  rw [pairs, card_union_of_disjoint, card_image_of_injective _ fun a b h => congrArg Prod.fst h,
    card_filter_mod_ne hp]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx'
  have := (mem_pairs hx).2.1
  omega

/-- The exact count: `2p · #pairs + r(p - r) = (p - 1)n²` with `r = n % p`. -/
theorem card_pairs {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2 * p * #(pairs p n) : ℤ) + (n % p : ℕ) * ((p : ℤ) - (n % p : ℕ)) = ((p : ℤ) - 1) * n ^ 2 := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [card_pairs_succ hp, Nat.cast_add, Nat.cast_sub (Nat.div_le_self n p)]
    have hn := Nat.div_add_mod n p
    have hr := Nat.mod_lt n hp
    rcases Nat.lt_or_ge (n % p + 1) p with h | h
    · have hm : (n + 1) % p = n % p + 1 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt h]
      rw [hm]
      generalize n % p = r at *
      generalize n / p = q at *
      subst hn
      push_cast at ih ⊢
      linear_combination ih
    · have he : n % p + 1 = p := by omega
      have hm : (n + 1) % p = 0 := by
        have h1 : n + 1 = p * (n / p + 1) := by rw [mul_add, mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      rw [hm]
      generalize n % p = r at *
      generalize n / p = q at *
      subst hn
      subst he
      push_cast at ih ⊢
      linear_combination ih

-- The lower bound.

/-- Lenz's `n` points in `ℝ^d`. -/
noncomputable def lenz (d p n : ℕ) : Finset (ℝ^d) := (range n).image (pt d p n)

theorem card_lenz {d p n : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) : #(lenz d p n) = n := by
  rw [lenz, card_image_of_injOn (pt_injOn hp hd), card_range]

theorem card_pairs_le_unitDistNum {d p n : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) :
    #(pairs p n) ≤ unitDistNum (lenz d p n) := by
  classical
  unfold unitDistNum
  refine card_le_card_of_injOn (fun x => s(pt d p n x.1, pt d p n x.2)) (fun x hx => ?_)
    (fun x hx y hy h => ?_)
  · have hx' := mem_pairs (mem_coe.1 hx)
    rw [mem_coe, mem_filter, Finset.mk_mem_sym2_iff]
    refine ⟨⟨mem_image_of_mem _ (mem_range.2 (by omega)),
      mem_image_of_mem _ (mem_range.2 hx'.2.1)⟩, ?_⟩
    rw [ErdosSwarm.Erdos1084.dist_out_mk]
    exact dist_pt_of_mod_ne hp hd hx'.2.2
  · have hx' := mem_pairs (mem_coe.1 hx)
    have hy' := mem_pairs (mem_coe.1 hy)
    have hinj := pt_injOn (n := n) hp hd
    have m : ∀ {k}, k < n → k ∈ (range n : Set ℕ) := fun hk => mem_coe.2 (mem_range.2 hk)
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hinj (m (by omega)) (m (by omega)) h1)
        (hinj (m hx'.2.1) (m hy'.2.1) h2)
    · have e1 := hinj (m (by omega)) (m hy'.2.1) h1
      have e2 := hinj (m hx'.2.1) (m (by omega)) h2
      omega

/-- `f d n` is at least the number of unit pairs of any `n` points. -/
theorem unitDistNum_le_f {d n : ℕ} (s : Finset (ℝ^d)) (hs : #s = n) :
    unitDistNum s ≤ _root_.Erdos1085.f d n := by
  unfold _root_.Erdos1085.f
  refine le_ciSup_of_le ⟨n.choose 2, ?_⟩ s ?_
  · rintro _ ⟨t, rfl⟩
    refine ciSup_le' fun ht => ?_
    rw [← ht]
    exact unitDistNum_le_choose_two t
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove hs le_rfl

/-- **Lenz**: for `d ≥ 4` and `p = ⌊d/2⌋`, `f_d(n) ≥ (p - 1)/(2p) · n² - p/2`. -/
theorem lenz_lower {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    ((d / 2 - 1 : ℕ) : ℝ) / (2 * ((d / 2 : ℕ) : ℝ)) * n ^ 2 - ((d / 2 : ℕ) : ℝ) / 2 ≤
      _root_.Erdos1085.f d n := by
  set p := d / 2 with hpdef
  have hp2 : 2 ≤ p := by omega
  have hp : 0 < p := by omega
  have hdp : 2 * p ≤ d := by omega
  have hle : (#(pairs p n) : ℝ) ≤ _root_.Erdos1085.f d n := by
    exact_mod_cast (card_pairs_le_unitDistNum (d := d) hp hdp).trans
      (unitDistNum_le_f _ (card_lenz hp hdp))
  have hc := card_pairs hp n
  have hr := Nat.mod_lt n hp
  generalize n % p = r at hc hr
  have hcR := congrArg (Int.cast : ℤ → ℝ) hc
  push_cast at hcR
  have hrp : (r : ℝ) * ((p : ℝ) - r) ≤ (p : ℝ) ^ 2 := by
    have h1 : (r : ℝ) ≤ p := by exact_mod_cast hr.le
    have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have key : ((p : ℝ) - 1) / (2 * p) * n ^ 2 - (p : ℝ) / 2 ≤ #(pairs p n) := by
    rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- FC's `erdos_1085.variants.lower_d4_lenz`, with `C = ⌊d/2⌋/2`. -/
theorem lower_d4_lenz {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, ↑(d / 2 - 1) / (2 * ↑(d / 2)) * n ^ 2 - C ≤ _root_.Erdos1085.f d n :=
  ⟨((d / 2 : ℕ) : ℝ) / 2, lenz_lower hd⟩

end ErdosSwarm.Erdos1085
