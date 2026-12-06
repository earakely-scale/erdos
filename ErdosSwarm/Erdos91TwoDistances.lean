import ErdosSwarm.Erdos91Four

/-!
# Six points in the plane determine at least three distances

Fix an equilateral triangle in a planar two-distance set. Its three squared distances to a
fourth point obey a Gram determinant identity. Polarizing at the midpoint of two further
points determines their mutual distance from those two triples. This gives at most one
point outside the triangle. The two-color triangle argument on six vertices then gives
the lower bound used in the six- and seven-point cases of Erdős #91.

At five points the same argument shows that each point sees each distance exactly twice.
-/

namespace ErdosSwarm.Erdos91

open EuclideanGeometry

private def spread (x y z : ℝ) : ℝ := (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2

/-- Squared distances to the vertices of an equilateral triangle with squared side `s`. -/
private lemma equilateral_spread {a b c : ℝ²} {s : ℝ} (hs : 0 < s)
    (hab : dist a b ^ 2 = s) (hac : dist a c ^ 2 = s) (hbc : dist b c ^ 2 = s)
    (p : ℝ²) :
    spread (dist a p ^ 2) (dist b p ^ 2) (dist c p ^ 2) =
      2 * s * (dist a p ^ 2 + dist b p ^ 2 + dist c p ^ 2 - s) := by
  simp only [dist_sq_eq] at hab hac hbc ⊢
  set x := (a 0 - p 0) ^ 2 + (a 1 - p 1) ^ 2 with hx
  set y := (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 with hy
  set z := (c 0 - p 0) ^ 2 + (c 1 - p 1) ^ 2 with hz
  have h := gram_eq_zero (b 0 - a 0) (b 1 - a 1) (c 0 - a 0) (c 1 - a 1)
    (p 0 - a 0) (p 1 - a 1) s s x (s / 2) ((s + x - z) / 2) ((s + x - y) / 2)
    (by linear_combination -hab) (by linear_combination -hac) (by rw [hx]; ring)
    (by linear_combination (-hab - hac + hbc) / 2)
    (by linear_combination (-hac + hx - hz) / 2)
    (by linear_combination (-hab + hx - hy) / 2)
  apply mul_left_cancel₀ (ne_of_gt hs)
  unfold spread
  linear_combination -8 * h

/-- Polarization of the equilateral identity recovers the distance between two points. -/
private lemma equilateral_spread_sub {a b c : ℝ²} {s : ℝ} (hs : 0 < s)
    (hab : dist a b ^ 2 = s) (hac : dist a c ^ 2 = s) (hbc : dist b c ^ 2 = s)
    (p q : ℝ²) :
    spread (dist a p ^ 2 - dist a q ^ 2) (dist b p ^ 2 - dist b q ^ 2)
      (dist c p ^ 2 - dist c q ^ 2) = 6 * s * dist p q ^ 2 := by
  let m : ℝ² := !₂[(p 0 + q 0) / 2, (p 1 + q 1) / 2]
  have hm (v : ℝ²) :
      dist v m ^ 2 = (dist v p ^ 2 + dist v q ^ 2) / 2 - dist p q ^ 2 / 4 := by
    simp only [dist_sq_eq, m, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hp := equilateral_spread hs hab hac hbc p
  have hq := equilateral_spread hs hab hac hbc q
  have hmid := equilateral_spread hs hab hac hbc m
  simp only [hm] at hmid
  unfold spread at hp hq hmid ⊢
  linear_combination 2 * hp + 2 * hq - 4 * hmid

/- A profile records which of the three squared distances equals the second value `t`.
Its weight is the number of such vertices. -/
private abbrev Profile := Bool × Bool × Bool

private def weight (p : Profile) : ℕ := p.1.toNat + p.2.1.toNat + p.2.2.toNat

private def value (s t : ℝ) (b : Bool) : ℝ := if b then t else s

private def Valid (s t : ℝ) (p : Profile) : Prop :=
  spread (value s t p.1) (value s t p.2.1) (value s t p.2.2) =
    2 * s * (value s t p.1 + value s t p.2.1 + value s t p.2.2 - s)

private lemma weight_equation {s t : ℝ} {p : Profile} (h : Valid s t p) :
    (weight p : ℝ) * (3 - weight p) * (t - s) ^ 2 =
      2 * s * (2 * s + weight p * (t - s)) := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;>
    simp only [Valid, spread, value, weight, Bool.toNat_false, Bool.toNat_true,
      Bool.false_eq_true, if_false, if_true, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h ⊢ <;>
    linear_combination h

/-- If one, two, or three entries have squared distance `t`, the ratio `t/s` is
respectively `3`, a root of `x² - 4x + 1`, or `1/3`. -/
private lemma profile_cases {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {p : Profile}
    (h : Valid s t p) :
    (weight p = 1 ∧ t = 3 * s) ∨
    (weight p = 2 ∧ (t - s) ^ 2 = 2 * s * t) ∨
    (weight p = 3 ∧ 3 * t = s) := by
  have hw := weight_equation h
  have hw3 : ∀ p : Profile, weight p ≤ 3 := by decide
  have hb := hw3 p
  generalize he : weight p = n at *
  interval_cases n
  · norm_num at hw
    nlinarith [sq_pos_of_pos hs]
  · left
    refine ⟨rfl, ?_⟩
    norm_num at hw
    have hprod : t * (t - 3 * s) = 0 := by linear_combination hw / 2
    linarith [(mul_eq_zero.mp hprod).resolve_left ht.ne']
  · right; left
    refine ⟨rfl, ?_⟩
    norm_num at hw
    linear_combination hw / 2
  · right; right
    refine ⟨rfl, ?_⟩
    norm_num at hw
    linarith [hw.resolve_left hs.ne']

private lemma same_weight {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {p q : Profile} (hp : Valid s t p) (hq : Valid s t q) : weight p = weight q := by
  rcases profile_cases hs ht hp with ⟨hp, h₁⟩ | ⟨hp, h₁⟩ | ⟨hp, h₁⟩ <;>
    rcases profile_cases hs ht hq with ⟨hq, h₂⟩ | ⟨hq, h₂⟩ | ⟨hq, h₂⟩ <;>
    first
    | exact hp.trans hq.symm
    | (subst t; nlinarith [sq_pos_of_pos hs])
    | (have hst : s = 3 * t := by linarith
       subst s
       nlinarith [sq_pos_of_pos ht])

/- Distinct binary triples of equal weight differ at two vertices with opposite signs.
Their difference profile therefore has entries `t - s`, `s - t`, and zero. -/
private lemma spread_of_different_profiles {p q : Profile} (hw : weight p = weight q)
    (hne : p ≠ q) (s t : ℝ) :
    spread (value s t p.1 - value s t q.1) (value s t p.2.1 - value s t q.2.1)
      (value s t p.2.2 - value s t q.2.2) = 6 * (t - s) ^ 2 := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [weight, value, spread, Bool.toNat] at hw hne ⊢ <;> ring

private lemma incompatible_profiles {s t d : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : 0 < d)
    (hchoice : d = s ∨ d = t) {p q : Profile} (hp : Valid s t p) (hq : Valid s t q)
    (hpair : spread (value s t p.1 - value s t q.1) (value s t p.2.1 - value s t q.2.1)
      (value s t p.2.2 - value s t q.2.2) = 6 * s * d) : False := by
  by_cases heq : p = q
  · subst q
    simp [spread, hs.ne', hd.ne'] at hpair
  have hw := same_weight hs ht hp hq
  rw [spread_of_different_profiles hw heq] at hpair
  rcases profile_cases hs ht hp with ⟨_, h₁⟩ | ⟨_, h₂⟩ | ⟨hp3, _⟩
  · subst t
    rcases hchoice with rfl | rfl <;> nlinarith [sq_pos_of_pos hs]
  · have hd' : d = 2 * t := by
      apply mul_left_cancel₀ hs.ne'
      linear_combination -hpair / 6 + h₂
    rcases hchoice with h | h
    · have hst : s = 2 * t := h.symm.trans hd'
      rw [hst] at h₂
      nlinarith [sq_pos_of_pos ht]
    · linarith
  · have unique : ∀ p q : Profile, weight p = 3 → weight q = 3 → p = q := by decide
    exact heq (unique p q hp3 (hw ▸ hp3))

private lemma two_values {D : Finset ℝ} {s : ℝ} (hs : s ∈ D) (hD : D.card ≤ 2) :
    ∃ t ∈ D, ∀ d ∈ D, d = s ∨ d = t := by
  classical
  have hw : (D.erase s).card ≤ 1 := by rw [Finset.card_erase_of_mem hs]; omega
  by_cases h : (D.erase s).Nonempty
  · obtain ⟨t, ht⟩ := h
    refine ⟨t, Finset.mem_of_mem_erase ht, fun d hd => ?_⟩
    by_cases hds : d = s
    · exact Or.inl hds
    · exact Or.inr (Finset.card_le_one.mp hw d (Finset.mem_erase.mpr ⟨hds, hd⟩) t ht)
  · refine ⟨s, hs, fun d hd => Or.inl ?_⟩
    by_contra hds
    exact h ⟨d, Finset.mem_erase.mpr ⟨hds, hd⟩⟩

private lemma pos_of_mem_distanceSet {A : Finset ℝ²} {d : ℝ} (hd : d ∈ distanceSet A) :
    0 < d := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2

/-- A planar set with at most two distances contains at most one additional point
outside a nondegenerate equilateral triangle. The rhombus of two equilateral triangles
sharing an edge attains the bound. -/
theorem card_le_four_of_equilateral {A : Finset ℝ²} (hD : distinctDistances A ≤ 2)
    {a b c : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b)
    (hac : dist a c = dist a b) (hbc : dist b c = dist a b) : A.card ≤ 4 := by
  classical
  obtain ⟨u, hu, hall⟩ := two_values (dist_mem_distanceSet ha hb hab) hD
  let s := dist a b ^ 2
  let t := u ^ 2
  have hs : 0 < s := sq_pos_of_pos (dist_pos.mpr hab)
  have ht : 0 < t := sq_pos_of_pos (pos_of_mem_distanceSet hu)
  have hac' : dist a c ^ 2 = s := congrArg (· ^ 2) hac
  have hbc' : dist b c ^ 2 = s := congrArg (· ^ 2) hbc
  have choices {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
      dist x y ^ 2 = s ∨ dist x y ^ 2 = t :=
    (hall _ (dist_mem_distanceSet hx hy hxy)).imp (congrArg (· ^ 2)) (congrArg (· ^ 2))
  have bitChoice {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
      ∃ i : Bool, dist x y ^ 2 = value s t i := by
    rcases choices hx hy hxy with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let triangle : Finset ℝ² := {a, b, c}
  have profile (x : ℝ²) (hx : x ∈ A \ triangle) :
      ∃ p : Profile, dist a x ^ 2 = value s t p.1 ∧ dist b x ^ 2 = value s t p.2.1 ∧
        dist c x ^ 2 = value s t p.2.2 ∧ Valid s t p := by
    obtain ⟨hxA, hx'⟩ := Finset.mem_sdiff.mp hx
    have hn : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [triangle] using hx'
    obtain ⟨i, hi⟩ := bitChoice ha hxA hn.1.symm
    obtain ⟨j, hj⟩ := bitChoice hb hxA hn.2.1.symm
    obtain ⟨k, hk⟩ := bitChoice hc hxA hn.2.2.symm
    exact ⟨⟨i, j, k⟩, hi, hj, hk, by
      simpa only [Valid, ← hi, ← hj, ← hk] using equilateral_spread hs rfl hac' hbc' x⟩
  have hout : (A \ triangle).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    by_contra hxy
    obtain ⟨p, hap, hbp, hcp, hp⟩ := profile x hx
    obtain ⟨q, haq, hbq, hcq, hq⟩ := profile y hy
    apply incompatible_profiles hs ht (sq_pos_of_pos (dist_pos.mpr hxy))
      (choices (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy) hp hq
    simpa only [← hap, ← haq, ← hbp, ← hbq, ← hcp, ← hcq] using
      equilateral_spread_sub hs rfl hac' hbc' x y
  have htri : triangle.card ≤ 3 := Finset.card_le_three
  have := Finset.card_le_card_sdiff_add_card (s := A) (t := triangle)
  omega

/-- The four-point rhombus has two distances and contains a unit equilateral triangle.
It attains the bound in `card_le_four_of_equilateral`. -/
theorem rhombus_attains_equilateral_bound :
    rhombus.card = 4 ∧ distinctDistances rhombus = 2 ∧
      ∃ a ∈ rhombus, ∃ b ∈ rhombus, ∃ c ∈ rhombus,
        dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 := by
  let a : ℝ² := !₂[0, 0]
  let b : ℝ² := !₂[1, 0]
  let c : ℝ² := !₂[1 / 2, Real.sqrt 3 / 2]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have unit {p q : ℝ²} (h : dist p q ^ 2 = 1) : dist p q = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (h.trans (one_pow 2).symm)
  refine ⟨rhombus_card, rhombus_optimal.2.trans minimalDistinctDistances_four,
    a, by simp [a, rhombus], b, by simp [b, rhombus], c, by simp [c, rhombus],
    unit ?_, unit ?_, unit ?_⟩
  · norm_num [dist_sq_eq, a, b]
  · simp [dist_sq_eq, a, c]; nlinarith
  · simp [dist_sq_eq, b, c]; nlinarith

/-- Among at least five planar points with at most two distances, a vertex has at most
two neighbors at each distance. Three such neighbors would make an equilateral triangle
either with that vertex or among themselves. -/
theorem card_neighbors_le_two {A : Finset ℝ²} (hA : 5 ≤ A.card) (hD : distinctDistances A ≤ 2)
    {a : ℝ²} (ha : a ∈ A) (r : ℝ) :
    ((A.erase a).filter fun x => dist a x = r).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter, Finset.mem_erase] at hx hy hz
  have hr : r ∈ distanceSet A := hx.2 ▸ dist_mem_distanceSet ha hx.1.2 hx.1.1.symm
  obtain ⟨t, _, hall⟩ := two_values hr hD
  have other {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpa : p ≠ a) (hpq : p ≠ q)
      (hp' : dist a p = r) (hq' : dist a q = r) : dist p q = t := by
    rcases hall _ (dist_mem_distanceSet hp hq hpq) with h | h
    · have := card_le_four_of_equilateral hD ha hp hq hpa.symm
        (hq'.trans hp'.symm) (h.trans hp'.symm)
      omega
    · exact h
  have h₁ := other hx.1.2 hy.1.2 hx.1.1 hxy hx.2 hy.2
  have h₂ := other hx.1.2 hz.1.2 hx.1.1 hxz hx.2 hz.2
  have h₃ := other hy.1.2 hz.1.2 hy.1.1 hyz hy.2 hz.2
  have := card_le_four_of_equilateral hD hx.1.2 hy.1.2 hz.1.2 hxy
    (h₂.trans h₁.symm) (h₃.trans h₁.symm)
  omega

/-- At five points each of the two distances occurs exactly twice from every vertex. -/
theorem card_neighbors_eq_two_of_five {A : Finset ℝ²} (hA : A.card = 5)
    (hD : distinctDistances A ≤ 2) {a : ℝ²} (ha : a ∈ A) {r : ℝ} (hr : r ∈ distanceSet A) :
    ((A.erase a).filter fun x => dist a x = r).card = 2 := by
  classical
  obtain ⟨t, _, hall⟩ := two_values hr hD
  have hsub : ((A.erase a).filter fun x => ¬ dist a x = r) ⊆
      (A.erase a).filter fun x => dist a x = t := by
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, (hall _ (dist_mem_distanceSet ha (Finset.mem_erase.mp hx).2
      (Finset.mem_erase.mp hx).1.symm)).resolve_left hn⟩
  have hcomplement := (Finset.card_le_card hsub).trans (card_neighbors_le_two hA.ge hD ha t)
  have htotal := Finset.card_filter_add_card_filter_not (s := A.erase a) (fun x => dist a x = r)
  rw [Finset.card_erase_of_mem ha, hA] at htotal
  have := card_neighbors_le_two hA.ge hD ha r
  omega

/-- Every set of six or more points in the Euclidean plane determines at least three
distinct distances. -/
theorem three_le_distinctDistances {A : Finset ℝ²} (hA : 6 ≤ A.card) :
    3 ≤ distinctDistances A := by
  classical
  by_contra! hD
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hm (x : ℝ²) (hx : x ∈ A.erase a) : dist a x ∈ distanceSet A :=
    dist_mem_distanceSet ha (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
  have h := Finset.card_le_mul_card_image_of_maps_to hm 2 fun r _ =>
    card_neighbors_le_two (by omega) (by omega) ha r
  rw [Finset.card_erase_of_mem ha] at h
  change (distanceSet A).card < 3 at hD
  omega

end ErdosSwarm.Erdos91
