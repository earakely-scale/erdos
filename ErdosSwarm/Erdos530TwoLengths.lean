import ErdosSwarm.Erdos530ParityFunctional

/-!
# Erdős #530 BOUND P9dl: integer graphs with two edge lengths are h-perfect

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/TWO_LENGTHS.md`. The
definition `HPerfect` is that of `Erdos530HPerfect`; `walkSum` and `hPerfect_of_odd_offsets` are
those of `Erdos530ParityFunctional`.

**Lean-checked here**, for distinct positive integers `a`, `b` and integer labels `f`:

* `abs_walkSum_twoLenOffset_le_one`: if `s * b + r * a = 1`, the steps `+a`, `-a`, `+b`, `-b` have
  offsets `s`, `-s`, `-r`, `r`, and `f` is injective on a cycle whose steps are of these four kinds,
  then the offsets add up to `-1`, `0` or `1` around the cycle.
* `hPerfect_of_two_lengths`: a finite graph with injective integer labels, whose edges all have
  length `a` or `b`, is h-perfect.

**The proof.** The paper gets the first result from the Jordan curve theorem on a cylinder. Here an
index function `I : ℤ → ℤ` replaces it (`index`). Its value
changes from `I (x - b)` to `I x` across the edge from `x` to `x + a`, and from `I x` to `I (x - a)`
across the edge from `x` to `x + b`, by the net number of times the cycle uses that edge
(`index_sub_b`, `index_sub_a`). A cycle uses only two edges at each of its vertices, so the value on
its left is the same number `m` all along, and the value on its right is `m - 1`. So `I` changes
only between `m - 1` and `m`. It is `0` far below, and far above it is the sum of the offsets.

**Not Lean-checked:** the finite checks of TWO_LENGTHS.md and its consequence for #530. No bound for
Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph Finset

/-- The offset of a step: `s`, `-s`, `-r`, `r` for `+a`, `-a`, `+b`, `-b`. -/
def twoLenOffset {V : Type*} (a b s r : ℤ) (f : V → ℤ) (u v : V) : ℤ :=
  if f v - f u = a then s else if f v - f u = -a then -s
  else if f v - f u = b then -r else r

namespace TwoLengths

/-- `1` if `x` is one of `y, y + b, y + 2b, …`, else `0`. -/
def ray (b x y : ℤ) : ℤ := if b ∣ x - y ∧ y ≤ x then 1 else 0

lemma ray_shift (b x y c : ℤ) : ray b (x - c) y = ray b x (y + c) := by
  unfold ray
  rw [show x - c - y = x - (y + c) by ring]
  exact if_congr (and_congr_right fun _ => by omega) rfl rfl

lemma ray_sub {b : ℤ} (hb : 0 < b) (x y : ℤ) :
    ray b x y - ray b (x - b) y = if y = x then 1 else 0 := by
  have h : b ∣ x - b - y ↔ b ∣ x - y := by
    rw [show x - b - y = x - y - b by ring]
    exact dvd_sub_self_right
  unfold ray
  rw [if_congr (and_congr_left fun _ => h) rfl rfl]
  by_cases hd : b ∣ x - y
  · have h1 : 0 < x - y → b ≤ x - y := fun h => Int.le_of_dvd h hd
    simp only [hd, true_and]
    split_ifs <;> omega
  · have h1 : y ≠ x := fun h => hd (by simp [h])
    simp [hd, h1]

/-- What a step from `y` to `z` adds to the index at `x`. -/
def stepIndex (a b x y z : ℤ) : ℤ :=
  if z - y = a then ray b x y else if z - y = -a then -ray b x z else 0

/-- `1`, `-1` or `0` if the step from `u` to `v` is that from `y` to `z`, its reverse, or
neither. -/
def net (y z u v : ℤ) : ℤ :=
  (if u = y ∧ v = z then 1 else 0) - (if u = z ∧ v = y then 1 else 0)

/-- The step from `y` to `z` has length `a` or `b`. -/
def IsStep (a b y z : ℤ) : Prop := z = y + a ∨ z = y - a ∨ z = y + b ∨ z = y - b

section
variable {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
include ha hb

lemma stepIndex_sub_b (x y z : ℤ) :
    stepIndex a b x y z - stepIndex a b (x - b) y z = net x (x + a) y z := by
  have h1 := ray_sub hb x y
  have h2 := ray_sub hb x z
  unfold stepIndex net
  split_ifs at * <;> omega

include hab

lemma stepIndex_sub_a {y z : ℤ} (h : IsStep a b y z) (x : ℤ) :
    stepIndex a b (x - a) y z - stepIndex a b x y z =
      net x (x + b) y z + (ray b x z - ray b x y) := by
  have h1 := ray_shift b x y a
  have h2 := ray_shift b x z a
  have h3 := ray_shift b x y b
  have h4 := ray_shift b x z b
  have h5 := ray_sub hb x y
  have h6 := ray_sub hb x z
  unfold stepIndex net
  rcases h with rfl | rfl | rfl | rfl
  · split_ifs at * <;> omega
  · rw [sub_add_cancel] at h2
    split_ifs at * <;> omega
  · split_ifs at * <;> omega
  · rw [sub_add_cancel] at h4
    split_ifs at * <;> omega

end

/-- The number of multiples of `b` in the interval from `z - 1` to `z`. -/
lemma ediv_sub_ediv {b : ℤ} (hb : 0 < b) (z : ℤ) :
    z / b - (z - 1) / b = if b ∣ z then 1 else 0 := by
  have h1 := Int.emod_add_mul_ediv (z - 1) b
  have h2 := Int.emod_nonneg (z - 1) hb.ne'
  have h3 := Int.emod_lt_of_pos (z - 1) hb
  set q := (z - 1) / b
  set t := (z - 1) % b
  by_cases ht : t + 1 = b
  · have hz : z = b * (q + 1) := by linarith
    rw [if_pos ⟨_, hz⟩, hz, Int.mul_ediv_cancel_left _ hb.ne']
    ring
  · have hz : z = (t + 1) + b * q := by linarith
    have hlt : t + 1 < b := by omega
    rw [if_neg, hz, Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt (by omega) hlt]
    · ring
    · rw [hz, Int.dvd_add_left (Dvd.intro _ rfl)]
      intro h
      have := Int.le_of_dvd (by omega) h
      omega

/-- Above the labels, the offsets and the index differ by a coboundary. -/
lemma offset_sub_stepIndex {a b s r : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsr : s * b + r * a = 1) {y z x : ℤ} (h : IsStep a b y z) (hy : y ≤ x) (hz : z ≤ x) :
    twoLenOffset a b s r id y z - stepIndex a b x y z =
      -((r * (z - x) - 1) / b) - -((r * (y - x) - 1) / b) := by
  have hdvd : ∀ y, b ∣ r * (y - x) ↔ b ∣ x - y := fun y => by
    have hc : IsCoprime b r := ⟨s, a, by linarith⟩
    rw [← neg_sub x y, mul_neg, dvd_neg]
    exact ⟨hc.dvd_of_dvd_mul_left, fun h => h.mul_left r⟩
  have key_a : ∀ y, y ≤ x →
      (r * (y + a - x) - 1) / b = (r * (y - x) - 1) / b + ray b x y - s := fun y hy => by
    have h1 := ediv_sub_ediv hb (r * (y - x))
    rw [show r * (y + a - x) - 1 = r * (y - x) + b * (-s) by linear_combination hsr,
      Int.add_mul_ediv_left _ _ hb.ne', ray]
    simp only [hdvd, hy, and_true] at h1 ⊢
    linarith
  have key_b : ∀ y, (r * (y + b - x) - 1) / b = (r * (y - x) - 1) / b + r := fun y => by
    rw [show r * (y + b - x) - 1 = r * (y - x) - 1 + b * r by ring,
      Int.add_mul_ediv_left _ _ hb.ne']
  unfold twoLenOffset stepIndex
  simp only [id]
  rcases h with h | h | h | h
  · have := key_a y hy
    rw [if_pos (by omega), if_pos (by omega), h]
    omega
  · have := key_a z hz
    rw [show z + a = y by omega] at this
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  · have := key_b y
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), h]
    omega
  · have := key_b z
    rw [show z + b = y by omega] at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    omega

/-- The value of `I` on the left of the step from `y` to `z` is `m`. -/
structure LeftIs (a b : ℤ) (I : ℤ → ℤ) (m y z : ℤ) : Prop where
  add_a : z = y + a → I y = m
  sub_a : z = y - a → I (y - a - b) = m
  add_b : z = y + b → I (y - a) = m
  sub_b : z = y - b → I (y - b) = m

lemma exists_leftIs {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (I : ℤ → ℤ) {y z : ℤ}
    (h : IsStep a b y z) : ∃ m, LeftIs a b I m y z := by
  rcases h with h | h | h | h
  · exact ⟨I y, fun _ => rfl, by omega, by omega, by omega⟩
  · exact ⟨I (y - a - b), by omega, fun _ => rfl, by omega, by omega⟩
  · exact ⟨I (y - a), by omega, by omega, fun _ => rfl, by omega⟩
  · exact ⟨I (y - b), by omega, by omega, by omega, fun _ => rfl⟩

/-- **Turning at a vertex** keeps the value on the left, if `I` changes only across the two edges
that are used there. -/
lemma LeftIs.turn {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {I E : ℤ → ℤ} {m w u v : ℤ} (h : LeftIs a b I m w u) (hw : IsStep a b w u) (hne : w ≠ v)
    (h1 : I u - I (u - b) = E (u + a)) (h2 : I (u - a) - I u = E (u + b))
    (h3 : I (u - a) - I (u - a - b) = -E (u - a)) (h4 : I (u - a - b) - I (u - b) = -E (u - b))
    (hE : ∀ z, z ≠ w → z ≠ v → E z = 0) : LeftIs a b I m u v := by
  have e1 := hE (u + a)
  have e2 := hE (u + b)
  have e3 := hE (u - a)
  have e4 := hE (u - b)
  have i1 : w = u - a → I (u - a) = m := fun e => by rw [← e]; exact h.add_a (by omega)
  have i2 : w = u + a → I (u - b) = m := fun e => by
    rw [← h.sub_a (by omega)]; congr 1; omega
  have i3 : w = u - b → I (u - a - b) = m := fun e => by
    rw [← h.add_b (by omega)]; congr 1; omega
  have i4 : w = u + b → I u = m := fun e => by
    rw [← h.sub_b (by omega)]; congr 1; omega
  clear hE h
  constructor <;> intro e <;> rcases hw with hw | hw | hw | hw <;> omega

/-- A closed sequence of integers without other repetitions, with steps of length `a` or `b`. -/
structure IsLoop (a b : ℤ) (l : ℕ) (p : ℕ → ℤ) : Prop where
  three_le : 3 ≤ l
  closed : p l = p 0
  inj : ∀ i j, i < l → j < l → p i = p j → i = j
  step : ∀ i, i < l → IsStep a b (p i) (p (i + 1))

namespace IsLoop
variable {a b : ℤ} {l : ℕ} {p : ℕ → ℤ}

lemma inj_succ (h : IsLoop a b l p) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e : p (i + 1) = p (j + 1)) : i = j := by
  have h3 := h.three_le
  rcases (show i + 1 < l ∨ i + 1 = l by omega) with hi' | hi' <;>
    rcases (show j + 1 < l ∨ j + 1 = l by omega) with hj' | hj'
  · have := h.inj _ _ hi' hj' e
    omega
  · rw [hj', h.closed] at e
    have := h.inj _ _ hi' (by omega) e
    omega
  · rw [hi', h.closed] at e
    have := h.inj _ _ (by omega) hj' e
    omega
  · omega

/-- No edge is used in both directions. -/
lemma not_back (h : IsLoop a b l p) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e1 : p j = p (i + 1)) (e2 : p (j + 1) = p i) : False := by
  have h3 := h.three_le
  rcases (show i + 1 < l ∨ i + 1 = l by omega) with hi' | hi'
  · obtain rfl := h.inj _ _ hj hi' e1
    rcases (show i + 1 + 1 < l ∨ i + 1 + 1 = l by omega) with hj' | hj'
    · have := h.inj _ _ hj' hi e2
      omega
    · rw [hj', h.closed] at e2
      have := h.inj _ _ (by omega) hi e2
      omega
  · rw [hi', h.closed] at e1
    obtain rfl := h.inj _ _ hj (by omega) e1
    have := h.inj _ _ (by omega) hi e2
    omega

/-- How often the loop goes from `y` to `z`, minus how often it goes back. -/
def flow (l : ℕ) (p : ℕ → ℤ) (y z : ℤ) : ℤ := ∑ i ∈ range l, net y z (p i) (p (i + 1))

lemma flow_swap (l : ℕ) (p : ℕ → ℤ) (y z : ℤ) : flow l p z y = -flow l p y z := by
  unfold flow net
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma flow_eq_one (h : IsLoop a b l p) {i : ℕ} (hi : i < l) : flow l p (p i) (p (i + 1)) = 1 := by
  unfold flow
  rw [sum_eq_single_of_mem i (mem_range.2 hi)]
  · unfold net
    rw [if_pos ⟨rfl, rfl⟩, if_neg fun e => h.not_back hi hi e.1 e.2, sub_zero]
  · intro j hj hne
    rw [mem_range] at hj
    unfold net
    rw [if_neg fun e => hne (h.inj _ _ hj hi e.1), if_neg fun e => h.not_back hi hj e.1 e.2,
      sub_zero]

lemma flow_eq_zero {y z : ℤ} (h1 : ∀ i < l, ¬ (p i = y ∧ p (i + 1) = z))
    (h2 : ∀ i < l, ¬ (p i = z ∧ p (i + 1) = y)) : flow l p y z = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  unfold net
  rw [if_neg (h1 i hi), if_neg (h2 i hi), sub_zero]

/-- At an inner vertex, only the edges to its two neighbours are used. -/
lemma flow_eq_zero_of_ne (h : IsLoop a b l p) {i : ℕ} (hi : i + 1 < l) {z : ℤ} (h1 : z ≠ p i)
    (h2 : z ≠ p (i + 1 + 1)) : flow l p (p (i + 1)) z = 0 := by
  refine flow_eq_zero (fun j hj e => ?_) fun j hj e => ?_
  · obtain rfl := h.inj _ _ hj hi e.1
    exact h2 e.2.symm
  · obtain rfl := h.inj_succ hj (by omega) e.2
    exact h1 e.1.symm

/-- The index function of a loop. -/
def index (a b : ℤ) (l : ℕ) (p : ℕ → ℤ) (x : ℤ) : ℤ :=
  ∑ i ∈ range l, stepIndex a b x (p i) (p (i + 1))

lemma index_sub_b (ha : 0 < a) (hb : 0 < b) (x : ℤ) :
    index a b l p x - index a b l p (x - b) = flow l p x (x + a) := by
  unfold index flow
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => stepIndex_sub_b ha hb x _ _

lemma index_sub_a (h : IsLoop a b l p) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℤ) :
    index a b l p (x - a) - index a b l p x = flow l p x (x + b) := by
  have h0 : ∑ i ∈ range l, (ray b x (p (i + 1)) - ray b x (p i)) = 0 := by
    rw [sum_range_sub fun i => ray b x (p i), h.closed, sub_self]
  unfold index flow
  rw [← sum_sub_distrib, ← add_zero (∑ i ∈ range l, net _ _ _ _), ← h0, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => stepIndex_sub_a ha hb hab (h.step i (mem_range.1 hi)) x

/-- The value on the left is the same all along the loop. -/
lemma exists_left (h : IsLoop a b l p) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ m, ∀ i, i < l → LeftIs a b (index a b l p) m (p i) (p (i + 1)) := by
  have h3 := h.three_le
  obtain ⟨m, hm⟩ := exists_leftIs ha hb hab (index a b l p) (h.step 0 (by omega))
  refine ⟨m, fun i => ?_⟩
  induction i with
  | zero => exact fun _ => hm
  | succ i ih =>
    intro hi
    have hi' : i < l := by omega
    refine (ih hi').turn ha hb hab (E := flow l p (p (i + 1))) (h.step i hi')
      (fun e => h.not_back hi' hi rfl e.symm) (index_sub_b ha hb _) (h.index_sub_a ha hb hab _)
      ?_ ?_ fun z => h.flow_eq_zero_of_ne hi
    · rw [index_sub_b ha hb, sub_add_cancel, flow_swap]
    · have := h.index_sub_a ha hb hab (p (i + 1) - b)
      rw [sub_add_cancel, flow_swap, sub_right_comm] at this
      exact this

/-- **The index function** takes only the values `0`, `m - 1` and `m`, and `0` is one of the last
two unless `I` is `0` everywhere. So it stays in `{-1, 0, 1}`. -/
lemma abs_index_le_one (h : IsLoop a b l p) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℤ) :
    |index a b l p x| ≤ 1 := by
  set I := index a b l p with hI
  obtain ⟨m, hm⟩ := h.exists_left ha hb hab
  -- the value changes by a step of length `b` only between `m - 1` and `m`
  have change : ∀ x, I x = I (x - b) ∨ (I x = m ∧ I (x - b) = m - 1) ∨
      (I x = m - 1 ∧ I (x - b) = m) := fun x => by
    have e := index_sub_b (l := l) (p := p) ha hb x
    rw [← hI] at e
    by_cases h1 : ∃ i < l, p i = x ∧ p (i + 1) = x + a
    · obtain ⟨i, hi, e1, e2⟩ := h1
      have hf := h.flow_eq_one hi
      have hl := (hm i hi).add_a (by rw [e1, e2])
      rw [e1] at hl
      rw [e1, e2] at hf
      exact .inr (.inl ⟨hl, by linarith⟩)
    · by_cases h2 : ∃ i < l, p i = x + a ∧ p (i + 1) = x
      · obtain ⟨i, hi, e1, e2⟩ := h2
        have hf := h.flow_eq_one hi
        have hl := (hm i hi).sub_a (by rw [e1, e2, add_sub_cancel_right])
        rw [e1, add_sub_cancel_right] at hl
        rw [e1, e2, flow_swap] at hf
        exact .inr (.inr ⟨by linarith, hl⟩)
      · rw [flow_eq_zero (fun i hi e => h1 ⟨i, hi, e⟩) fun i hi e => h2 ⟨i, hi, e⟩] at e
        omega
  -- far below, the value is `0`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ i ≤ l, -M ≤ p i := by
    refine ⟨∑ i ∈ range (l + 1), |p i|, fun i hi => neg_le.1 ((neg_le_abs _).trans ?_)⟩
    exact single_le_sum (f := fun i => |p i|) (fun i _ => abs_nonneg _) (mem_range.2 (by omega))
  have low : ∀ x, x < -M → I x = 0 := fun x hx => by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    have h1 := hM i hi.le
    have h2 := hM (i + 1) hi
    unfold stepIndex ray
    rw [if_neg (c := b ∣ x - p i ∧ _) (by omega), if_neg (c := b ∣ x - p (i + 1) ∧ _) (by omega)]
    simp
  have up : ∀ n : ℕ, ∀ x, x - n * b < -M → I x = 0 ∨ (0 ≤ m ∧ m ≤ 1 ∧ m - 1 ≤ I x ∧ I x ≤ m) := by
    intro n
    induction n with
    | zero => exact fun x hx => .inl (low x (by simpa using hx))
    | succ n ih =>
      intro x hx
      have h1 := ih (x - b) (by push_cast at hx; linarith)
      have h2 := change x
      omega
  have := up (x + M + 1).toNat x (by
    have h1 := Int.self_le_toNat (x + M + 1)
    have h2 : ((x + M + 1).toNat : ℤ) * 1 ≤ (x + M + 1).toNat * b :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    linarith)
  rw [abs_le]
  omega

/-- The offsets of a loop add up to `-1`, `0` or `1`. -/
theorem abs_sum_offset_le_one (h : IsLoop a b l p) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {s r : ℤ} (hsr : s * b + r * a = 1) :
    |∑ i ∈ range l, twoLenOffset a b s r id (p i) (p (i + 1))| ≤ 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ i ≤ l, p i ≤ M := by
    refine ⟨∑ i ∈ range (l + 1), |p i|, fun i hi => (le_abs_self _).trans ?_⟩
    exact single_le_sum (f := fun i => |p i|) (fun i _ => abs_nonneg _) (mem_range.2 (by omega))
  have e : ∑ i ∈ range l, twoLenOffset a b s r id (p i) (p (i + 1)) = index a b l p M := by
    rw [← sub_eq_zero, index, ← sum_sub_distrib,
      sum_congr rfl fun i hi => offset_sub_stepIndex ha hb hab hsr (h.step i (mem_range.1 hi))
        (hM i (mem_range.1 hi).le) (hM (i + 1) (mem_range.1 hi)),
      sum_range_sub fun i => -((r * (p i - M) - 1) / b), h.closed, sub_self]
  rw [e]
  exact h.abs_index_le_one ha hb hab M

end IsLoop
end TwoLengths

variable {V : Type*} {G : SimpleGraph V}

lemma walkSum_eq_sum_range {R : Type*} [AddCommMonoid R] (n : V → V → R) {u v : V}
    (p : G.Walk u v) :
    walkSum n p = ∑ i ∈ range p.length, n (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkSum_cons, ih, Walk.length_cons, sum_range_succ', add_comm]
    simp

lemma isStep_of_abs {a b x y : ℤ} (h : |x - y| = a ∨ |x - y| = b) :
    TwoLengths.IsStep a b x y := by
  unfold TwoLengths.IsStep
  rcases h with h | h <;> rcases abs_cases (x - y) with h' | h' <;> omega

/-- **The offsets around a cycle** with two step lengths add up to `-1`, `0` or `1`. -/
theorem abs_walkSum_twoLenOffset_le_one {a b s r : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsr : s * b + r * a = 1) {f : V → ℤ}
    (hG : ∀ u v, G.Adj u v → |f u - f v| = a ∨ |f u - f v| = b) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) (hf : Set.InjOn f {u | u ∈ c.support}) :
    |walkSum (twoLenOffset a b s r f) c| ≤ 1 := by
  rw [walkSum_eq_sum_range]
  have hl : TwoLengths.IsLoop a b c.length fun i => f (c.getVert i) :=
    { three_le := hc.three_le_length
      closed := by simp
      inj := fun i j hi hj e => hc.getVert_injOn' (show i ≤ c.length - 1 by omega)
        (show j ≤ c.length - 1 by omega)
        (hf (c.getVert_mem_support i) (c.getVert_mem_support j) e)
      step := fun i hi => isStep_of_abs (hG _ _ (c.adj_getVert_succ hi)) }
  exact hl.abs_sum_offset_le_one ha hb hab hsr

/-- Coprime integers that are not both odd have odd Bézout coefficients. -/
theorem exists_odd_bezout {a b : ℤ} (h : IsCoprime a b) (hodd : ¬ (Odd a ∧ Odd b)) :
    ∃ s r : ℤ, Odd s ∧ Odd r ∧ s * b + r * a = 1 := by
  obtain ⟨r, s, e⟩ := h
  have e' : s * b + r * a = 1 := by linarith
  have ho : Odd (s * b + r * a) := by rw [e']; exact odd_one
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · exact absurd ho (Int.not_odd_iff_even.2 ((hb.mul_left s).add (ha.mul_left r)))
  · have hs : Odd s := by
      by_contra hs
      rw [Int.not_odd_iff_even] at hs
      exact absurd ho (Int.not_odd_iff_even.2 ((hs.mul_right b).add (ha.mul_left r)))
    rcases Int.even_or_odd r with hr | hr
    · exact ⟨s - a, r + b, hs.sub_even ha, hr.add_odd hb, by linear_combination e'⟩
    · exact ⟨s, r, hs, hr, e'⟩
  · have hr : Odd r := by
      by_contra hr
      rw [Int.not_odd_iff_even] at hr
      exact absurd ho (Int.not_odd_iff_even.2 ((hb.mul_left s).add (hr.mul_right a)))
    rcases Int.even_or_odd s with hs | hs
    · exact ⟨s + a, r - b, hs.add_odd ha, hr.sub_even hb, by linear_combination e'⟩
    · exact ⟨s, r, hs, hr, e'⟩
  · exact absurd ⟨ha, hb⟩ hodd

/-- **Integer graphs with two edge lengths are h-perfect** (the theorem of TWO_LENGTHS.md). -/
theorem hPerfect_of_two_lengths [Finite V] {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {f : V → ℤ} (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v → |f u - f v| = a ∨ |f u - f v| = b) : HPerfect G := by
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ :
      ∃ g a' b' : ℤ, 0 < g ∧ IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
    have hg : 0 < (Int.gcd a b : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha.ne'
    exact ⟨Int.gcd a b, a / Int.gcd a b, b / Int.gcd a b, hg,
      Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_ediv_gcd_ediv_gcd (by exact_mod_cast hg)),
      (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm,
      (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm⟩
  have ha' : 0 < a' := pos_of_mul_pos_right ha hg.le
  have hb' : 0 < b' := pos_of_mul_pos_right hb hg.le
  have hab' : a' ≠ b' := fun h => hab (by rw [h])
  have step : ∀ u v, G.Adj u v → ∃ e : ℤ, f u = f v + g * e ∧ (|e| = a' ∨ |e| = b') := by
    intro u v h
    have key : ∀ d, 0 < d → |f u - f v| = g * d → ∃ e : ℤ, f u = f v + g * e ∧ |e| = d := by
      intro d hd h
      rcases (abs_eq (mul_pos hg hd).le).1 h with h | h
      · exact ⟨d, by linarith, abs_of_pos hd⟩
      · exact ⟨-d, by linarith, by rw [abs_neg, abs_of_pos hd]⟩
    rcases hG u v h with h | h
    · obtain ⟨e, h1, h2⟩ := key _ ha' h
      exact ⟨e, h1, .inl h2⟩
    · obtain ⟨e, h1, h2⟩ := key _ hb' h
      exact ⟨e, h1, .inr h2⟩
  have hmod : ∀ u v, G.Adj u v → f u % g = f v % g := by
    intro u v h
    obtain ⟨e, he, -⟩ := step u v h
    rw [he, Int.add_mul_emod_self_left]
  have hG' : ∀ u v, G.Adj u v → |f u / g - f v / g| = a' ∨ |f u / g - f v / g| = b' := by
    intro u v h
    obtain ⟨e, he, h'⟩ := step u v h
    rwa [he, Int.add_mul_ediv_left _ _ hg.ne', add_sub_cancel_left]
  by_cases hodd : Odd a' ∧ Odd b'
  · refine hPerfect_of_coloring_bool (Coloring.mk (fun v => decide (Even (f v / g))) ?_)
    intro u v h e
    rw [decide_eq_decide] at e
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hodd
    rw [Int.even_iff, Int.even_iff] at e
    rcases isStep_of_abs (hG' u v h) with h | h | h | h <;> omega
  · obtain ⟨s, r, hs, hr, hsr⟩ := exists_odd_bezout hcop hodd
    refine hPerfect_of_odd_offsets (twoLenOffset a' b' s r fun v => f v / g) (fun u v h => ?_)
      (fun u v _ => ?_) fun v c hc => ?_
    · have h' := isStep_of_abs (hG' u v h)
      unfold TwoLengths.IsStep at h'
      unfold twoLenOffset
      dsimp only
      split_ifs <;> omega
    · unfold twoLenOffset
      split_ifs <;> simp [hs, hr]
    · refine abs_walkSum_twoLenOffset_le_one ha' hb' hab' hsr hG' c hc ?_
      have hsup : ∀ {u v : V} (p : G.Walk u v), ∀ w ∈ p.support, f w % g = f u % g := by
        intro u v p
        induction p with
        | nil => simp
        | cons h p ih =>
          intro w hw
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · rfl
          · rw [ih w hw, hmod _ _ h]
      intro u hu w hw e
      have h1 := Int.mul_ediv_add_emod (f u) g
      have h2 := Int.mul_ediv_add_emod (f w) g
      rw [hsup c u hu] at h1
      rw [hsup c w hw] at h2
      dsimp only at e
      rw [e] at h1
      exact hf (h1.symm.trans h2)

/-- For example, the graph on `0, …, 8` with an edge for every difference `2` or `4`, which are not
coprime. -/
example : HPerfect (fromRel fun i j : Fin 9 => |(i : ℤ) - j| = 2 ∨ |(i : ℤ) - j| = 4) := by
  refine hPerfect_of_two_lengths (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    (f := fun i => (i : ℤ)) (fun i j h => by simpa [Fin.ext_iff] using h) fun i j h => ?_
  rcases ((fromRel_adj _ _ _).1 h).2 with h | h
  · exact h
  · rwa [abs_sub_comm] at h

end ErdosSwarm.Erdos530HPerfect
