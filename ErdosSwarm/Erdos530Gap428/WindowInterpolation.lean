import ErdosSwarm.Erdos530Gap428.Data

/-!
# Interpolation from the grid for the 1/135 row of Erdős #530

Step (6) ⇒ (4) of `experiments/erdos530/upper-smaller-k/NOTES.md`. After reflecting
the right half and moving the center `t` to the grid point `i / 28` with
`i = ⌈28 t⌉`, a witness at `y` sits in a cell between two consecutive nodes. On
that cell the kernel `W` is affine in grid coordinates, each directional envelope
is concave, and the two coefficients of the local score are at least the
coefficients used by `ordinate` at both ends of the cell. So a lower bound at all
nodes gives the same lower bound at every real location.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

/-! ### The distribution function -/

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private lemma cdf_nonneg (u : F) : 0 ≤ cdf u := le_min zero_le_one (le_max_left _ _)

omit [IsStrictOrderedRing F] in
private lemma cdf_le_one (u : F) : cdf u ≤ 1 := min_le_left _ _

private lemma cdf_mono {u v : F} (h : u ≤ v) : cdf u ≤ cdf v :=
  min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (by norm_num)))

end OrderedField

private lemma cdf_reflect (u : ℝ) : cdf (135 - u) = 1 - cdf u := by
  unfold cdf
  have e : (135 - u - 19) / 97 = 1 - (u - 19) / 97 := by ring
  rw [e]
  generalize (u - 19) / 97 = a
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma cdf_cast (u : ℚ) : ((cdf u : ℚ) : ℝ) = cdf (u : ℝ) := by
  simp only [cdf, Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    Rat.cast_zero, Rat.cast_ofNat]

/-! ### Tents, weights and envelopes on one cell -/

private lemma tent_cell (d m : ℕ) (hd : 0 < d) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    max (1 - 28 * |((m : ℝ) + l) / 28| / d) 0 =
      (1 - l) * max (1 - 28 * |(m : ℝ) / 28| / d) 0 +
        l * max (1 - 28 * |((m : ℝ) + 1) / 28| / d) 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have e : ∀ x : ℝ, 28 * (x / 28) / d = x / d := fun x => by field_simp
  rw [e, e, e]
  rcases Nat.lt_or_ge m d with h | h
  · have hmd : (m : ℝ) + 1 ≤ d := by exact_mod_cast h
    rw [max_eq_left, max_eq_left, max_eq_left]
    · field_simp
      ring
    all_goals rw [sub_nonneg, div_le_one hd']; linarith
  · have hmd : (d : ℝ) ≤ m := by exact_mod_cast h
    rw [max_eq_right, max_eq_right, max_eq_right]
    · ring
    all_goals rw [sub_nonpos, le_div_iff₀ hd']; linarith

private lemma windows_nonneg : ∀ w ∈ windows, 0 < w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 := by
  intro w hw
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma list_cell (fw : Bool) (m : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∀ L : List (ℕ × ℚ × ℚ), (∀ w ∈ L, 0 < w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2) →
      (L.map fun (d, p, n) =>
        ((if fw then p else n : ℚ) : ℝ) * max (1 - 28 * |((m : ℝ) + l) / 28| / d) 0).sum =
      (1 - l) * (L.map fun (d, p, n) =>
        ((if fw then p else n : ℚ) : ℝ) * max (1 - 28 * |(m : ℝ) / 28| / d) 0).sum +
      l * (L.map fun (d, p, n) =>
        ((if fw then p else n : ℚ) : ℝ) * max (1 - 28 * |((m : ℝ) + 1) / 28| / d) 0).sum
  | [], _ => by simp
  | (d, p, n) :: L, hL => by
    have ih := list_cell fw m h0 h1 L fun w hw => hL w (List.mem_cons_of_mem _ hw)
    obtain ⟨hd, -, -⟩ := hL (d, p, n) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rw [ih, tent_cell d m hd h0 h1]
    ring

/-- Each directional weight is affine on a cell of the mesh. -/
private lemma weight_cell (fw : Bool) (m : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    weight fw (((m : ℝ) + l) / 28) =
      (1 - l) * weight fw ((m : ℝ) / 28) + l * weight fw (((m : ℝ) + 1) / 28) :=
  list_cell fw m h0 h1 windows windows_nonneg

private lemma weight_nonneg (fw : Bool) (v : ℝ) : 0 ≤ weight fw v := by
  unfold weight
  refine List.sum_nonneg fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨⟨d, p, n⟩, hw, rfl⟩ := hx
  have h := windows_nonneg _ hw
  refine mul_nonneg (Rat.cast_nonneg.mpr ?_) (le_max_right _ _)
  cases fw
  · simpa using h.2.2
  · simpa using h.2.1

private lemma weight_cast (fw : Bool) (q : ℚ) : ((weight fw q : ℚ) : ℝ) = weight fw (q : ℝ) := by
  cases fw <;>
    simp only [weight, windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Bool.false_eq_true, if_false, if_true] <;>
    push_cast <;> rfl

private lemma W_cell (m : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    W (((m : ℝ) + l) / 28) = (1 - l) * W ((m : ℝ) / 28) + l * W (((m : ℝ) + 1) / 28) := by
  unfold W
  rw [weight_cell true m h0 h1, weight_cell false m h0 h1]
  ring

private lemma W_neg (v : ℝ) : W (-v) = W v := by
  unfold W weight
  simp only [abs_neg]

private lemma W_cast' (q : ℚ) : ((W q : ℚ) : ℝ) = W (q : ℝ) := by
  simp only [W, Rat.cast_add, weight_cast]

private lemma envelope_concave {w0 w1 l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1 - l) * envelope w0 + l * envelope w1 ≤ envelope ((1 - l) * w0 + l * w1) := by
  unfold envelope
  refine Finset.le_inf' _ _ fun j hj => ?_
  have a0 := Finset.inf'_le (fun j : Fin 135 => ((j.val : ℝ) + w0 / (j.val + 1 : ℝ))) hj
  have a1 := Finset.inf'_le (fun j : Fin 135 => ((j.val : ℝ) + w1 / (j.val + 1 : ℝ))) hj
  have e : (j.val : ℝ) + ((1 - l) * w0 + l * w1) / (j.val + 1 : ℝ) =
      (1 - l) * ((j.val : ℝ) + w0 / (j.val + 1 : ℝ)) +
        l * ((j.val : ℝ) + w1 / (j.val + 1 : ℝ)) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left a1 h0)

private lemma envelope_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ envelope w := by
  unfold envelope
  exact Finset.le_inf' _ _ fun j _ => add_nonneg (Nat.cast_nonneg _) (div_nonneg hw (by positivity))

private lemma envelope_cast (q : ℚ) : ((envelope q : ℚ) : ℝ) = envelope (q : ℝ) := by
  unfold envelope
  rw [Finset.apply_inf'_eq_inf'_comp univ_nonempty (Rat.cast : ℚ → ℝ)
    (fun x y => Rat.cast_min x y)]
  congr 1
  funext j
  simp

/-- Each directional envelope is concave on a cell of the mesh. -/
private lemma g_cell (fw : Bool) (m : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1 - l) * g fw ((m : ℝ) / 28) + l * g fw (((m : ℝ) + 1) / 28) ≤
      g fw (((m : ℝ) + l) / 28) := by
  unfold g
  rw [weight_cell fw m h0 h1]
  exact envelope_concave h0 h1

private lemma g_nonneg (fw : Bool) (v : ℝ) : 0 ≤ g fw v := envelope_nonneg (weight_nonneg fw v)

private lemma g_neg (fw : Bool) (v : ℝ) : g fw (-v) = g fw v := by
  unfold g weight
  simp only [abs_neg]

private lemma g_cast (fw : Bool) (q : ℚ) : ((g fw q : ℚ) : ℝ) = g fw (q : ℝ) := by
  simp only [g, envelope_cast, weight_cast]

/-! ### The grid potential is affine on each cell -/

private lemma W_cell_sub (j k : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    W (((j : ℝ) + l) / 28 - (k : ℝ) / 28) =
      (1 - l) * W ((j : ℝ) / 28 - (k : ℝ) / 28) + l * W (((j : ℝ) + 1) / 28 - (k : ℝ) / 28) := by
  rcases le_or_gt k j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e0 : (((k + m : ℕ) : ℝ) + l) / 28 - (k : ℝ) / 28 = ((m : ℝ) + l) / 28 := by
      push_cast; ring
    have e1 : ((k + m : ℕ) : ℝ) / 28 - (k : ℝ) / 28 = (m : ℝ) / 28 := by push_cast; ring
    have e2 : (((k + m : ℕ) : ℝ) + 1) / 28 - (k : ℝ) / 28 = ((m : ℝ) + 1) / 28 := by
      push_cast; ring
    rw [e0, e1, e2, W_cell m h0 h1]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e0 : ((j : ℝ) + l) / 28 - ((j + m + 1 : ℕ) : ℝ) / 28 =
        -(((m : ℝ) + (1 - l)) / 28) := by push_cast; ring
    have e1 : (j : ℝ) / 28 - ((j + m + 1 : ℕ) : ℝ) / 28 = -(((m : ℝ) + 1) / 28) := by
      push_cast; ring
    have e2 : ((j : ℝ) + 1) / 28 - ((j + m + 1 : ℕ) : ℝ) / 28 = -((m : ℝ) / 28) := by
      push_cast; ring
    rw [e0, e1, e2, W_neg, W_neg, W_neg,
      W_cell m (l := 1 - l) (by linarith) (by linarith)]
    ring

private lemma potential_cell (a : Node → ℤ) (j : ℕ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    potential a (((j : ℝ) + l) / 28) =
      (1 - l) * potential a ((j : ℝ) / 28) + l * potential a (((j : ℝ) + 1) / 28) := by
  unfold potential
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hk : ((node k : ℚ) : ℝ) = (k.val : ℝ) / 28 := by simp [node]
  rw [hk, W_cell_sub j k.val h0 h1]
  ring

private lemma gridPotential_cast (a : Node → ℤ) (k : ℕ) (hk : k < 3782) :
    ((gridPotential a ⟨k, hk⟩ : ℚ) : ℝ) = potential a ((k : ℝ) / 28) := by
  simp only [gridPotential, potential, Rat.cast_sum, Rat.cast_mul, W_cast', Rat.cast_sub, node,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

/-! ### Nodal ordinates -/

private lemma roundDown_le (x : ℚ) : roundDown x ≤ x := by
  unfold roundDown
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Int.floor_le _

/-- The unrounded ordinate for a node to the right of the center. -/
private def rightBound (i j : ℕ) : ℝ :=
  (1 - (cdf ((i : ℝ) / 28) + cdf ((j : ℝ) / 28 + 1 / 28)) / 2) *
      ((s : ℝ) * g true ((j : ℝ) / 28 - (i : ℝ) / 28)) +
    cdf ((i : ℝ) / 28 - 1 / 28) * ((s : ℝ) * g false ((j : ℝ) / 28 - (i : ℝ) / 28))

/-- The unrounded ordinate for a node to the left of the center. -/
private def leftBound (i j : ℕ) : ℝ :=
  (cdf ((i : ℝ) / 28 - 1 / 28) + cdf ((j : ℝ) / 28 - 2 / 28)) / 2 *
      ((s : ℝ) * g true ((j : ℝ) / 28 - (i : ℝ) / 28)) +
    (1 - cdf ((i : ℝ) / 28)) * ((s : ℝ) * g false ((j : ℝ) / 28 - (i : ℝ) / 28))

private lemma ordinate_le_right (i : Cell) (k : ℕ) (hk : k < 3782) (h : i.val ≤ k) :
    (ordinate i ⟨k, hk⟩ : ℝ) ≤ rightBound i.val k := by
  have hq : ordinate i ⟨k, hk⟩ ≤
      (1 - (cdf ((i.val : ℚ) / 28) + cdf ((k : ℚ) / 28 + 1 / 28)) / 2) *
          (s * g true ((k : ℚ) / 28 - (i.val : ℚ) / 28)) +
        cdf ((i.val : ℚ) / 28 - 1 / 28) * (s * g false ((k : ℚ) / 28 - (i.val : ℚ) / 28)) := by
    have hp := roundDown_le (s * g true ((k : ℚ) / 28 - (i.val : ℚ) / 28))
    have hn := roundDown_le (s * g false ((k : ℚ) / 28 - (i.val : ℚ) / 28))
    have hc1 : 0 ≤ 1 - (cdf ((i.val : ℚ) / 28) + cdf ((k : ℚ) / 28 + 1 / 28)) / 2 := by
      linarith [cdf_le_one ((i.val : ℚ) / 28), cdf_le_one ((k : ℚ) / 28 + 1 / 28)]
    have hc2 := cdf_nonneg ((i.val : ℚ) / 28 - 1 / 28)
    have hR := add_le_add (mul_le_mul_of_nonneg_left hp hc1) (mul_le_mul_of_nonneg_left hn hc2)
    unfold ordinate
    dsimp only
    refine (roundDown_le _).trans ?_
    split_ifs with h1 h2
    · exact hR
    · exact absurd h2 (not_lt.mpr h)
    · exact (min_le_right _ _).trans hR
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, g_cast, cdf_cast] at hr
  exact hr

private lemma ordinate_le_left (i : Cell) (k : ℕ) (hk : k < 3782) (h : k ≤ i.val) :
    (ordinate i ⟨k, hk⟩ : ℝ) ≤ leftBound i.val k := by
  have hq : ordinate i ⟨k, hk⟩ ≤
      (cdf ((i.val : ℚ) / 28 - 1 / 28) + cdf ((k : ℚ) / 28 - 2 / 28)) / 2 *
          (s * g true ((k : ℚ) / 28 - (i.val : ℚ) / 28)) +
        (1 - cdf ((i.val : ℚ) / 28)) * (s * g false ((k : ℚ) / 28 - (i.val : ℚ) / 28)) := by
    have hp := roundDown_le (s * g true ((k : ℚ) / 28 - (i.val : ℚ) / 28))
    have hn := roundDown_le (s * g false ((k : ℚ) / 28 - (i.val : ℚ) / 28))
    have hc1 : 0 ≤ (cdf ((i.val : ℚ) / 28 - 1 / 28) + cdf ((k : ℚ) / 28 - 2 / 28)) / 2 := by
      linarith [cdf_nonneg ((i.val : ℚ) / 28 - 1 / 28), cdf_nonneg ((k : ℚ) / 28 - 2 / 28)]
    have hc2 : 0 ≤ 1 - cdf ((i.val : ℚ) / 28) := by linarith [cdf_le_one ((i.val : ℚ) / 28)]
    have hL := add_le_add (mul_le_mul_of_nonneg_left hp hc1) (mul_le_mul_of_nonneg_left hn hc2)
    unfold ordinate
    dsimp only
    refine (roundDown_le _).trans ?_
    split_ifs with h1 h2
    · exact absurd h1 (not_lt.mpr h)
    · exact hL
    · exact (min_le_left _ _).trans hL
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, g_cast, cdf_cast] at hr
  exact hr

/-! ### The local score dominates the interpolated ordinates -/

private lemma combine {s l A B A0 A1 B0 B1 Gt Gf G0t G1t G0f G1f : ℝ} (hs : 0 ≤ s)
    (h0 : 0 ≤ l) (h1 : l ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hA0 : A0 ≤ A) (hA1 : A1 ≤ A)
    (hB0 : B0 ≤ B) (hB1 : B1 ≤ B) (ct : (1 - l) * G0t + l * G1t ≤ Gt)
    (cf : (1 - l) * G0f + l * G1f ≤ Gf) (n0t : 0 ≤ G0t) (n1t : 0 ≤ G1t) (n0f : 0 ≤ G0f)
    (n1f : 0 ≤ G1f) :
    (1 - l) * (A0 * (s * G0t) + B0 * (s * G0f)) + l * (A1 * (s * G1t) + B1 * (s * G1f)) ≤
      s * (A * Gt + B * Gf) := by
  have k : (1 - l) * (A0 * G0t + B0 * G0f) + l * (A1 * G1t + B1 * G1f) ≤ A * Gt + B * Gf := by
    have s1 := mul_le_mul_of_nonneg_left ct hA
    have s2 := mul_le_mul_of_nonneg_left cf hB
    have s3 := mul_le_mul_of_nonneg_right hA0 (mul_nonneg (sub_nonneg.mpr h1) n0t)
    have s4 := mul_le_mul_of_nonneg_right hA1 (mul_nonneg h0 n1t)
    have s5 := mul_le_mul_of_nonneg_right hB0 (mul_nonneg (sub_nonneg.mpr h1) n0f)
    have s6 := mul_le_mul_of_nonneg_right hB1 (mul_nonneg h0 n1f)
    nlinarith [s1, s2, s3, s4, s5, s6]
  calc (1 - l) * (A0 * (s * G0t) + B0 * (s * G0f)) + l * (A1 * (s * G1t) + B1 * (s * G1f))
      = s * ((1 - l) * (A0 * G0t + B0 * G0f) + l * (A1 * G1t + B1 * G1f)) := by ring
    _ ≤ s * (A * Gt + B * Gf) := mul_le_mul_of_nonneg_left k hs

private lemma s_pos : (0 : ℝ) ≤ (s : ℝ) := by
  have : (0 : ℚ) ≤ s := by norm_num [s]
  exact_mod_cast this

private lemma core_right (i m : ℕ) {t y l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hti : t ≤ (i : ℝ) / 28) (hit : (i : ℝ) / 28 - 1 / 28 ≤ t)
    (hy : y - t = ((m : ℝ) + l) / 28) (hlt : t < y) :
    (1 - l) * rightBound i (i + m) + l * rightBound i (i + m + 1) ≤
      (s : ℝ) * localScore t y := by
  have e0 : ((i + m : ℕ) : ℝ) / 28 - (i : ℝ) / 28 = (m : ℝ) / 28 := by push_cast; ring
  have e1 : ((i + m + 1 : ℕ) : ℝ) / 28 - (i : ℝ) / 28 = ((m : ℝ) + 1) / 28 := by
    push_cast; ring
  unfold rightBound localScore
  rw [if_pos hlt, e0, e1, hy]
  have c1 : cdf t ≤ cdf ((i : ℝ) / 28) := cdf_mono hti
  have c2 : cdf ((i : ℝ) / 28 - 1 / 28) ≤ cdf t := cdf_mono hit
  have c3 : cdf y ≤ cdf (((i + m : ℕ) : ℝ) / 28 + 1 / 28) :=
    cdf_mono (by push_cast; linarith)
  have c4 : cdf y ≤ cdf (((i + m + 1 : ℕ) : ℝ) / 28 + 1 / 28) :=
    cdf_mono (by push_cast; linarith)
  exact combine s_pos h0 h1 (by linarith [cdf_le_one t, cdf_le_one y]) (cdf_nonneg t)
    (by linarith) (by linarith) c2 c2 (g_cell true m h0 h1) (g_cell false m h0 h1)
    (g_nonneg _ _) (g_nonneg _ _) (g_nonneg _ _) (g_nonneg _ _)

private lemma core_left (i j m : ℕ) (hij : i = j + 1 + m) {t y l : ℝ} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) (hti : t ≤ (i : ℝ) / 28) (hit : (i : ℝ) / 28 - 1 / 28 ≤ t)
    (hy : t - y = ((m : ℝ) + l) / 28) (hlt : y < t) :
    l * leftBound i j + (1 - l) * leftBound i (j + 1) ≤ (s : ℝ) * localScore t y := by
  have hij' : (i : ℝ) = (j : ℝ) + 1 + m := by exact_mod_cast hij
  have e0 : (j : ℝ) / 28 - (i : ℝ) / 28 = -(((m : ℝ) + 1) / 28) := by rw [hij']; ring
  have e1 : ((j + 1 : ℕ) : ℝ) / 28 - (i : ℝ) / 28 = -((m : ℝ) / 28) := by
    rw [hij']; push_cast; ring
  unfold leftBound localScore
  rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, e0, e1, hy, g_neg, g_neg, g_neg, g_neg]
  have c1 : cdf t ≤ cdf ((i : ℝ) / 28) := cdf_mono hti
  have c2 : cdf ((i : ℝ) / 28 - 1 / 28) ≤ cdf t := cdf_mono hit
  have c3 : cdf ((j : ℝ) / 28 - 2 / 28) ≤ cdf y := cdf_mono (by linarith)
  have c4 : cdf (((j + 1 : ℕ) : ℝ) / 28 - 2 / 28) ≤ cdf y :=
    cdf_mono (by push_cast; linarith)
  have key := combine (A := (cdf t + cdf y) / 2) (B := 1 - cdf t) s_pos h0 h1
    (by linarith [cdf_nonneg t, cdf_nonneg y]) (by linarith [cdf_le_one t])
    (show (cdf ((i : ℝ) / 28 - 1 / 28) + cdf (((j + 1 : ℕ) : ℝ) / 28 - 2 / 28)) / 2 ≤ _ by
      linarith)
    (show (cdf ((i : ℝ) / 28 - 1 / 28) + cdf ((j : ℝ) / 28 - 2 / 28)) / 2 ≤ _ by linarith)
    (show 1 - cdf ((i : ℝ) / 28) ≤ _ by linarith)
    (show 1 - cdf ((i : ℝ) / 28) ≤ _ by linarith)
    (g_cell true m h0 h1) (g_cell false m h0 h1)
    (g_nonneg _ _) (g_nonneg _ _) (g_nonneg _ _) (g_nonneg _ _)
  linarith

private lemma localScore_reflect (t y : ℝ) :
    localScore (135 - t) (135 - y) = localScore t y := by
  unfold localScore
  have e1 : (135 - t) - (135 - y) = y - t := by ring
  have e2 : (135 - y) - (135 - t) = t - y := by ring
  rw [cdf_reflect, cdf_reflect, e1, e2]
  rcases lt_trichotomy t y with h | h | h
  · rw [if_neg (not_lt.mpr (by linarith)), if_pos (by linarith), if_pos h]
    ring
  · subst h
    simp
  · rw [if_pos (by linarith), if_neg (not_lt.mpr h.le), if_pos h]
    ring

/-- The left half: the center is `t ≤ 135/2` and the cell index is `⌈28 t⌉`. -/
private lemma core {t : ℝ} (ht0 : 0 ≤ t) (i : Cell) (hi : i.val = ⌈28 * t⌉₊)
    (a : Node → ℤ) (c : ℚ) (hc : ∀ j, c ≤ ordinate i j + gridPotential a j)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 135) (hyt : y ≠ t) :
    (c : ℝ) ≤ (s : ℝ) * localScore t y + potential a ((i.val : ℝ) / 28 + (y - t)) := by
  have hi1 : 28 * t ≤ (i.val : ℝ) := by rw [hi]; exact Nat.le_ceil _
  have hi2 : (i.val : ℝ) < 28 * t + 1 := by rw [hi]; exact Nat.ceil_lt_add_one (by positivity)
  have hti : t ≤ (i.val : ℝ) / 28 := by linarith
  have hit : (i.val : ℝ) / 28 - 1 / 28 ≤ t := by linarith
  have hi' := i.isLt
  have hreal : ∀ (k : ℕ) (hk : k < 3782),
      (c : ℝ) ≤ (ordinate i ⟨k, hk⟩ : ℝ) + potential a ((k : ℝ) / 28) := by
    intro k hk
    have := (Rat.cast_le (K := ℝ)).mpr (hc ⟨k, hk⟩)
    rwa [Rat.cast_add, gridPotential_cast] at this
  rcases lt_or_gt_of_ne hyt with hlt | hgt
  · -- the witness is to the left of the center
    set x : ℝ := 28 * (t - y) with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    have hn1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
    have hni : ⌈x⌉₊ ≤ i.val := by rw [hi]; exact Nat.ceil_mono (by rw [hx]; linarith)
    obtain ⟨m, hm⟩ : ∃ m, ⌈x⌉₊ = m + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 + m := ⟨i.val - (m + 1), by omega⟩
    have hxm : x ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil x
      rw [hm] at this
      exact_mod_cast this
    have hmx : (m : ℝ) < x := by
      have := Nat.ceil_lt_add_one hx0.le
      rw [hm] at this
      push_cast at this
      linarith
    have h0 := hreal j (by omega)
    have h1 := hreal (j + 1) (by omega)
    have o0 := ordinate_le_left i j (by omega) (by omega)
    have o1 := ordinate_le_left i (j + 1) (by omega) (by omega)
    have hL := core_left i.val j m hj (l := x - m) (by linarith) (by linarith) hti hit
      (by rw [hx]; ring) hlt
    have harg : (i.val : ℝ) / 28 + (y - t) = ((j : ℝ) + (1 - (x - m))) / 28 := by
      rw [hj, hx]; push_cast; ring
    rw [harg, potential_cell a j (by linarith) (by linarith)]
    have e0 := mul_le_mul_of_nonneg_left (h0.trans (add_le_add o0 le_rfl))
      (show (0 : ℝ) ≤ x - m by linarith)
    have e1 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add o1 le_rfl))
      (show (0 : ℝ) ≤ 1 - (x - m) by linarith)
    push_cast at e0 e1 hL ⊢
    linarith
  · -- the witness is to the right of the center
    set x : ℝ := 28 * (y - t) with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    obtain ⟨m, hm⟩ : ∃ m, m = ⌊x⌋₊ := ⟨_, rfl⟩
    have hmx : (m : ℝ) ≤ x := by rw [hm]; exact Nat.floor_le hx0.le
    have hxm : x < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one x
    have hbound : i.val + m < 3781 := by
      have : ((i.val + m : ℕ) : ℝ) < 3781 := by push_cast; rw [hx] at hmx; linarith
      exact_mod_cast this
    have h0 := hreal (i.val + m) (by omega)
    have h1 := hreal (i.val + m + 1) (by omega)
    have o0 := ordinate_le_right i (i.val + m) (by omega) (by omega)
    have o1 := ordinate_le_right i (i.val + m + 1) (by omega) (by omega)
    have hR := core_right i.val m (l := x - m) (by linarith) (by linarith) hti hit
      (by rw [hx]; ring) hgt
    have harg : (i.val : ℝ) / 28 + (y - t) = (((i.val + m : ℕ) : ℝ) + (x - m)) / 28 := by
      rw [hx]; push_cast; ring
    rw [harg, potential_cell a (i.val + m) (by linarith) (by linarith)]
    have e0 := mul_le_mul_of_nonneg_left (h0.trans (add_le_add o0 le_rfl))
      (show (0 : ℝ) ≤ 1 - (x - m) by linarith)
    have e1 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add o1 le_rfl))
      (show (0 : ℝ) ≤ x - m by linarith)
    push_cast at e0 e1 hR ⊢
    linarith

/-- 5. Interpolation: a common lower bound for the nodal ordinates plus the grid
potential at all nodes of the cell `i = ⌈28 · min t (135 - t)⌉` is a lower bound for
the scaled local score plus the potential at every real witness `y ≠ t`. -/
theorem interpolate_grid {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 135) :
    ∃ i : Cell, i.val = ⌈28 * min t (135 - t)⌉₊ ∧
      ∀ (a : Node → ℤ) (c : ℚ), (∀ j, c ≤ ordinate i j + gridPotential a j) →
        ∀ y ∈ Set.Icc (0 : ℝ) 135, y ≠ t →
          (c : ℝ) ≤ (s : ℝ) * localScore t y + potential a (shifted t i y) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hmin1 : min t (135 - t) ≤ 135 / 2 := by
    rcases le_total t (135 - t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hlt : ⌈28 * min t (135 - t)⌉₊ < 1891 := by
    have : ⌈28 * min t (135 - t)⌉₊ ≤ 1890 := Nat.ceil_le.mpr (by push_cast; linarith)
    omega
  refine ⟨⟨_, hlt⟩, rfl, fun a c hc y hy hyt => ?_⟩
  obtain ⟨hy0, hy1⟩ := hy
  unfold shifted
  by_cases h : t ≤ 135 / 2
  · rw [if_pos h]
    have hm : min t (135 - t) = t := min_eq_left (by linarith)
    exact core ht0 ⟨_, hlt⟩ (by show ⌈28 * min t (135 - t)⌉₊ = _; rw [hm]) a c hc hy0 hy1 hyt
  · rw [if_neg h]
    have h := not_le.mp h
    have hm : min t (135 - t) = 135 - t := min_eq_right (by linarith)
    have key := core (t := 135 - t) (by linarith) ⟨_, hlt⟩
      (by show ⌈28 * min t (135 - t)⌉₊ = _; rw [hm]) a c hc (y := 135 - y) (by linarith)
      (by linarith) (fun e => hyt (by linarith))
    rw [localScore_reflect] at key
    have e : (135 - y) - (135 - t) = t - y := by ring
    rwa [e] at key

end

end ErdosSwarm.Erdos530Gap428
