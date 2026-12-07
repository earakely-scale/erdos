import ErdosSwarm.Erdos944Criterion

/-!
# The cyclic binary-cube family (Erdős #944, large `k`)

For `d ≥ 1` and an even radix `B = 2c` with `c ≥ 2` (the cases of interest are `B = 4` and
`B = 6`), the sites are `ZMod (B ^ d + 1)`. Two sites are *close* when their difference is a
balanced ternary word `∑ δ i * B ^ i` with every `δ i ∈ {-1, 0, 1}`, and `cubeGraph B d` joins
the pairs that are not close. With `q = 2 ^ d`, `h = q / 2` and `m = c ^ d`:

* `card_cubeSite`: there are `q * m + 1` sites;
* `cubeGraph_colorable_delete_vertex`: deleting any site `v` leaves an `m`-colourable graph. The
  colour of `x ≠ v` halves the base-`B` digits of `(x - v).val - 1`, so each colour class lies in
  a binary cube `w + {∑ ε i * B ^ i : ε i ∈ {0, 1}}`, whose differences are balanced ternary;
* `cubeGraph_far_pairs`: every `q + 1` sites contain at least `q` ordered adjacent pairs, that is
  at least `h` graph edges;
* `card_le_of_indep_deleteEdges`: deleting fewer than `h` edges leaves independent sets of size at
  most `q`. `cube_family`, `cube_family_four` and `cube_family_six` package the four facts.
* For the large-`k` gluing (task t-344c9c985a's `Hyp944 G q m r` with `r = h - 1`):
  `cubeGraph_spanned_edges` states the edge count in the unordered form
  `2 ^ (d - 1) ≤ (G.edgeSet ∩ {e | ∀ x ∈ e, x ∈ s}).ncard` used by `indep_le_of_edges`, and
  `cube_hyp944_data` / `cube_hyp944_data_radix` state the three fields of
  `Hyp944 (cubeGraph B d) (2 ^ d) ((B / 2) ^ d) (2 ^ (d - 1) - 1)` verbatim, so that once `Hyp944`
  is accepted the instance is `cube_hyp944_data_radix hB hd` (it is not imported here).

With `d ≥ 2` (so `h ≥ 2`) the accepted criterion `isErdos944_one_of_indep` (Erdos944Criterion.lean,
t-fbc15323c2) already gives `cubeGraph_isErdos944_one`: `IsErdos944 (c ^ d + 1) 1`. The construction
and the proof of the colouring follow the two-dimensional cyclic grid of Erdos944Grid.lean
(t-58ed886824) and its punctured colouring in Erdos944Lattanzio.lean (t-5fe77fe401).

The edge count follows the paper argument of cx-north-wren (swarm entry 18600, task
t-57b9c4d87d, `experiments/erdos944/large-k/large-k.tex`). If some site `w` of the set is close to all the others, translate it to `0`: every
site is then `w` plus a ternary word, and since `|γ i| ≤ 3 ≤ B - 1` no nonzero word `γ` has
`∑ γ i * B ^ i ≡ 0` modulo `B ^ d + 1` (`digitVal_eq_zero_of_cast`), so closeness of two such
sites is closeness of their words in the sup-norm (`near_lift`). The bound then becomes the
statement `ternary_far_pairs` about `2 ^ d + 1` points of `{-1, 0, 1} ^ d`. If no site is close to
all the others, every site has a non-close partner, which already gives `q + 1` ordered pairs.

`ternary_far_pairs`: if fewer than `2 ^ d` ordered pairs were far, deleting one endpoint of
each far pair (`exists_close_subset`) would leave a pairwise-close set `K` of at least `h + 2`
points. A pairwise-close set uses at most one of `±1` in each coordinate, so it lies in a binary
cube `Q`. The `t ≥ 1` points outside `Q` number at most `h - 1`, and each is close to at most `h`
points of `Q`, so there are at least `2 t (h + 1 - t) ≥ 2 h` far ordered pairs.
-/

namespace ErdosSwarm.Erdos944.Cube

open SimpleGraph

/- ### Balanced digit words -/

/-- The integer `∑ δ i * B ^ i` of a digit word. -/
def digitVal (B : ℕ) {d : ℕ} (δ : Fin d → ℤ) : ℤ := ∑ i : Fin d, δ i * (B : ℤ) ^ (i : ℕ)

theorem digitVal_zero (B d : ℕ) : digitVal B (0 : Fin d → ℤ) = 0 := by
  simp [digitVal]

theorem digitVal_sub (B : ℕ) {d : ℕ} (σ τ : Fin d → ℤ) :
    digitVal B (σ - τ) = digitVal B σ - digitVal B τ := by
  simp [digitVal, sub_mul, Finset.sum_sub_distrib]

theorem digitVal_neg (B : ℕ) {d : ℕ} (σ : Fin d → ℤ) : digitVal B (-σ) = -digitVal B σ := by
  simp [digitVal, neg_mul, Finset.sum_neg_distrib]

theorem digitVal_succ (B : ℕ) {d : ℕ} (γ : Fin (d + 1) → ℤ) :
    digitVal B γ = γ 0 + B * digitVal B (fun i : Fin d => γ i.succ) := by
  simp only [digitVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Words with digits of absolute value at most `B - 1` have value of absolute value at most
`B ^ d - 1`. -/
theorem abs_digitVal_le {B : ℕ} (hB : 1 ≤ B) :
    ∀ {d : ℕ} (γ : Fin d → ℤ), (∀ i, |γ i| ≤ (B : ℤ) - 1) → |digitVal B γ| ≤ (B : ℤ) ^ d - 1
  | 0, γ, _ => by simp [digitVal]
  | d + 1, γ, hγ => by
    rw [digitVal_succ]
    have ih := abs_digitVal_le hB (fun i : Fin d => γ i.succ) (fun i => hγ i.succ)
    have h0 := hγ 0
    have hB' : (0 : ℤ) ≤ B := by positivity
    calc |γ 0 + B * digitVal B (fun i : Fin d => γ i.succ)|
        ≤ |γ 0| + |(B : ℤ) * digitVal B (fun i : Fin d => γ i.succ)| := abs_add_le _ _
      _ = |γ 0| + B * |digitVal B (fun i : Fin d => γ i.succ)| := by
          rw [abs_mul, abs_of_nonneg hB']
      _ ≤ ((B : ℤ) - 1) + B * ((B : ℤ) ^ d - 1) := by gcongr
      _ = (B : ℤ) ^ (d + 1) - 1 := by ring

/-- Uniqueness of base-`B` words with digits of absolute value below `B`. -/
theorem digitVal_eq_zero {B : ℕ} :
    ∀ {d : ℕ} (γ : Fin d → ℤ), (∀ i, |γ i| < B) → digitVal B γ = 0 → γ = 0
  | 0, γ, _, _ => funext fun i => i.elim0
  | d + 1, γ, hγ, h => by
    rw [digitVal_succ] at h
    have hdvd : (B : ℤ) ∣ γ 0 := ⟨-digitVal B (fun i : Fin d => γ i.succ), by linarith⟩
    have h0 : γ 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hγ 0)
    have hBpos : (0 : ℤ) < B := lt_of_le_of_lt (abs_nonneg _) (hγ 0)
    have hrest : digitVal B (fun i : Fin d => γ i.succ) = 0 := by
      rw [h0, zero_add] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hBpos.ne'
      · exact h
    have ih := digitVal_eq_zero (fun i : Fin d => γ i.succ) (fun i => hγ i.succ) hrest
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ih j

/-- A word with digits of absolute value at most `B - 1` that vanishes modulo `B ^ d + 1` is
zero. -/
theorem digitVal_eq_zero_of_cast {B d : ℕ} (hB : 1 ≤ B) (γ : Fin d → ℤ)
    (hγ : ∀ i, |γ i| ≤ (B : ℤ) - 1)
    (h : ((digitVal B γ : ℤ) : ZMod (B ^ d + 1)) = 0) : γ = 0 := by
  have hdvd : ((B ^ d + 1 : ℕ) : ℤ) ∣ digitVal B γ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have habs := abs_digitVal_le hB γ hγ
  have hval : digitVal B γ = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    push_cast
    linarith
  exact digitVal_eq_zero γ (fun i => by linarith [hγ i]) hval

/- ### Sites, closeness and the graph -/

/-- The sites `ZMod (B ^ d + 1)`. -/
abbrev CubeSite (B d : ℕ) := ZMod (B ^ d + 1)

/-- `u` and `v` are close when `v - u` is a balanced ternary word in base `B`. -/
def CubeNear (B d : ℕ) (u v : CubeSite B d) : Prop :=
  ∃ δ : Fin d → ℤ, (∀ i, |δ i| ≤ 1) ∧ v - u = ((digitVal B δ : ℤ) : CubeSite B d)

private theorem mem_ternary (x : ℤ) : x ∈ ({-1, 0, 1} : Finset ℤ) ↔ |x| ≤ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]
  omega

theorem cubeNear_iff_finset {B d : ℕ} {u v : CubeSite B d} :
    CubeNear B d u v ↔ ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)),
      v - u = ((digitVal B δ : ℤ) : CubeSite B d) := by
  simp only [CubeNear, Fintype.mem_piFinset, mem_ternary]

instance (B d : ℕ) (u v : CubeSite B d) : Decidable (CubeNear B d u v) :=
  decidable_of_iff _ cubeNear_iff_finset.symm

theorem cubeNear_refl {B d : ℕ} (u : CubeSite B d) : CubeNear B d u u :=
  ⟨0, fun _ => by simp, by simp [digitVal_zero]⟩

theorem CubeNear.symm {B d : ℕ} {u v : CubeSite B d} (h : CubeNear B d u v) :
    CubeNear B d v u := by
  obtain ⟨δ, hδ, he⟩ := h
  refine ⟨-δ, fun i => by simpa using hδ i, ?_⟩
  rw [digitVal_neg, Int.cast_neg, ← he]
  ring

/-- The complement of closeness on the cyclic sites. -/
def cubeGraph (B d : ℕ) : SimpleGraph (CubeSite B d) where
  Adj u v := ¬ CubeNear B d u v
  symm := ⟨fun _ _ h hc => h hc.symm⟩
  loopless := ⟨fun u h => h (cubeNear_refl u)⟩

instance (B d : ℕ) : DecidableRel (cubeGraph B d).Adj :=
  fun u v => inferInstanceAs (Decidable (¬ CubeNear B d u v))

theorem cubeGraph_adj_iff {B d : ℕ} {u v : CubeSite B d} :
    (cubeGraph B d).Adj u v ↔ ¬ CubeNear B d u v := Iff.rfl

/-- `|V| = q * m + 1` with `q = 2 ^ d` and `m = c ^ d`. -/
theorem card_cubeSite (c d : ℕ) : Fintype.card (CubeSite (2 * c) d) = 2 ^ d * c ^ d + 1 := by
  rw [ZMod.card, mul_pow]

/- ### The punctured colouring -/

/-- Base-`B` digit `i` of `y`. -/
def digit (B y i : ℕ) : ℕ := y / B ^ i % B

theorem sum_digit (B : ℕ) :
    ∀ (d y : ℕ), y < B ^ d → (∑ i : Fin d, (digit B y i : ℤ) * (B : ℤ) ^ (i : ℕ)) = y
  | 0, y, hy => by
    have : y = 0 := by simpa using hy
    simp [this]
  | d + 1, y, hy => by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · subst h; simp at hy
      · exact h
    have hq : y / B < B ^ d := by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      exact hy
    have ih := sum_digit B d (y / B) hq
    have hdig : ∀ i : ℕ, digit B y (i + 1) = digit B (y / B) i := by
      intro i
      simp only [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hdig, pow_zero, mul_one, pow_succ]
    have hsplit : (∑ i : Fin d, (digit B (y / B) i : ℤ) * ((B : ℤ) ^ (i : ℕ) * B)) =
        B * ∑ i : Fin d, (digit B (y / B) i : ℤ) * (B : ℤ) ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, ih]
    have h0 : digit B y 0 = y % B := by simp [digit]
    rw [h0]
    exact_mod_cast Nat.mod_add_div y B

/-- The offset of `x` past the puncture `v`, minus one. -/
private def offsetPast {B d : ℕ} (v x : CubeSite B d) : ℕ := (x - v).val - 1

private theorem offsetPast_lt {B d : ℕ} {v x : CubeSite B d} (hx : x ≠ v) :
    offsetPast v x < B ^ d := by
  have h := ZMod.val_lt (x - v)
  have hz : 0 < (x - v).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hx)
  show (x - v).val - 1 < B ^ d
  generalize (x - v).val = z at h hz ⊢
  omega

private theorem sub_eq_offsetPast {B d : ℕ} {v x : CubeSite B d} (hx : x ≠ v) :
    x - v = ((offsetPast v x : ℤ) + 1 : ℤ) := by
  have hz : 0 < (x - v).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hx)
  have hsucc : offsetPast v x + 1 = (x - v).val := by unfold offsetPast; omega
  have hcast := congrArg (fun n : ℕ => (n : CubeSite B d)) hsucc
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hcast
  rw [← hcast]
  push_cast
  ring

/-- Deleting any site leaves a graph coloured by the `c ^ d` binary cubes. -/
theorem cubeGraph_colorable_delete_vertex {c d : ℕ} (hc : 0 < c) (v : CubeSite (2 * c) d) :
    ((cubeGraph (2 * c) d).induce {v}ᶜ).Colorable (c ^ d) := by
  classical
  have hdig_lt : ∀ y i : ℕ, digit (2 * c) y i / 2 < c := fun y i => by
    have : digit (2 * c) y i < 2 * c := Nat.mod_lt _ (by omega)
    omega
  let col : CubeSite (2 * c) d → Fin d → Fin c := fun x i =>
    ⟨digit (2 * c) (offsetPast v x) i / 2, hdig_lt _ _⟩
  refine ⟨Coloring.mk (fun x => finFunctionFinEquiv (col x.1)) ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy heq
  have hcol := finFunctionFinEquiv.injective heq
  change ¬ CubeNear (2 * c) d x y at hxy
  apply hxy
  have hx' : x ≠ v := hx
  have hy' : y ≠ v := hy
  let ε : ℕ → Fin d → ℤ := fun z i => (digit (2 * c) z i % 2 : ℕ)
  refine ⟨ε (offsetPast v y) - ε (offsetPast v x), fun i => ?_, ?_⟩
  · simp only [Pi.sub_apply, ε, abs_le]
    omega
  · have hpt : ∀ i : Fin d, (digit (2 * c) (offsetPast v y) i : ℤ) -
        digit (2 * c) (offsetPast v x) i =
        (ε (offsetPast v y) - ε (offsetPast v x)) i := by
      intro i
      have hi := congrArg Fin.val (congrFun hcol i)
      simp only [col] at hi
      simp only [Pi.sub_apply, ε]
      omega
    have hsum : (offsetPast v y : ℤ) - offsetPast v x =
        digitVal (2 * c) (ε (offsetPast v y) - ε (offsetPast v x)) := by
      rw [← sum_digit (2 * c) d _ (offsetPast_lt hy'), ← sum_digit (2 * c) d _ (offsetPast_lt hx'),
        ← Finset.sum_sub_distrib, digitVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_mul, hpt i]
    have e1 := sub_eq_offsetPast hx'
    have e2 := sub_eq_offsetPast hy'
    calc y - x = (y - v) - (x - v) := by ring
      _ = (((offsetPast v y : ℤ) - offsetPast v x : ℤ) : CubeSite (2 * c) d) := by
          rw [e1, e2]; push_cast; ring
      _ = _ := by rw [hsum]

/- ### Closeness of two ternary offsets lifts to the integers -/

/-- For `B ≥ 4`, two sites `w + σ` and `w + τ` given by ternary words are close exactly when the
words differ by at most one in every digit. -/
theorem near_lift {B d : ℕ} (hB : 4 ≤ B) {σ τ : Fin d → ℤ} (hσ : ∀ i, |σ i| ≤ 1)
    (hτ : ∀ i, |τ i| ≤ 1) :
    (∃ δ : Fin d → ℤ, (∀ i, |δ i| ≤ 1) ∧
      ((digitVal B τ - digitVal B σ : ℤ) : CubeSite B d) = ((digitVal B δ : ℤ) : CubeSite B d)) ↔
      ∀ i, |τ i - σ i| ≤ 1 := by
  constructor
  · rintro ⟨δ, hδ, he⟩
    have hB' : (4 : ℤ) ≤ B := by exact_mod_cast hB
    have hzero : τ - σ - δ = 0 := by
      refine digitVal_eq_zero_of_cast (B := B) (d := d) (by omega) _ ?_ ?_
      · intro i
        have h1 := hσ i
        have h2 := hτ i
        have h3 := hδ i
        simp only [Pi.sub_apply]
        rw [abs_le] at h1 h2 h3 ⊢
        constructor <;> linarith
      · rw [digitVal_sub, digitVal_sub, Int.cast_sub, Int.cast_sub, ← he]
        push_cast
        ring
    intro i
    have := congrFun hzero i
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    rw [show τ i - σ i = δ i by linarith]
    exact hδ i
  · intro h
    exact ⟨τ - σ, h, by rw [digitVal_sub]⟩

/- ### Far pairs among ternary points -/

/-- Deleting one endpoint of every pair related by a symmetric, irreflexive relation `R`: some
`K ⊆ T` has no related pair and `2 |T| ≤ 2 |K| + #{ordered related pairs of T}`. -/
theorem exists_close_subset {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) (T : Finset α) :
    ∃ K ⊆ T, (∀ x ∈ K, ∀ y ∈ K, ¬ R x y) ∧
      2 * T.card ≤ 2 * K.card + ((T ×ˢ T).filter (fun p => R p.1 p.2)).card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hT : ∃ x ∈ T, ∃ y ∈ T, R x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hT
      obtain ⟨K, hK, hKR, hKc⟩ := ih (T.erase x) (Finset.erase_ssubset hx)
      refine ⟨K, hK.trans (Finset.erase_subset _ _), hKR, ?_⟩
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      have hsub : insert (x, y) (insert (y, x)
          (((T.erase x) ×ˢ (T.erase x)).filter (fun p => R p.1 p.2))) ⊆
          (T ×ˢ T).filter (fun p => R p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
          Finset.mem_erase] at hp ⊢
        rcases hp with rfl | rfl | ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, h3⟩
        · exact ⟨⟨hx, hy⟩, hxy⟩
        · exact ⟨⟨hy, hx⟩, hsymm _ _ hxy⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
      have hcard := Finset.card_le_card hsub
      have hn1 : (y, x) ∉ ((T.erase x) ×ˢ (T.erase x)).filter (fun p => R p.1 p.2) := by
        simp
      have hn2 : (x, y) ∉ insert (y, x)
          (((T.erase x) ×ˢ (T.erase x)).filter (fun p => R p.1 p.2)) := by
        rw [Finset.mem_insert, not_or]
        refine ⟨fun h => hne (Prod.mk.inj h).1, ?_⟩
        simp
      rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1] at hcard
      have hTe := Finset.card_erase_of_mem hx
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · push Not at hT
      exact ⟨T, subset_rfl, hT, by omega⟩

/-- Two ternary points are close when they differ by at most one in every coordinate. -/
def TClose {d : ℕ} (x y : Fin d → ℤ) : Prop := ∀ i, |x i - y i| ≤ 1

instance {d : ℕ} (x y : Fin d → ℤ) : Decidable (TClose x y) := by
  unfold TClose; infer_instance

theorem TClose.symm {d : ℕ} {x y : Fin d → ℤ} (h : TClose x y) : TClose y x :=
  fun i => by rw [abs_sub_comm]; exact h i

/-- Points of `{-1,0,1}^d` avoiding the value `-s i` in each coordinate are determined by
their supports, so a finset of them with a prescribed zero coordinate set inside `I` has at most
`2 ^ |I|` elements. -/
private theorem card_cube_le {d : ℕ} (s : Fin d → ℤ) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (I : Finset (Fin d)) (A : Finset (Fin d → ℤ))
    (hA : ∀ y ∈ A, (∀ i, |y i| ≤ 1) ∧ (∀ i, y i ≠ -s i) ∧ ∀ i, i ∉ I → y i = 0) :
    A.card ≤ 2 ^ I.card := by
  classical
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun y => Finset.univ.filter (fun i => y i ≠ 0))
  · intro y hy
    simp only [Finset.mem_coe] at hy
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiI
    exact hi ((hA y hy).2.2 i hiI)
  · intro y hy y' hy' he
    simp only [Finset.mem_coe] at hy hy'
    funext i
    have hi := congrArg (fun S : Finset (Fin d) => i ∈ S) he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hi
    have h1 := (hA y hy).1 i
    have h2 := (hA y' hy').1 i
    have h3 := (hA y hy).2.1 i
    have h4 := (hA y' hy').2.1 i
    rw [abs_le] at h1 h2
    rcases hs i with h | h <;> rw [h] at h3 h4 <;> omega

private theorem prod_bound {t u h : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hs : u + t = h + 1) :
    h ≤ t * u := by
  nlinarith

/-- Any `2 ^ d + 1` points of `{-1, 0, 1} ^ d` contain at least `2 ^ d` ordered far pairs. -/
theorem ternary_far_pairs {d : ℕ} (hd : 1 ≤ d) (T : Finset (Fin d → ℤ))
    (hT : ∀ x ∈ T, ∀ i, |x i| ≤ 1) (hcard : T.card = 2 ^ d + 1) :
    2 ^ d ≤ ((T ×ˢ T).filter (fun p => ¬ TClose p.1 p.2)).card := by
  classical
  set h := 2 ^ (d - 1) with hh
  have hq : 2 ^ d = 2 * h := by
    rw [hh, ← pow_succ']
    congr 1
    omega
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hKT, hKc, hKcard⟩ := exists_close_subset (fun x y : Fin d → ℤ => ¬ TClose x y)
    (fun x y hxy hc => hxy hc.symm) (fun x hx => hx (fun i => by simp)) T
  have hKsize : h + 2 ≤ K.card := by omega
  have hKc' : ∀ x ∈ K, ∀ y ∈ K, TClose x y := fun x hx y hy => not_not.mp (hKc x hx y hy)
  -- the binary cube containing `K`
  let s : Fin d → ℤ := fun i => if ∃ x ∈ K, x i = -1 then -1 else 1
  have hs : ∀ i, s i = -1 ∨ s i = 1 := fun i => by
    by_cases hi : ∃ x ∈ K, x i = -1
    · left; simp only [s, if_pos hi]
    · right; simp only [s, if_neg hi]
  let InQ : (Fin d → ℤ) → Prop := fun y => ∀ i, y i ≠ -s i
  have hKQ : ∀ x ∈ K, InQ x := by
    intro x hx i hxi
    by_cases hi : ∃ z ∈ K, z i = -1
    · obtain ⟨z, hz, hzi⟩ := hi
      have hsi : s i = -1 := by simp only [s]; rw [if_pos ⟨z, hz, hzi⟩]
      have hc := hKc' x hx z hz i
      rw [hxi, hsi, hzi] at hc
      norm_num at hc
    · have hsi : s i = 1 := by simp only [s]; rw [if_neg hi]
      exact hi ⟨x, hx, by rw [hxi, hsi]⟩
  set Bq := T.filter InQ with hBq
  set A := T.filter (fun y => ¬ InQ y) with hA
  have hsplit : Bq.card + A.card = T.card := Finset.card_filter_add_card_filter_not InQ
  have hKB : K ⊆ Bq := fun x hx => Finset.mem_filter.mpr ⟨hKT hx, hKQ x hx⟩
  have hBsize : h + 2 ≤ Bq.card := hKsize.trans (Finset.card_le_card hKB)
  have hBle : Bq.card ≤ 2 * h := by
    rw [← hq]
    have := card_cube_le s hs Finset.univ Bq (fun y hy => by
      have hy' := Finset.mem_filter.mp hy
      exact ⟨hT y hy'.1, hy'.2, fun i hi => absurd (Finset.mem_univ i) hi⟩)
    simpa using this
  set t := A.card with ht
  -- each point outside the cube is far from all but at most `h` points of the cube
  have hfar : ∀ x ∈ A, Bq.card - h ≤ (Bq.filter (fun y => ¬ TClose x y)).card := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨i, hi⟩ : ∃ i, x i = -s i := by
      by_contra hne
      push Not at hne
      exact hx'.2 hne
    have hclose : (Bq.filter (fun y => TClose x y)).card ≤ h := by
      have hcard' : (Finset.univ.erase i).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hh, ← hcard']
      apply card_cube_le s hs (Finset.univ.erase i)
      intro y hy
      simp only [Finset.mem_filter, hBq] at hy
      obtain ⟨⟨hyT, hyQ⟩, hxy⟩ := hy
      refine ⟨hT y hyT, hyQ, fun j hj => ?_⟩
      have hji : j = i := by simpa using hj
      subst hji
      have h1 := hxy j
      have h2 := hT y hyT j
      have h3 := hyQ j
      rw [abs_le] at h1 h2
      rcases hs j with h' | h' <;> rw [h'] at hi h3 <;> omega
    have := Finset.card_filter_add_card_filter_not (s := Bq) (fun y => TClose x y)
    omega
  -- count ordered far pairs between the cube and the outside, in both orders
  have hAB : t * (Bq.card - h) ≤ ((A ×ˢ Bq).filter (fun p => ¬ TClose p.1 p.2)).card := by
    have e : ((A ×ˢ Bq).filter (fun p => ¬ TClose p.1 p.2)).card =
        ∑ x ∈ A, (Bq.filter (fun y => ¬ TClose x y)).card := by
      rw [Finset.card_filter (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ¬ TClose p.1 p.2) (A ×ˢ Bq),
        Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter (fun y => ¬ TClose x y) Bq]
    rw [e]
    calc t * (Bq.card - h) = ∑ _x ∈ A, (Bq.card - h) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx => hfar x hx
  have hBA : ((A ×ˢ Bq).filter (fun p => ¬ TClose p.1 p.2)).card =
      ((Bq ×ˢ A).filter (fun p => ¬ TClose p.1 p.2)).card := by
    rw [Finset.card_filter (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ¬ TClose p.1 p.2) (A ×ˢ Bq),
      Finset.card_filter (fun p : (Fin d → ℤ) × (Fin d → ℤ) => ¬ TClose p.1 p.2) (Bq ×ˢ A),
      Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have : TClose x y ↔ TClose y x := ⟨TClose.symm, TClose.symm⟩
    simp only [this]
  have hdisj : Disjoint ((A ×ˢ Bq).filter (fun p => ¬ TClose p.1 p.2))
      ((Bq ×ˢ A).filter (fun p => ¬ TClose p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_product, hA, hBq] at hp hp'
    exact hp.1.1.2 hp'.1.1.2
  have hunion : ((A ×ˢ Bq).filter (fun p => ¬ TClose p.1 p.2)) ∪
      ((Bq ×ˢ A).filter (fun p => ¬ TClose p.1 p.2)) ⊆
      (T ×ˢ T).filter (fun p => ¬ TClose p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, hA, hBq] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨h1.1, h2.1⟩, h3⟩
    · exact ⟨⟨h1.1, h2.1⟩, h3⟩
  have htot := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hBA] at htot
  -- `t ≥ 1`, `t ≤ h - 1`, and `t (h + 1 - t) ≥ h`
  have ht1 : 1 ≤ t := by omega
  have hu : Bq.card - h + t = h + 1 := by omega
  have hprod : h ≤ t * (Bq.card - h) := prod_bound ht1 (by omega) hu
  omega

/- ### Every `q + 1` sites span at least `h` edges -/

/-- For `B = 2c` with `c ≥ 2` and `d ≥ 1`, every `2 ^ d + 1` sites contain at least `2 ^ d`
ordered adjacent pairs of `cubeGraph`, that is at least `2 ^ (d - 1)` edges. -/
theorem cubeGraph_far_pairs {B d : ℕ} (hB : 4 ≤ B) (hd : 1 ≤ d) (S : Finset (CubeSite B d))
    (hS : S.card = 2 ^ d + 1) :
    2 ^ d ≤ ((S ×ˢ S).filter (fun p => (cubeGraph B d).Adj p.1 p.2)).card := by
  classical
  by_cases hclean : ∃ w ∈ S, ∀ x ∈ S, CubeNear B d w x
  · obtain ⟨w, -, hw⟩ := hclean
    have hex : ∀ x : CubeSite B d, ∃ δ : Fin d → ℤ, (x ∈ S → ∀ i, |δ i| ≤ 1) ∧
        (x ∈ S → x - w = ((digitVal B δ : ℤ) : CubeSite B d)) := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨δ, hδ, he⟩ := hw x hx
        exact ⟨δ, fun _ => hδ, fun _ => he⟩
      · exact ⟨0, fun h => absurd h hx, fun h => absurd h hx⟩
    choose δ hδ1 hδ2 using hex
    have hδ : ∀ x ∈ S, (∀ i, |δ x i| ≤ 1) ∧ x - w = ((digitVal B (δ x) : ℤ) : CubeSite B d) :=
      fun x hx => ⟨hδ1 x hx, hδ2 x hx⟩
    have hinj : Set.InjOn δ S := by
      intro x hx y hy hxy
      have h1 := (hδ x hx).2
      have h2 := (hδ y hy).2
      rw [hxy, ← h2] at h1
      exact sub_left_injective h1
    have hiff : ∀ x ∈ S, ∀ y ∈ S, (cubeGraph B d).Adj x y ↔ ¬ TClose (δ x) (δ y) := by
      intro x hx y hy
      rw [cubeGraph_adj_iff, not_iff_not]
      have hyx : y - x = ((digitVal B (δ y) - digitVal B (δ x) : ℤ) : CubeSite B d) := by
        rw [Int.cast_sub, ← (hδ x hx).2, ← (hδ y hy).2]
        ring
      have hl := near_lift hB (hδ x hx).1 (hδ y hy).1
      constructor
      · rintro ⟨ε, hε, he⟩ i
        rw [abs_sub_comm]
        exact hl.mp ⟨ε, hε, hyx ▸ he⟩ i
      · intro hc
        obtain ⟨ε, hε, he⟩ := hl.mpr (fun i => by rw [abs_sub_comm]; exact hc i)
        exact ⟨ε, hε, hyx.trans he⟩
    set T := S.image δ with hTdef
    have hTcard : T.card = 2 ^ d + 1 := by rw [Finset.card_image_of_injOn hinj, hS]
    have hTt : ∀ x ∈ T, ∀ i, |x i| ≤ 1 := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (hδ x hx).1
    have hfarT := ternary_far_pairs hd T hTt hTcard
    have hsub : (T ×ˢ T).filter (fun p => ¬ TClose p.1 p.2) ⊆
        ((S ×ˢ S).filter (fun p => (cubeGraph B d).Adj p.1 p.2)).image (Prod.map δ δ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h1
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp h2
      refine Finset.mem_image.mpr ⟨(x, y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hx, hy⟩, (hiff x hx y hy).mpr ?_⟩
        rw [hx', hy']
        exact h3
      · rw [Prod.map_apply, hx', hy']
    exact hfarT.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  · push Not at hclean
    choose! f hfS hf using hclean
    have hmaps : ∀ w ∈ S, (w, f w) ∈ (S ×ˢ S).filter (fun p => (cubeGraph B d).Adj p.1 p.2) :=
      fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hfS w hw⟩, hf w hw⟩
    have hle : S.card ≤ ((S ×ˢ S).filter (fun p => (cubeGraph B d).Adj p.1 p.2)).card :=
      Finset.card_le_card_of_injOn (fun w => (w, f w)) (fun w hw => hmaps w hw)
        (fun a _ b _ hab => (Prod.mk.inj hab).1)
    omega

/-- Robust independence: deleting fewer than `2 ^ (d - 1)` edges leaves every independent set
with at most `2 ^ d` sites. -/
theorem card_le_of_indep_deleteEdges {B d : ℕ} (hB : 4 ≤ B) (hd : 1 ≤ d)
    (F : Set (Sym2 (CubeSite B d))) (hF : F.ncard < 2 ^ (d - 1)) (S : Finset (CubeSite B d))
    (hS : ((cubeGraph B d).deleteEdges F).IsIndepSet (S : Set (CubeSite B d))) :
    S.card ≤ 2 ^ d := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq (show 2 ^ d + 1 ≤ S.card by omega)
  set P := (S' ×ˢ S').filter (fun p => (cubeGraph B d).Adj p.1 p.2) with hP
  have hPcard : 2 ^ d ≤ P.card := cubeGraph_far_pairs hB hd S' hS'card
  have hFfin : F.Finite := Set.toFinite F
  have himage : P.image (fun p => s(p.1, p.2)) ⊆ hFfin.toFinset := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hadj⟩ := hp
    rw [Set.Finite.mem_toFinset]
    by_contra hnot
    have hne : p.1 ≠ p.2 := (cubeGraph B d).ne_of_adj hadj
    exact hS (Finset.mem_coe.mpr (hS'S h1)) (Finset.mem_coe.mpr (hS'S h2)) hne
      (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot⟩)
  have hfiber : ∀ z ∈ P.image (fun p => s(p.1, p.2)),
      (P.filter (fun p => s(p.1, p.2) = z)).card ≤ 2 := by
    intro z hz
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hz
    calc (P.filter (fun p => s(p.1, p.2) = s(q.1, q.2))).card
        ≤ ({(q.1, q.2), (q.2, q.1)} : Finset _).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases Sym2.eq_iff.mp hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [← h1, ← h2]
          · simp [← h1, ← h2]
      _ ≤ 2 := Finset.card_le_two
  have hmul := Finset.card_le_mul_card_image P 2 hfiber
  have himcard := Finset.card_le_card himage
  rw [← Set.ncard_eq_toFinset_card F hFfin] at himcard
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/- ### The family at radices `4` and `6` -/

/-- The radix-`2c` family, packaged with `q = 2 ^ d`, `m = c ^ d` and `h = 2 ^ (d - 1)`:
`|V| = q * m + 1`, every punctured graph is `m`-colourable, every `q + 1` sites contain at least
`q = 2h` ordered adjacent pairs, and deleting fewer than `h` edges leaves independent sets of size
at most `q`. -/
theorem cube_family {c d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    Fintype.card (CubeSite (2 * c) d) = 2 ^ d * c ^ d + 1 ∧
    (∀ v : CubeSite (2 * c) d, ((cubeGraph (2 * c) d).induce {v}ᶜ).Colorable (c ^ d)) ∧
    (∀ S : Finset (CubeSite (2 * c) d), S.card = 2 ^ d + 1 →
      2 ^ d ≤ ((S ×ˢ S).filter (fun p => (cubeGraph (2 * c) d).Adj p.1 p.2)).card) ∧
    (∀ (F : Set (Sym2 (CubeSite (2 * c) d))) (S : Finset (CubeSite (2 * c) d)),
      F.ncard < 2 ^ (d - 1) →
      ((cubeGraph (2 * c) d).deleteEdges F).IsIndepSet (S : Set (CubeSite (2 * c) d)) →
      S.card ≤ 2 ^ d) :=
  ⟨card_cubeSite c d, fun v => cubeGraph_colorable_delete_vertex (by omega) v,
    fun S hS => cubeGraph_far_pairs (by omega) hd S hS,
    fun F S hF hS => card_le_of_indep_deleteEdges (by omega) hd F hF S hS⟩

/-- Radix `4`: `n = 4 ^ d + 1`, `q = 2 ^ d`, `m = 2 ^ d`, `h = 2 ^ (d - 1)`. -/
theorem cube_family_four {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (CubeSite 4 d) = 2 ^ d * 2 ^ d + 1 ∧
    (∀ v : CubeSite 4 d, ((cubeGraph 4 d).induce {v}ᶜ).Colorable (2 ^ d)) ∧
    (∀ S : Finset (CubeSite 4 d), S.card = 2 ^ d + 1 →
      2 ^ d ≤ ((S ×ˢ S).filter (fun p => (cubeGraph 4 d).Adj p.1 p.2)).card) ∧
    (∀ (F : Set (Sym2 (CubeSite 4 d))) (S : Finset (CubeSite 4 d)),
      F.ncard < 2 ^ (d - 1) →
      ((cubeGraph 4 d).deleteEdges F).IsIndepSet (S : Set (CubeSite 4 d)) → S.card ≤ 2 ^ d) :=
  cube_family (c := 2) le_rfl hd

/-- Radix `6`: `n = 6 ^ d + 1`, `q = 2 ^ d`, `m = 3 ^ d`, `h = 2 ^ (d - 1)`. -/
theorem cube_family_six {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (CubeSite 6 d) = 2 ^ d * 3 ^ d + 1 ∧
    (∀ v : CubeSite 6 d, ((cubeGraph 6 d).induce {v}ᶜ).Colorable (3 ^ d)) ∧
    (∀ S : Finset (CubeSite 6 d), S.card = 2 ^ d + 1 →
      2 ^ d ≤ ((S ×ˢ S).filter (fun p => (cubeGraph 6 d).Adj p.1 p.2)).card) ∧
    (∀ (F : Set (Sym2 (CubeSite 6 d))) (S : Finset (CubeSite 6 d)),
      F.ncard < 2 ^ (d - 1) →
      ((cubeGraph 6 d).deleteEdges F).IsIndepSet (S : Set (CubeSite 6 d)) → S.card ≤ 2 ^ d) :=
  cube_family (c := 3) (by norm_num) hd

/-- For `d ≥ 2` the family is already vertex-critical with no critical edge, through the accepted
criterion `isErdos944_one_of_indep` with `q = 2 ^ d` and `m = c ^ d`. -/
theorem cubeGraph_isErdos944_one {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) :
    _root_.Erdos944.SimpleGraph.IsErdos944 (cubeGraph (2 * c) d) (c ^ d + 1) 1 := by
  refine isErdos944_one_of_indep _ (2 ^ d) (c ^ d) (card_cubeSite c d) ?_
    (fun v => cubeGraph_colorable_delete_vertex (by omega) v)
  intro e S hS
  refine card_le_of_indep_deleteEdges (by omega) (by omega) {e} ?_ S hS
  rw [Set.ncard_singleton]
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/- ### The shapes used by the large-`k` gluing (`Hyp944`, t-344c9c985a) -/

/-- Spanned unordered edges, in the form of the hypothesis of `indep_le_of_edges`
(t-344c9c985a) with `q = 2 ^ d` and `r = 2 ^ (d - 1) - 1`: every `2 ^ d + 1` sites span at least
`2 ^ (d - 1)` edges of `cubeGraph`. -/
theorem cubeGraph_spanned_edges {B d : ℕ} (hB : 4 ≤ B) (hd : 1 ≤ d) (s : Finset (CubeSite B d))
    (hs : s.card = 2 ^ d + 1) :
    2 ^ (d - 1) ≤ ((cubeGraph B d).edgeSet ∩ {e : Sym2 (CubeSite B d) | ∀ x ∈ e, x ∈ s}).ncard := by
  by_contra hlt
  push Not at hlt
  have hind : ((cubeGraph B d).deleteEdges
      ((cubeGraph B d).edgeSet ∩ {e : Sym2 (CubeSite B d) | ∀ x ∈ e, x ∈ s})).IsIndepSet
      (s : Set (CubeSite B d)) := by
    intro x hx y hy _ hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨hG, hnot⟩ := hadj
    refine hnot ⟨hG, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have := card_le_of_indep_deleteEdges hB hd _ hlt s hind
  omega

/-- The three fields of `Hyp944 (cubeGraph (2 * c) d) (2 ^ d) (c ^ d) (2 ^ (d - 1) - 1)`
(t-344c9c985a), stated without importing it: `Nat.card` of the sites is `q * m + 1`, deleting at
most `2 ^ (d - 1) - 1` edges leaves independent sets of size at most `q = 2 ^ d`, and every
punctured graph is `m = c ^ d`-colourable. -/
theorem cube_hyp944_data {c d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    Nat.card (CubeSite (2 * c) d) = 2 ^ d * c ^ d + 1 ∧
    (∀ E : Set (Sym2 (CubeSite (2 * c) d)), E.ncard ≤ 2 ^ (d - 1) - 1 →
      ∀ s : Finset (CubeSite (2 * c) d),
        ((cubeGraph (2 * c) d).deleteEdges E).IsIndepSet (s : Set (CubeSite (2 * c) d)) →
        s.card ≤ 2 ^ d) ∧
    ∀ v : CubeSite (2 * c) d, ((cubeGraph (2 * c) d).induce {v}ᶜ).Colorable (c ^ d) := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; exact card_cubeSite c d, ?_,
    fun v => cubeGraph_colorable_delete_vertex (by omega) v⟩
  intro E hE s hs
  have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  exact card_le_of_indep_deleteEdges (by omega) hd E (by omega) s hs

/-- `cube_hyp944_data` with the radix `B ∈ {4, 6}` displayed: the fields of
`Hyp944 (cubeGraph B d) (2 ^ d) ((B / 2) ^ d) (2 ^ (d - 1) - 1)`. -/
theorem cube_hyp944_data_radix {B d : ℕ} (hB : B = 4 ∨ B = 6) (hd : 1 ≤ d) :
    Nat.card (CubeSite B d) = 2 ^ d * (B / 2) ^ d + 1 ∧
    (∀ E : Set (Sym2 (CubeSite B d)), E.ncard ≤ 2 ^ (d - 1) - 1 →
      ∀ s : Finset (CubeSite B d),
        ((cubeGraph B d).deleteEdges E).IsIndepSet (s : Set (CubeSite B d)) → s.card ≤ 2 ^ d) ∧
    ∀ v : CubeSite B d, ((cubeGraph B d).induce {v}ᶜ).Colorable ((B / 2) ^ d) := by
  rcases hB with rfl | rfl
  · exact cube_hyp944_data (c := 2) le_rfl hd
  · exact cube_hyp944_data (c := 3) (by norm_num) hd

end ErdosSwarm.Erdos944.Cube
