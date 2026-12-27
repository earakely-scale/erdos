import ErdosSwarm.Erdos530FoldBound
import Mathlib.Data.ZMod.Basic

/-!
# Erdős #530 BOUND P9dz: the signature fold bound

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD.md`, §2.1 to §2.3. The definition
`HPerfect` is that of `Erdos530HPerfect`; the greedy cover `exists_packing_cover`, the function
`fold` and `exists_connected_of_not_hPerfect` are those of `Erdos530FoldBound`.

**Setting.** `V` is finite, `p : V → ℤ` is injective, and every edge `uv` of `G` is labelled by its
sum `p u + p v` or by its length `|p u - p v|`. The signature of a vertex set is the set of labels
of the edges of `G` inside it. For one signature the natural numbers `B, g ≥ 1` satisfy `|s - s₁| ≤
B` and `g ∣ s - s₁` for its sums `s`, and `d ≤ B` and `g ∣ d` for its lengths `d`; `q` is any
natural number with `B ≤ g * q`. The choice `q = ⌈B / g⌉` gives the constant `4⌈B / g⌉` of the
paper.

**Lean-checked here:**

* `exists_packing_cover_of_signature`: for one signature, every finite family `F` of vertex sets
  that induce connected subgraphs has a pairwise disjoint subfamily `P` and a set `C` of at most
  `4 * q * |P|` vertices that meets every member of `F`.
* `exists_hPerfect_deletion_of_signatures`: with such data for each signature `σ` that occurs, there
  are pairwise disjoint families `P σ` of minimal non-h-perfect vertex sets of signature `σ`, and a
  set `C` of at most `∑ σ, 4 * q σ * |P σ|` vertices, such that `G` minus `C` is h-perfect. Sets of
  different families may meet.

**The proof.** An edge with a label of the signature keeps the class `{x, s₁ - x}` modulo `g`, so a
connected set lies in one class. A window of length `2 * B` of `fold p s₁` holds at most `4 * q`
vertices of one class. Moving the classes far apart gives a function whose windows each meet only
one class, and the greedy cover of `Erdos530FoldBound` applies to it. For several signatures, take
the union of the covers.

**Not Lean-checked here:** the bound with the exact window counts `w_{σ,O}` of the paper, and the
computations of its §3 and §4. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- The greedy cover when `κ` is constant along edges: only windows cut down to one class of `κ`
have to be counted. -/
theorem exists_packing_cover_of_classes [Fintype V] [DecidableEq V] {ι : Type*}
    {G : SimpleGraph V} {f : V → ℤ} {κ : V → ι} {L : ℤ} {w : ℕ}
    (hL : ∀ u v, G.Adj u v → |f u - f v| ≤ L) (hκ : ∀ u v, G.Adj u v → κ u = κ v) (hL0 : 0 < L)
    (hw : ∀ (r : ℤ) (a : V) (W : Finset V),
      (∀ x ∈ W, κ x = κ a ∧ r - L < f x ∧ f x ≤ r) → W.card ≤ w)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ x, |f x| ≤ K :=
    ⟨∑ x, |f x|, fun x => Finset.single_le_sum (f := fun x => |f x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
  -- `i` numbers the classes, and `M * i` moves them apart.
  let i (x : V) : ℤ := ((Finite.equivFin (Set.range κ) ⟨κ x, x, rfl⟩).val : ℤ)
  have hi : ∀ x y, i x = i y ↔ κ x = κ y := fun x y =>
    (Nat.cast_inj.trans Fin.val_inj).trans
      ((Finite.equivFin (Set.range κ)).apply_eq_iff_eq.trans Subtype.mk_eq_mk)
  let M : ℤ := L + 2 * K
  refine exists_packing_cover (f := fun x => f x + M * i x) (L := L) ?_ hL0 (fun r => ?_) F hF
  · intro u v h
    simpa [(hi u v).2 (hκ u v h)] using hL u v h
  · rcases (Finset.univ.filter fun x =>
      r - L < f x + M * i x ∧ f x + M * i x ≤ r).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · refine hw (r - M * i a) a _ fun x hx => ?_
      obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.1 ha).2
      obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.1 hx).2
      have hfa := abs_le.1 (hK a)
      have hfx := abs_le.1 (hK x)
      have hM : 0 ≤ M := by simp only [M]; linarith
      have hxa : i x = i a := by
        rcases lt_trichotomy (i x) (i a) with h | h | h
        · have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) hM
          rw [mul_add, mul_one] at this
          simp only [M] at *
          linarith
        · exact h
        · have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) hM
          rw [mul_add, mul_one] at this
          simp only [M] at *
          linarith
      rw [hxa] at hx1 hx2
      exact ⟨(hi x a).1 hxa, by linarith, by linarith⟩

/-- At most `q` members of a residue class modulo `g` lie in an interval of length `g * q`. -/
lemma card_class_le {g q : ℕ} (hg : 0 < g) (a c : ℤ) (T : Finset ℤ)
    (hT : ∀ z ∈ T, (g : ℤ) ∣ z - a ∧ c < z ∧ z ≤ c + g * q) : T.card ≤ q := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have h : T ⊆ (Finset.Ioc ((c - a) / g) ((c - a) / g + q)).image fun k => a + g * k := by
    intro z hz
    obtain ⟨⟨k, hk⟩, h1, h2⟩ := hT z hz
    refine Finset.mem_image.2 ⟨k, Finset.mem_Ioc.2 ⟨?_, ?_⟩, by linarith⟩
    · exact Int.ediv_lt_of_lt_mul hg' (by linarith [mul_comm k (g : ℤ)])
    · have : k - q ≤ (c - a) / g := (Int.le_ediv_iff_mul_le hg').2 (by nlinarith)
      linarith
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  simp

/-- The window lemma (SIGFOLD §2.2): a window of length `2 * B` of the fold holds at most `4 * q`
vertices of one orbit `{b, s - b}` modulo `g`. -/
lemma orbit_window_card {p : V → ℤ} (hp : Function.Injective p) {s : ℤ} {B g q : ℕ}
    (hg : 0 < g) (hq : B ≤ g * q) (r b : ℤ) (W : Finset V)
    (hW : ∀ x ∈ W, ((g : ℤ) ∣ p x - b ∨ (g : ℤ) ∣ p x - (s - b)) ∧
      r - 2 * B < fold p s x ∧ fold p s x ≤ r) : W.card ≤ 4 * q := by
  classical
  have hq' : (B : ℤ) ≤ g * q := by exact_mod_cast hq
  let T (a c : ℤ) : Finset ℤ :=
    (W.image p).filter fun z => (g : ℤ) ∣ z - a ∧ c < z ∧ z ≤ c + g * q
  have hT : ∀ a c, (T a c).card ≤ q := fun a c =>
    card_class_le hg a c _ fun z hz => (Finset.mem_filter.1 hz).2
  have h : W.image p ⊆ (T b ((r + s) / 2 - B) ∪ T b (-((r - s) / 2) - 1)) ∪
      (T (s - b) ((r + s) / 2 - B) ∪ T (s - b) (-((r - s) / 2) - 1)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h1, h2, h3⟩ := hW x hx
    unfold fold at h2 h3
    have h4 : ((r + s) / 2 - B < p x ∧ p x ≤ (r + s) / 2 - B + g * q) ∨
        (-((r - s) / 2) - 1 < p x ∧ p x ≤ -((r - s) / 2) - 1 + g * q) := by
      generalize (g : ℤ) * q = t at *
      rcases abs_cases (2 * p x - s) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    simp only [T, Finset.mem_union, Finset.mem_filter, hz, true_and]
    tauto
  rw [← Finset.card_image_of_injective _ hp]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le (T b ((r + s) / 2 - B)) (T b (-((r - s) / 2) - 1))
  have := Finset.card_union_le (T (s - b) ((r + s) / 2 - B)) (T (s - b) (-((r - s) / 2) - 1))
  have := hT b ((r + s) / 2 - B)
  have := hT b (-((r - s) / 2) - 1)
  have := hT (s - b) ((r + s) / 2 - B)
  have := hT (s - b) (-((r - s) / 2) - 1)
  omega

/-- **Result 1, one signature.** Every finite family of connected vertex sets has a pairwise
disjoint subfamily `P` and a cover of at most `4 * q * |P|` vertices, for any `q` with `B ≤ g * q`.
-/
theorem exists_packing_cover_of_signature [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : V → ℤ} (hp : Function.Injective p) {S D : Set ℤ} {s₁ : ℤ} {B g q : ℕ} (hB : 0 < B)
    (hg : 0 < g) (hq : B ≤ g * q)
    (hS : ∀ s ∈ S, |s - s₁| ≤ B ∧ (g : ℤ) ∣ s - s₁) (hD : ∀ d ∈ D, d ≤ B ∧ (g : ℤ) ∣ d)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ 4 * q * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C := by
  refine exists_packing_cover_of_classes (f := fold p s₁) (L := 2 * B)
    (κ := fun x => s((p x : ZMod g), ((s₁ - p x : ℤ) : ZMod g)))
    (abs_fold_sub_le (fun s h => (hS s h).1) (fun d h => (hD d h).1) hG) ?_ (by positivity) ?_ F hF
  · intro u v h
    simp only [Sym2.eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub]
    rcases hG u v h with h | h
    · obtain ⟨k, hk⟩ := (hS _ h).2
      exact .inr ⟨⟨-k, by linarith⟩, ⟨k, by linarith⟩⟩
    · obtain ⟨k, hk⟩ := (dvd_abs _ _).1 (hD _ h).2
      exact .inl ⟨⟨-k, by linarith⟩, ⟨k, by linarith⟩⟩
  · intro r a W hW
    refine orbit_window_card hp hg hq r (p a) W fun x hx => ⟨?_, (hW x hx).2⟩
    have := (hW x hx).1
    simp only [Sym2.eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl ((dvd_sub_comm).1 h)
    · exact .inr ((dvd_sub_comm).1 h)

/-- `U` induces a minimal non-h-perfect subgraph (an "atom" of SIGFOLD). -/
def IsObstruction (G : SimpleGraph V) (U : Finset V) : Prop :=
  ¬ HPerfect (G.induce (U : Set V)) ∧ ∀ A ⊂ U, HPerfect (G.induce (A : Set V))

/-- A vertex set whose induced graph is not h-perfect contains an obstruction. -/
lemma exists_isObstruction [Fintype V] {G : SimpleGraph V} (U : Finset V)
    (hU : ¬ HPerfect (G.induce (U : Set V))) : ∃ A ⊆ U, IsObstruction G A := by
  classical
  obtain ⟨A, hA, hmin⟩ := (Finset.univ.filter fun A : Finset V =>
    A ⊆ U ∧ ¬ HPerfect (G.induce (A : Set V))).exists_minimal
      ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl, hU⟩⟩
  obtain ⟨-, hAU, hA'⟩ := Finset.mem_filter.1 hA
  refine ⟨A, hAU, hA', fun A' h' => ?_⟩
  by_contra h2
  exact h'.2 (hmin (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'.1.trans hAU, h2⟩) h'.1)

/-- Obstructions induce connected subgraphs. -/
lemma IsObstruction.connected [Fintype V] {G : SimpleGraph V} {U : Finset V}
    (h : IsObstruction G U) : (G.induce (U : Set V)).Connected := by
  obtain ⟨A, hAU, hc, hA⟩ := exists_connected_of_not_hPerfect U h.1
  obtain rfl : A = U := by
    by_contra h2
    exact hA (h.2 A (hAU.ssubset_of_ne h2))
  exact hc

/-- Several signatures: `H i` is a graph with the labels of signature `i`, and it connects every
obstruction of class `i`. -/
theorem exists_hPerfect_deletion_of_classes [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {p : V → ℤ} (hp : Function.Injective p) (H : ι → SimpleGraph V)
    {S D : ι → Set ℤ} {s₁ : ι → ℤ} {B g q : ι → ℕ} (hB : ∀ i, 0 < B i) (hg : ∀ i, 0 < g i)
    (hq : ∀ i, B i ≤ g i * q i)
    (hS : ∀ i, ∀ s ∈ S i, |s - s₁ i| ≤ B i ∧ (g i : ℤ) ∣ s - s₁ i)
    (hD : ∀ i, ∀ d ∈ D i, d ≤ B i ∧ (g i : ℤ) ∣ d)
    (hH : ∀ i u v, (H i).Adj u v → p u + p v ∈ S i ∨ |p u - p v| ∈ D i)
    (cls : Finset V → ι)
    (hcls : ∀ U : Finset V, (G.induce (U : Set V)).Connected → IsObstruction G U →
      ((H (cls U)).induce (U : Set V)).Connected) :
    ∃ P : ι → Finset (Finset V), (∀ i, (P i : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ i, ∀ U ∈ P i, cls U = i ∧ IsObstruction G U) ∧
      ∃ C : Finset V, C.card ≤ ∑ i, 4 * q i * (P i).card ∧ HPerfect (G.induce {v | v ∉ C}) := by
  classical
  let F (i : ι) : Finset (Finset V) := Finset.univ.filter fun U =>
    ((H i).induce (U : Set V)).Connected ∧ cls U = i ∧ IsObstruction G U
  choose P hP hd C hC h using fun i => exists_packing_cover_of_signature hp (hB i) (hg i) (hq i)
    (hS i) (hD i) (hH i) (F i) fun U hU => (Finset.mem_filter.1 hU).2.1
  refine ⟨P, hd, fun i U hU => (Finset.mem_filter.1 (hP i hU)).2.2, Finset.univ.biUnion C,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hC i), ?_⟩
  by_contra hn
  have e : {v | v ∉ Finset.univ.biUnion C} =
      ((Finset.univ \ Finset.univ.biUnion C : Finset V) : Set V) := by ext; simp
  rw [e] at hn
  obtain ⟨A, hAC, hA⟩ := exists_isObstruction _ hn
  refine h (cls A) A (Finset.mem_filter.2
    ⟨Finset.mem_univ _, hcls A hA.connected hA, rfl, hA⟩) ?_
  exact Finset.disjoint_left.2 fun x hx hxC =>
    (Finset.mem_sdiff.1 (hAC hx)).2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hxC⟩)

/-- The signature of `U`: the labels of the edges of `G` inside `U`. -/
def signature (G : SimpleGraph V) (l : V → V → ℤ ⊕ ℤ) (U : Set V) : Set (ℤ ⊕ ℤ) :=
  {a | ∃ u ∈ U, ∃ v ∈ U, G.Adj u v ∧ l u v = a}

/-- **Result 2, all signatures** (SIGFOLD §2.3). `l` labels each edge with its sum (`inl`) or its
length (`inr`), and `N` contains the signature of every obstruction. (The image of `signature G l`
on all vertex sets is such an `N`.) Deleting at most `4 * q σ` vertices for each packed obstruction
of signature `σ`, summed over `σ`, leaves an h-perfect graph. -/
theorem exists_hPerfect_deletion_of_signatures [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : V → ℤ} (hp : Function.Injective p) (l : V → V → ℤ ⊕ ℤ)
    (hl : ∀ u v, G.Adj u v → l u v = .inl (p u + p v) ∨ l u v = .inr |p u - p v|)
    (hsymm : ∀ u v, l u v = l v u)
    (N : Finset (Set (ℤ ⊕ ℤ))) (hN : ∀ U, IsObstruction G U → signature G l U ∈ N)
    {s₁ : Set (ℤ ⊕ ℤ) → ℤ} {B g q : Set (ℤ ⊕ ℤ) → ℕ}
    (hB : ∀ σ ∈ N, 0 < B σ ∧ 0 < g σ ∧ B σ ≤ g σ * q σ)
    (hS : ∀ σ ∈ N, ∀ s, .inl s ∈ σ → |s - s₁ σ| ≤ B σ ∧ (g σ : ℤ) ∣ s - s₁ σ)
    (hD : ∀ σ ∈ N, ∀ d : ℤ, .inr d ∈ σ → d ≤ B σ ∧ (g σ : ℤ) ∣ d) :
    ∃ P : Set (ℤ ⊕ ℤ) → Finset (Finset V),
      (∀ σ ∈ N, (P σ : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ σ ∈ N, ∀ U ∈ P σ, signature G l U = σ ∧ IsObstruction G U) ∧
      ∃ C : Finset V, C.card ≤ ∑ σ ∈ N, 4 * q σ * (P σ).card ∧
        HPerfect (G.induce {v | v ∉ C}) := by
  classical
  by_cases hne : N.Nonempty
  swap
  · refine ⟨fun _ => ∅, by simp, by simp, ∅, by simp, ?_⟩
    by_contra hn
    have e : {v : V | v ∉ (∅ : Finset V)} = ((Finset.univ : Finset V) : Set V) := by ext; simp
    rw [e] at hn
    obtain ⟨A, -, hA⟩ := exists_isObstruction _ hn
    exact hne ⟨_, hN A hA⟩
  obtain ⟨σ₀, hσ₀⟩ := hne
  let H (i : N) : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ l u v ∈ i.1
      symm := ⟨fun u v h => ⟨h.1.symm, hsymm u v ▸ h.2⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let cls (U : Finset V) : N :=
    if h : signature G l U ∈ N then ⟨signature G l U, h⟩ else ⟨σ₀, hσ₀⟩
  obtain ⟨P, h1, h2, C, hC, h3⟩ := exists_hPerfect_deletion_of_classes (G := G) hp H
    (S := fun i => {s | (Sum.inl s : ℤ ⊕ ℤ) ∈ i.1})
    (D := fun i => {d | (Sum.inr d : ℤ ⊕ ℤ) ∈ i.1})
    (s₁ := fun i => s₁ i.1) (B := fun i => B i.1) (g := fun i => g i.1) (q := fun i => q i.1)
    (fun i => (hB _ i.2).1) (fun i => (hB _ i.2).2.1) (fun i => (hB _ i.2).2.2)
    (fun i => hS _ i.2) (fun i => hD _ i.2)
    (fun i u v h => (hl u v h.1).imp (fun h' => by simpa [← h'] using h.2)
      (fun h' => by simpa [← h'] using h.2))
    cls (fun U hU hU' => by
      have e : (cls U).1 = signature G l U := by simp [cls, hN U hU']
      convert hU using 1
      ext u v
      simp only [comap_adj, Function.Embedding.subtype_apply, H, e]
      exact ⟨fun h => h.1, fun h => ⟨h, u, u.2, v, v.2, h, rfl⟩⟩)
  refine ⟨fun σ => if h : σ ∈ N then P ⟨σ, h⟩ else ∅, fun σ hσ => ?_, fun σ hσ U hU => ?_, C, ?_,
    h3⟩
  · simpa [hσ] using h1 ⟨σ, hσ⟩
  · simp only [hσ, dite_true] at hU
    obtain ⟨h4, h5⟩ := h2 _ U hU
    exact ⟨by simpa [cls, hN U h5] using congrArg Subtype.val h4, h5⟩
  · refine hC.trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort N]
    exact Finset.sum_congr rfl fun i _ => by simp

end ErdosSwarm.Erdos530HPerfect
