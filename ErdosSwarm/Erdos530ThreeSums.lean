import ErdosSwarm.Erdos530ParityFunctional
import ErdosSwarm.Erdos530SumClasses

/-!
# Erdős #530 BOUND P9dq: graphs whose edges have at most three sums are h-perfect

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/THREE_SUMS.md`. The definitions
`HPerfect` and `walkSum` are those of `Erdos530HPerfect` and `Erdos530ParityFunctional`.

**Lean-checked here:**

* `exists_threeSums_functional`: for distinct `s₁, s₂, s₃` with `s₂ - s₁` and `s₃ - s₁` coprime,
  some antisymmetric `k : ℤ → ℤ → ℤ` has, around every cycle of `threeSums s₁ s₂ s₃`, a sum with the
  parity of the cycle's length and absolute value at most `1`.
* `hPerfect_of_three_sums`: a finite graph whose vertices are distinct integers, and whose edges all
  have their sum in `{s₁, s₂, s₃}`, is h-perfect. This is the Theorem of THREE_SUMS.

**The proof** replaces the embedding in the plane and the Jordan curve theorem of THREE_SUMS §§3–5.
Indices are modulo `3`, and `S = s₁ + s₂ + s₃`. The faces of the honeycomb are the integers `f`, up
to `f ↦ S - f`, and the vertex `x` lies on the faces `x + s₁`, `x + s₂`, `x + s₃`.

1. `I f` is the net number of times the cycle `c` crosses a ray from `f`, written as the sum of
   `ray f` along `c`. The net flow of `c` on the edge `x → sᵢ - x` is `I (x + sᵢ₊₁) - I (x + sᵢ₊₂)`,
   and `I (S - f) = I f` (`cycle_faces`).
2. The faces at the vertices of `c` have values in `{l, l + 1}` for a single `l`. Off `c`, the three
   faces at a vertex have equal values. By coprimality every face has its value in `{l, l + 1}`
   (`cycle_range`).
3. Modulo `2`, the length of `c` is a sum over all `x` of a symmetric polynomial in the three values
   at `x`. The involutions `f ↦ S - f` and `x ↦ sᵢ - x` cancel everything except the values at the
   cone faces `S / 2` and `sᵢ / 2 + sᵢ₊₁` (`cycle_parity`), and exactly two of these four exist,
   `p` and `q` (`exists_cones`).
4. So `k = ray p - ray q` works. The general case follows by splitting into residue classes modulo
   `gcd (s₂ - s₁) (s₃ - s₁)`, with `hPerfect_iff_induce_sums` for the classes that are not
   self-paired.

**Not Lean-checked:** the consequences for #530 stated in THREE_SUMS. No bound for Sidon subsets
changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph

/-- The graph on `ℤ` whose edges are the pairs `u ≠ v` with `u + v ∈ {s₁, s₂, s₃}`. -/
def threeSums (s₁ s₂ s₃ : ℤ) : SimpleGraph ℤ where
  Adj u v := u ≠ v ∧ (u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [add_comm v u]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma threeSums_adj {s₁ s₂ s₃ u v : ℤ} : (threeSums s₁ s₂ s₃).Adj u v ↔
    u ≠ v ∧ (u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃) := Iff.rfl

lemma threeSums_swap (s₁ s₂ s₃ : ℤ) : threeSums s₁ s₃ s₂ = threeSums s₁ s₂ s₃ := by
  ext u v
  simp only [threeSums_adj]
  tauto

namespace ThreeSums
variable {G : SimpleGraph ℤ} {s₁ s₂ s₃ : ℤ}

/-! ### Sums along walks -/

private lemma walkSum_congr {V : Type*} {G : SimpleGraph V} {n m : V → V → ℤ}
    (h : ∀ a b, G.Adj a b → n a b = m a b) {u v : V} (p : G.Walk u v) :
    walkSum n p = walkSum m p := by
  induction p with
  | nil => simp
  | cons h' p ih => rw [walkSum_cons, walkSum_cons, ih, h _ _ h']

private lemma walkSum_sub {V : Type*} {G : SimpleGraph V} (n m : V → V → ℤ) {u v : V}
    (p : G.Walk u v) : walkSum (fun a b => n a b - m a b) p = walkSum n p - walkSum m p := by
  induction p with
  | nil => simp
  | cons h' p ih => rw [walkSum_cons, walkSum_cons, walkSum_cons, ih]; ring

private lemma walkSum_add {V : Type*} {G : SimpleGraph V} (n m : V → V → ℤ) {u v : V}
    (p : G.Walk u v) : walkSum (fun a b => n a b + m a b) p = walkSum n p + walkSum m p := by
  induction p with
  | nil => simp
  | cons h' p ih => rw [walkSum_cons, walkSum_cons, walkSum_cons, ih]; ring

private lemma walkSum_eq_zero {V : Type*} {G : SimpleGraph V} {n : V → V → ℤ} {u v : V}
    (p : G.Walk u v) (h : ∀ a ∈ p.support, ∀ b ∈ p.support, n a b = 0) : walkSum n p = 0 := by
  induction p with
  | nil => simp
  | cons h' p ih =>
    rw [walkSum_cons, h _ (by simp) _ (by simp), zero_add]
    exact ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])

/-! ### The flow of a closed walk -/

/-- One step's contribution to the net flow on the edge `x → s - x`. -/
private def flow (s x a b : ℤ) : ℤ :=
  if a + b = s then (if a = x then 1 else 0) - (if b = x then 1 else 0) else 0

private lemma flow_symm (s x : ℤ) {u v : ℤ} (p : G.Walk u v) :
    walkSum (flow s (s - x)) p = -walkSum (flow s x) p := by
  rw [← zero_sub, ← walkSum_eq_zero (n := fun _ _ => 0) p (by simp), ← walkSum_sub]
  refine walkSum_congr (fun a b _ => ?_) p
  unfold flow
  split_ifs <;> omega

private lemma flow_sum (hG : ∀ u v, G.Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) (x : ℤ) {v : ℤ} (p : G.Walk v v) :
    walkSum (flow s₁ x) p + walkSum (flow s₂ x) p + walkSum (flow s₃ x) p = 0 := by
  have h := walkSum_add_coboundary (fun _ _ => 0) (fun a => if a = x then -1 else 0) p
  rw [walkSum_eq_zero (n := fun _ _ => 0) p (by simp)] at h
  rw [← walkSum_add, ← walkSum_add]
  refine (walkSum_congr (fun a b hab => ?_) p).trans (h.trans (by ring))
  have := hG a b hab
  unfold flow
  split_ifs <;> omega

private lemma flow_far (s : ℤ) {x u v : ℤ} (p : G.Walk u v) (hx : x ∉ p.support) :
    walkSum (flow s x) p = 0 := by
  refine walkSum_eq_zero p fun a ha b hb => ?_
  have h1 : a ≠ x := fun h => hx (h ▸ ha)
  have h2 : b ≠ x := fun h => hx (h ▸ hb)
  simp [flow, h1, h2]

private lemma sum_ite_mem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) :
    (l.map fun d => if d = a then (1 : ℤ) else 0).sum = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2]
    by_cases h : b = a
    · subst h
      simp [hl.1]
    · simp [h, Ne.symm h]

private lemma sum_map_sub' {α : Type*} (l : List α) (g h : α → ℤ) :
    (l.map fun d => g d - h d).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]; ring

private lemma flow_edge {s u v w : ℤ} (h : G.Adj u v) (hs : u + v = s) {c : G.Walk w w}
    (hc : c.IsCycle) : walkSum (flow s u) c =
      (if (⟨(u, v), h⟩ : G.Dart) ∈ c.darts then 1 else 0) -
        (if (⟨(v, u), h.symm⟩ : G.Dart) ∈ c.darts then 1 else 0) := by
  classical
  have hnd : c.darts.Nodup := List.Nodup.of_map _ hc.edges_nodup
  rw [← sum_ite_mem hnd, ← sum_ite_mem hnd, ← sum_map_sub', walkSum]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := d
  have := h.ne
  simp only [flow, Dart.mk.injEq, Prod.mk.injEq]
  split_ifs <;> omega

private lemma flow_abs_le (s x : ℤ) {w : ℤ} {c : G.Walk w w} (hc : c.IsCycle) :
    -1 ≤ walkSum (flow s x) c ∧ walkSum (flow s x) c ≤ 1 := by
  by_cases h : G.Adj x (s - x)
  · rw [flow_edge h (by ring) hc]
    split_ifs <;> simp
  · have : walkSum (flow s x) c = walkSum (fun _ _ => 0) c := by
      refine walkSum_congr (fun a b hab => ?_) c
      unfold flow
      split_ifs with h1 h2 h3 h3
      · rfl
      · exact absurd (by rwa [← h2, ← h1, add_sub_cancel_left]) h
      · exact absurd (by rw [← h3, ← h1, add_sub_cancel_right]; exact hab.symm) h
      · rfl
      · rfl
    rw [this, walkSum_eq_zero c (by simp)]
    simp

private lemma flow_dart {s w : ℤ} {c : G.Walk w w} (hc : c.IsCycle) {d : G.Dart}
    (hd : d ∈ c.darts) (hs : d.fst + d.snd = s) : walkSum (flow s d.fst) c = 1 := by
  have h2 : d.symm ∉ c.darts := fun h =>
    d.symm_ne (List.inj_on_of_nodup_map hc.edges_nodup h hd d.edge_symm)
  rw [flow_edge d.adj hs hc, if_pos hd]
  exact (congrArg _ (if_neg h2)).trans (sub_zero 1)

/-! ### Faces -/

/-- One step's contribution to the winding number about the face `f`. -/
private noncomputable def ray (s₁ s₂ s₃ f a b : ℤ) : ℤ := by
  classical
  exact if a + b = s₁ then (if f - s₂ ≤ a ∧ s₃ - s₂ ∣ a - (f - s₂) then 1 else 0) -
    (if f - s₂ ≤ b ∧ s₃ - s₂ ∣ b - (f - s₂) then 1 else 0) else 0

private lemma ray_mem {d f a : ℤ} (hd : 0 < d) :
    (f ≤ a ∧ d ∣ a - f) ↔ a = f ∨ (f + d ≤ a ∧ d ∣ a - (f + d)) := by
  constructor
  · rintro ⟨h1, t, ht⟩
    rcases eq_or_ne a f with h | h
    · exact .inl h
    · have h0 : 0 < d * t := by omega
      have h1 : 0 < t := pos_of_mul_pos_right h0 hd.le
      have h2 : d * 1 ≤ d * t := mul_le_mul_of_nonneg_left h1 hd.le
      exact .inr ⟨by omega, t - 1, by linear_combination ht⟩
  · rintro (rfl | ⟨h1, t, ht⟩)
    · simp
    · exact ⟨by omega, t + 1, by linear_combination ht⟩

private lemma ray_step (h23 : s₂ < s₃) (f : ℤ) {u v : ℤ} (p : G.Walk u v) :
    walkSum (ray s₁ s₂ s₃ f) p - walkSum (ray s₁ s₂ s₃ (f + (s₃ - s₂))) p =
      walkSum (flow s₁ (f - s₂)) p := by
  rw [← walkSum_sub]
  refine walkSum_congr (fun a b _ => ?_) p
  have key : ∀ a : ℤ, ((if f - s₂ ≤ a ∧ s₃ - s₂ ∣ a - (f - s₂) then 1 else 0 : ℤ) -
      if f + (s₃ - s₂) - s₂ ≤ a ∧ s₃ - s₂ ∣ a - (f + (s₃ - s₂) - s₂) then 1 else 0) =
      if a = f - s₂ then 1 else 0 := by
    intro a
    have h := ray_mem (f := f - s₂) (a := a) (sub_pos.2 h23)
    rw [show f + (s₃ - s₂) - s₂ = f - s₂ + (s₃ - s₂) by ring]
    by_cases h1 : a = f - s₂
    · have h2 : ¬ (f - s₂ + (s₃ - s₂) ≤ a ∧ s₃ - s₂ ∣ a - (f - s₂ + (s₃ - s₂))) :=
        fun h => by omega
      rw [if_pos (h.2 (.inl h1)), if_neg h2, if_pos h1, sub_zero]
    · simp only [h1, false_or] at h
      simp only [h, h1, if_false, sub_self]
  unfold ray flow
  by_cases h : a + b = s₁
  · simp only [if_pos h]
    rw [← key a, ← key b]
    ring
  · simp only [if_neg h, sub_self]

private lemma ray_far {M : ℤ} {u v : ℤ} (p : G.Walk u v) (hM : ∀ a ∈ p.support, a < M) {f : ℤ}
    (hf : M ≤ f - s₂) : walkSum (ray s₁ s₂ s₃ f) p = 0 := by
  refine walkSum_eq_zero p fun a ha b hb => ?_
  have h1 : ¬ f - s₂ ≤ a := by have := hM a ha; omega
  have h2 : ¬ f - s₂ ≤ b := by have := hM b hb; omega
  simp [ray, h1, h2]

/-! ### The face function -/

private lemma eq_of_shifts {α : Type*} {g : ℤ → α} {a b : ℤ} (hab : IsCoprime a b)
    (ha : ∀ x, g (x + a) = g x) (hb : ∀ x, g (x + b) = g x) (x y : ℤ) : g x = g y := by
  obtain ⟨m, n, h⟩ := hab
  have h1 : Function.Periodic g 1 := by
    have := (Function.Periodic.int_mul (f := g) (c := a) ha m).add_period
      (Function.Periodic.int_mul (f := g) (c := b) hb n)
    simpa [h] using this
  have h2 := (h1.int_mul (x - y)) y
  simpa using h2

private lemma face_core {I F₁ F₂ F₃ : ℤ → ℤ} (h23 : s₂ < s₃)
    (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁))
    (hI : ∀ f, I f - I (f + (s₃ - s₂)) = F₁ (f - s₂))
    (a1 : ∀ x, F₁ (s₁ - x) = -F₁ x) (a2 : ∀ x, F₂ (s₂ - x) = -F₂ x)
    (hs : ∀ x, F₁ x + F₂ x + F₃ x = 0) (a3 : ∀ x, F₃ (s₃ - x) = -F₃ x)
    (hfar : ∃ M, ∀ x, M ≤ x → I x = 0 ∧ F₂ x = 0) :
    (∀ x, F₁ x = I (x + s₂) - I (x + s₃)) ∧ (∀ x, F₂ x = I (x + s₃) - I (x + s₁)) ∧
      (∀ x, F₃ x = I (x + s₁) - I (x + s₂)) ∧ ∀ f, I (s₁ + s₂ + s₃ - f) = I f := by
  have e1 : ∀ x, F₁ x = I (x + s₂) - I (x + s₃) := fun x => by
    have := hI (x + s₂)
    rw [show x + s₂ + (s₃ - s₂) = x + s₃ by ring, add_sub_cancel_right] at this
    exact this.symm
  have hD : ∀ x, I (x + (s₃ - s₂) + s₃) - I (x + (s₃ - s₂) + s₁) - F₂ (x + (s₃ - s₂)) =
      I (x + s₃) - I (x + s₁) - F₂ x := fun x => by
    have h1 := hI (x + s₃)
    have h2 := hI (x + s₁)
    have h3 := hs (x + (s₃ - s₂))
    have h4 := hs (s₂ - x)
    have h5 := a1 (s₂ - x)
    have h6 := a2 x
    have h7 := a3 (s₂ - x)
    rw [show x + s₃ + (s₃ - s₂) = x + (s₃ - s₂) + s₃ by ring,
      show x + s₃ - s₂ = x + (s₃ - s₂) by ring] at h1
    rw [show x + s₁ + (s₃ - s₂) = x + (s₃ - s₂) + s₁ by ring,
      show x + s₁ - s₂ = s₁ - (s₂ - x) by ring] at h2
    rw [show s₃ - (s₂ - x) = x + (s₃ - s₂) by ring] at h7
    linarith
  have e2 : ∀ x, F₂ x = I (x + s₃) - I (x + s₁) := fun x => by
    obtain ⟨M, hM⟩ := hfar
    have hn : ∀ n : ℕ, I (x + n * (s₃ - s₂) + s₃) - I (x + n * (s₃ - s₂) + s₁) -
        F₂ (x + n * (s₃ - s₂)) = I (x + s₃) - I (x + s₁) - F₂ x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show x + ((n + 1 : ℕ) : ℤ) * (s₃ - s₂) = x + n * (s₃ - s₂) + (s₃ - s₂) by
          push_cast; ring, hD, ih]
    set n : ℕ := (|M| + |x| + |s₁| + |s₃|).toNat with hndef
    have hn1 : (n : ℤ) = |M| + |x| + |s₁| + |s₃| := by
      rw [hndef]; exact Int.toNat_of_nonneg (by positivity)
    have hn2 : (n : ℤ) * 1 ≤ n * (s₃ - s₂) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have b1 := le_abs_self M
    have b2 := neg_abs_le x
    have b3 := neg_abs_le s₁
    have b4 := neg_abs_le s₃
    have b5 := abs_nonneg s₁
    have b6 := abs_nonneg s₃
    have := hn n
    rw [(hM _ (by omega)).1, (hM _ (by omega)).1, (hM _ (by omega)).2] at this
    omega
  have e3 : ∀ x, F₃ x = I (x + s₁) - I (x + s₂) := fun x => by
    have := hs x
    rw [e1, e2] at this
    omega
  refine ⟨e1, e2, e3, fun f => ?_⟩
  -- the difference is invariant under all shifts, hence constant, and it is odd about `S / 2`
  have key := eq_of_shifts (g := fun f => I (s₁ + s₂ + s₃ - f) - I f) hcop (fun x => ?_)
    (fun x => ?_) f (s₁ + s₂ + s₃ - f)
  · simp only [sub_sub_cancel] at key
    omega
  · have h1 := e3 (x - s₁)
    have h2 := e3 (s₃ - (x - s₁))
    have h3 := a3 (x - s₁)
    rw [show x - s₁ + s₁ = x by ring, show x - s₁ + s₂ = x + (s₂ - s₁) by ring] at h1
    rw [show s₃ - (x - s₁) + s₁ = s₁ + s₂ + s₃ - (x + (s₂ - s₁)) by ring,
      show s₃ - (x - s₁) + s₂ = s₁ + s₂ + s₃ - x by ring] at h2
    change I _ - I _ = I _ - I _
    linarith
  · have h1 := e2 (x - s₁)
    have h2 := e2 (s₂ - (x - s₁))
    have h3 := a2 (x - s₁)
    rw [show x - s₁ + s₁ = x by ring, show x - s₁ + s₃ = x + (s₃ - s₁) by ring] at h1
    rw [show s₂ - (x - s₁) + s₁ = s₁ + s₂ + s₃ - (x + (s₃ - s₁)) by ring,
      show s₂ - (x - s₁) + s₃ = s₁ + s₂ + s₃ - x by ring] at h2
    change I _ - I _ = I _ - I _
    linarith

/-! ### Parity -/

/-- The value of `a` at the fixed point of `x ↦ s - x`, shifted by `t`, if there is one. -/
private def cone (a : ℤ → ZMod 2) (s t : ℤ) : ZMod 2 := if 2 ∣ s then a (s / 2 + t) else 0

private lemma finsum_symm {g : ℤ → ZMod 2} (hg : g.support.Finite) (s : ℤ)
    (h : ∀ x, g (s - x) = g x) : ∑ᶠ x, g x = cone g s 0 := by
  classical
  have hmem : ∀ x, x ∈ hg.toFinset ↔ g x ≠ 0 := fun x => by simp
  rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp)]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  by_cases hs : 2 ∣ s
  · obtain ⟨t, rfl⟩ := hs
    rw [cone, if_pos (Dvd.intro t rfl), Int.mul_ediv_cancel_left t two_ne_zero, add_zero]
    have h0 : ∑ x ∈ hg.toFinset.erase t, g x = 0 := by
      refine Finset.sum_involution (fun x _ => 2 * t - x) (fun x _ => by rw [h, h2])
        (fun x hx _ => ?_) (fun x hx => ?_) (fun x _ => by ring)
      · have := (Finset.mem_erase.1 hx).1
        omega
      · obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hx
        rw [Finset.mem_erase, hmem, h]
        exact ⟨by omega, (hmem x).1 h3⟩
    by_cases ht : t ∈ hg.toFinset
    · rw [← Finset.add_sum_erase _ _ ht, h0, add_zero]
    · rw [Finset.erase_eq_of_notMem ht] at h0
      rw [h0]
      by_contra h
      exact ht ((hmem t).2 (Ne.symm h))
  · rw [cone, if_neg hs]
    refine Finset.sum_involution (fun x _ => s - x) (fun x _ => by rw [h, h2])
      (fun x hx _ => ?_) (fun x hx => ?_) (fun x _ => by ring)
    · omega
    · rw [hmem, h]
      exact (hmem x).1 hx

private lemma finsum_shift (a : ℤ → ZMod 2) (s : ℤ) : ∑ᶠ x, a (x + s) = ∑ᶠ x, a x :=
  finsum_comp_equiv (Equiv.addRight s)

private lemma finsum_faces {a : ℤ → ZMod 2} (ha : a.support.Finite)
    (h : ∀ x, a (s₁ + s₂ + s₃ - x) = a x) :
    ∑ᶠ x, (a (x + s₁) + a (x + s₂) + a (x + s₃) + a (x + s₂) * a (x + s₃) +
      a (x + s₃) * a (x + s₁) + a (x + s₁) * a (x + s₂)) =
      cone a (s₁ + s₂ + s₃) 0 + cone a s₁ s₂ + cone a s₂ s₃ + cone a s₃ s₁ := by
  have fin : ∀ s, (Function.support fun x => a (x + s)).Finite := fun s =>
    ha.preimage (f := fun x => x + s) (add_left_injective s).injOn
  have finm : ∀ s t, (Function.support fun x => a (x + s) * a (x + t)).Finite := fun s t =>
    (fin s).subset fun x hx => left_ne_zero_of_mul hx
  have pair : ∀ r s t, r + s + t = s₁ + s₂ + s₃ →
      ∑ᶠ x, a (x + s) * a (x + t) = cone a r s := by
    intro r s t hr
    have e : ∀ x, a (r - x + s) = a (x + t) := fun x => by
      rw [← h (x + t), ← hr]
      ring_nf
    have e' : ∀ x, a (r - x + t) = a (x + s) := fun x => by
      rw [← h (x + s), ← hr]
      ring_nf
    rw [finsum_symm (finm s t) r fun x => by rw [e, e', mul_comm]]
    unfold cone
    split_ifs with h2
    · obtain ⟨m, rfl⟩ := h2
      have := e m
      rw [show 2 * m - m = m by ring] at this
      rw [Int.mul_ediv_cancel_left m two_ne_zero, add_zero]
      change a (m + s) * a (m + t) = a (m + s)
      rw [← this]
      generalize a (m + s) = y
      revert y
      decide
    · rfl
  rw [finsum_add_distrib, finsum_add_distrib, finsum_add_distrib, finsum_add_distrib,
    finsum_add_distrib, finsum_shift, finsum_shift, finsum_shift, pair s₁ s₂ s₃ rfl,
    pair s₂ s₃ s₁ (by ring), pair s₃ s₁ s₂ (by ring), finsum_symm ha _ h]
  · generalize cone a (s₁ + s₂ + s₃) 0 = y
    have : y + y + y = y := by
      revert y
      decide
    rw [this]
  all_goals
    first
    | exact fin _
    | exact finm _ _
    | skip
  all_goals
    refine Set.Finite.subset (((((fin s₁).union (fin s₂)).union (fin s₃)).union
      (finm s₂ s₃)).union (finm s₃ s₁)) fun x hx => ?_
    simp only [Set.mem_union, Function.mem_support] at hx ⊢
    by_contra hcon
    push Not at hcon
    simp_all

/-- Exactly two of the four possible cone faces exist. -/
private lemma exists_cones (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁)) :
    ∃ p q : ℤ, ∀ a : ℤ → ZMod 2, cone a (s₁ + s₂ + s₃) 0 + cone a s₁ s₂ + cone a s₂ s₃ +
      cone a s₃ s₁ = a p + a q := by
  have hpar : ¬ (2 ∣ s₂ - s₁ ∧ 2 ∣ s₃ - s₁) := fun h => by
    have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' h.1 h.2)
    omega
  unfold cone
  by_cases h1 : 2 ∣ s₁ <;> by_cases h2 : 2 ∣ s₂ <;> by_cases h3 : 2 ∣ s₃
  · exact absurd ⟨by omega, by omega⟩ hpar
  · exact ⟨s₁ / 2 + s₂, s₂ / 2 + s₃, fun a => by
      rw [if_neg (by omega), if_pos h1, if_pos h2, if_neg h3]; ring⟩
  · exact ⟨s₁ / 2 + s₂, s₃ / 2 + s₁, fun a => by
      rw [if_neg (by omega), if_pos h1, if_neg h2, if_pos h3]; ring⟩
  · exact ⟨(s₁ + s₂ + s₃) / 2 + 0, s₁ / 2 + s₂, fun a => by
      rw [if_pos (by omega), if_pos h1, if_neg h2, if_neg h3]; ring⟩
  · exact ⟨s₂ / 2 + s₃, s₃ / 2 + s₁, fun a => by
      rw [if_neg (by omega), if_neg h1, if_pos h2, if_pos h3]; ring⟩
  · exact ⟨(s₁ + s₂ + s₃) / 2 + 0, s₂ / 2 + s₃, fun a => by
      rw [if_pos (by omega), if_neg h1, if_pos h2, if_neg h3]; ring⟩
  · exact ⟨(s₁ + s₂ + s₃) / 2 + 0, s₃ / 2 + s₁, fun a => by
      rw [if_pos (by omega), if_neg h1, if_neg h2, if_pos h3]; ring⟩
  · exact absurd ⟨by omega, by omega⟩ hpar

/-! ### Cycles -/

private lemma mem_tail {w x : ℤ} {c : G.Walk w w} (hc : c.IsCycle) (hx : x ∈ c.support) :
    x ∈ c.support.tail := by
  rw [← Walk.cons_tail_support, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Walk.end_mem_tail_support hc.not_nil
  · exact hx

private lemma flow_vertex (hG : ∀ u v, G.Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
    {w x : ℤ} {c : G.Walk w w} (hc : c.IsCycle) (hx : x ∈ c.support) :
    walkSum (flow s₁ x) c = -1 ∨ walkSum (flow s₂ x) c = -1 ∨ walkSum (flow s₃ x) c = -1 := by
  have h := mem_tail hc hx
  rw [← Walk.map_snd_darts, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  have key : ∀ s, d.fst + d.snd = s → walkSum (flow s d.snd) c = -1 := fun s hs => by
    rw [show d.snd = s - d.fst by omega, flow_symm, flow_dart hc hd hs]
  exact (hG _ _ d.adj).imp (key _) (Or.imp (key _) (key _))

private lemma forall_support {P : ℤ → Prop} {u v : ℤ} (p : G.Walk u v)
    (h : ∀ d ∈ p.darts, P d.fst → P d.snd) (hu : P u) : ∀ x ∈ p.support, P x := by
  induction p with
  | nil => simpa using hu
  | @cons a b _ h' p ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · refine ih (fun d hd => h d (by simp [hd])) ?_ x hx
      exact h ⟨(a, b), h'⟩ (by simp) hu

private lemma exists_bound {w : ℤ} (c : G.Walk w w) : ∃ M, ∀ a ∈ c.support, a < M := by
  obtain ⟨M, hM⟩ := (c.support.toFinset.finite_toSet).bddAbove
  exact ⟨M + 1, fun a ha => Int.lt_add_one_of_le (hM (by simpa using ha))⟩

private lemma cycle_faces (hG : ∀ u v, G.Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ < s₃) (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁))
    {w : ℤ} (c : G.Walk w w) {I : ℤ → ℤ} (hI : ∀ f, I f = walkSum (ray s₁ s₂ s₃ f) c) :
    (∀ x, walkSum (flow s₁ x) c = I (x + s₂) - I (x + s₃)) ∧
      (∀ x, walkSum (flow s₂ x) c = I (x + s₃) - I (x + s₁)) ∧
      (∀ x, walkSum (flow s₃ x) c = I (x + s₁) - I (x + s₂)) ∧
      ∀ f, I (s₁ + s₂ + s₃ - f) = I f := by
  obtain ⟨M, hM⟩ := exists_bound c
  refine face_core h23 hcop (fun f => by rw [hI, hI, ray_step h23]) (fun x => flow_symm ..)
    (fun x => flow_symm ..) (fun x => flow_sum hG h12 h13 h23.ne x c) (fun x => flow_symm ..)
    ⟨max M (M + s₂), fun x hx => ⟨by rw [hI]; exact ray_far c hM (by omega),
      flow_far _ c fun h => by have := hM x h; omega⟩⟩

/-- The face function of a cycle takes at most two values, and they are consecutive. -/
private lemma cycle_range (hG : ∀ u v, G.Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ < s₃) (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁))
    {w : ℤ} {c : G.Walk w w} (hc : c.IsCycle) {I : ℤ → ℤ}
    (hI : ∀ f, I f = walkSum (ray s₁ s₂ s₃ f) c) : ∃ l, ∀ f, I f = l ∨ I f = l + 1 := by
  obtain ⟨e1, e2, e3, hS⟩ := cycle_faces hG h12 h13 h23 hcop c hI
  have b1 := fun x => flow_abs_le s₁ x hc
  have b2 := fun x => flow_abs_le s₂ x hc
  have b3 := fun x => flow_abs_le s₃ x hc
  simp only [e1] at b1
  simp only [e2] at b2
  simp only [e3] at b3
  obtain ⟨l, hl⟩ : ∃ l, (l ≤ I (w + s₁) ∧ I (w + s₁) ≤ l + 1) ∧
      (l ≤ I (w + s₂) ∧ I (w + s₂) ≤ l + 1) ∧ (l ≤ I (w + s₃) ∧ I (w + s₃) ≤ l + 1) := by
    have := b1 w
    have := b2 w
    have := b3 w
    exact ⟨min (I (w + s₁)) (min (I (w + s₂)) (I (w + s₃))), by omega, by omega, by omega⟩
  have hsup := forall_support (P := fun x => (l ≤ I (x + s₁) ∧ I (x + s₁) ≤ l + 1) ∧
      (l ≤ I (x + s₂) ∧ I (x + s₂) ≤ l + 1) ∧ (l ≤ I (x + s₃) ∧ I (x + s₃) ≤ l + 1)) c
    (fun d hd h => by
      have c1 := b1 d.snd
      have c2 := b2 d.snd
      have c3 := b3 d.snd
      have hf := fun s hs => flow_dart (s := s) hc hd hs
      rcases hG _ _ d.adj with hs | hs | hs
      · have h0 := hf _ hs
        have h1 := hS (d.fst + s₂)
        have h2 := hS (d.fst + s₃)
        rw [e1] at h0
        rw [show s₁ + s₂ + s₃ - (d.fst + s₂) = d.snd + s₃ by omega] at h1
        rw [show s₁ + s₂ + s₃ - (d.fst + s₃) = d.snd + s₂ by omega] at h2
        omega
      · have h0 := hf _ hs
        have h1 := hS (d.fst + s₁)
        have h2 := hS (d.fst + s₃)
        rw [e2] at h0
        rw [show s₁ + s₂ + s₃ - (d.fst + s₁) = d.snd + s₃ by omega] at h1
        rw [show s₁ + s₂ + s₃ - (d.fst + s₃) = d.snd + s₁ by omega] at h2
        omega
      · have h0 := hf _ hs
        have h1 := hS (d.fst + s₁)
        have h2 := hS (d.fst + s₂)
        rw [e3] at h0
        rw [show s₁ + s₂ + s₃ - (d.fst + s₁) = d.snd + s₂ by omega] at h1
        rw [show s₁ + s₂ + s₃ - (d.fst + s₂) = d.snd + s₁ by omega] at h2
        omega) hl
  refine ⟨l, fun f => ?_⟩
  have key := eq_of_shifts (g := fun f => I f = l ∨ I f = l + 1) hcop (fun x => ?_) (fun x => ?_)
    f (w + s₁)
  · refine key.mpr ?_
    omega
  · have r1 : x - s₁ + s₁ = x := by ring
    have r2 : x - s₁ + s₂ = x + (s₂ - s₁) := by ring
    by_cases hx : x - s₁ ∈ c.support
    · have := hsup _ hx
      rw [r1, r2] at this
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    · have := flow_far s₃ c hx
      rw [e3, r1, r2] at this
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
  · have r1 : x - s₁ + s₁ = x := by ring
    have r2 : x - s₁ + s₃ = x + (s₃ - s₁) := by ring
    by_cases hx : x - s₁ ∈ c.support
    · have := hsup _ hx
      rw [r1, r2] at this
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    · have := flow_far s₂ c hx
      rw [e2, r1, r2] at this
      exact propext ⟨fun _ => by omega, fun _ => by omega⟩

private lemma cast_ne {a b : ℤ} (h : a - b = -1) : (a : ZMod 2) ≠ b := fun h' => by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).1 h'
  push_cast at this
  omega

/-- The length of a cycle, modulo `2`, as a sum over the cone faces. -/
private lemma cycle_parity (hG : ∀ u v, G.Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ < s₃) (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁))
    {w : ℤ} {c : G.Walk w w} (hc : c.IsCycle) {I : ℤ → ℤ}
    (hI : ∀ f, I f = walkSum (ray s₁ s₂ s₃ f) c) {a : ℤ → ZMod 2} (ha : ∀ f, a f = (I f : ZMod 2)) :
    (c.length : ZMod 2) =
      cone a (s₁ + s₂ + s₃) 0 + cone a s₁ s₂ + cone a s₂ s₃ + cone a s₃ s₁ := by
  classical
  obtain ⟨e1, e2, e3, hS⟩ := cycle_faces hG h12 h13 h23 hcop c hI
  have hfin : a.support.Finite := by
    obtain ⟨M, hM⟩ := exists_bound c
    refine (Set.finite_Icc (s₁ + s₂ + s₃ - (M + s₂)) (M + s₂)).subset fun f hf => ?_
    have h0 : ∀ f, M + s₂ ≤ f → I f = 0 := fun f hf => by
      rw [hI]
      exact ray_far c hM (by omega)
    rw [Function.mem_support, ha] at hf
    by_contra hcon
    rw [Set.mem_Icc, not_and_or] at hcon
    rcases hcon with h | h
    · exact hf (by rw [← hS, h0 _ (by omega), Int.cast_zero])
    · exact hf (by rw [h0 _ (by omega), Int.cast_zero])
  rw [← finsum_faces hfin fun x => by rw [ha, ha, hS]]
  have hval : ∀ x, a (x + s₁) + a (x + s₂) + a (x + s₃) + a (x + s₂) * a (x + s₃) +
      a (x + s₃) * a (x + s₁) + a (x + s₁) * a (x + s₂) =
      if x ∈ c.support.tail.toFinset then 1 else 0 := fun x => by
    have z1 : ∀ a b c : ZMod 2, a ≠ b ∨ b ≠ c ∨ c ≠ a →
      a + b + c + b * c + c * a + a * b = 1 := by decide
    have z2 : ∀ a : ZMod 2, a + a + a + a * a + a * a + a * a = 0 := by decide
    by_cases hx : x ∈ c.support
    · rw [if_pos (List.mem_toFinset.2 (mem_tail hc hx))]
      refine z1 _ _ _ ?_
      have h := flow_vertex hG hc hx
      rw [e1, e2, e3] at h
      rw [ha, ha, ha]
      rcases h with h | h | h
      · exact .inr (.inl (cast_ne h))
      · exact .inr (.inr (cast_ne h))
      · exact .inl (cast_ne h)
    · rw [if_neg fun h => hx (List.mem_of_mem_tail (List.mem_toFinset.1 h))]
      have h1 := flow_far s₂ c hx
      have h2 := flow_far s₃ c hx
      rw [e2] at h1
      rw [e3] at h2
      rw [ha, ha, ha, show I (x + s₂) = I (x + s₁) by omega, show I (x + s₃) = I (x + s₁) by omega]
      exact z2 _
  rw [finsum_congr hval, finsum_eq_sum_of_support_subset _ (s := c.support.tail.toFinset)
    fun x hx => by
      by_contra h
      exact hx (if_neg h), Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const,
    List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  simp

private lemma ray_anti (f a b : ℤ) : ray s₁ s₂ s₃ f b a = -ray s₁ s₂ s₃ f a b := by
  unfold ray
  rw [add_comm b a]
  by_cases h : a + b = s₁
  · simp only [if_pos h]
    ring
  · simp only [if_neg h, neg_zero]

private lemma exists_functional_of_lt (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ < s₃)
    (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁)) :
    ∃ k : ℤ → ℤ → ℤ, (∀ u v, k v u = -k u v) ∧
      ∀ w (c : (threeSums s₁ s₂ s₃).Walk w w), c.IsCycle →
        (walkSum k c - c.length) % 2 = 0 ∧ |walkSum k c| ≤ 1 := by
  obtain ⟨p, q, hpq⟩ := exists_cones hcop
  refine ⟨fun u v => ray s₁ s₂ s₃ p u v - ray s₁ s₂ s₃ q u v, fun u v => ?_, fun w c hc => ?_⟩
  · simp only [ray_anti _ u v]
    ring
  · have hG : ∀ u v, (threeSums s₁ s₂ s₃).Adj u v → u + v = s₁ ∨ u + v = s₂ ∨ u + v = s₃ :=
      fun _ _ h => h.2
    rw [walkSum_sub]
    constructor
    · have h := cycle_parity hG h12 h13 h23 hcop hc (fun _ => rfl) (fun _ => rfl)
      rw [hpq] at h
      have h' : ((walkSum (ray s₁ s₂ s₃ p) c + walkSum (ray s₁ s₂ s₃ q) c - c.length : ℤ) :
          ZMod 2) = 0 := by
        push_cast
        rw [h, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
      push_cast at h'
      omega
    · obtain ⟨l, hl⟩ := cycle_range hG h12 h13 h23 hcop hc (fun _ => rfl)
      rw [abs_le]
      have h1 := hl p
      have h2 := hl q
      omega

end ThreeSums

/-- **The parity functional of THREE_SUMS §§4–5.** If `s₂ - s₁` and `s₃ - s₁` are coprime, some
antisymmetric `k` has, around every cycle of `threeSums s₁ s₂ s₃`, a sum with the parity of the
cycle's length and absolute value at most `1`. -/
theorem exists_threeSums_functional {s₁ s₂ s₃ : ℤ} (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁)) :
    ∃ k : ℤ → ℤ → ℤ, (∀ u v, k v u = -k u v) ∧
      ∀ w (c : (threeSums s₁ s₂ s₃).Walk w w), c.IsCycle →
        (walkSum k c - c.length) % 2 = 0 ∧ |walkSum k c| ≤ 1 := by
  rcases lt_or_gt_of_ne h23 with h | h
  · exact ThreeSums.exists_functional_of_lt h12 h13 h hcop
  · rw [← threeSums_swap]
    exact ThreeSums.exists_functional_of_lt h13 h12 h hcop.symm

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℤ} {s₁ s₂ s₃ : ℤ}

/-- The coprime case of `hPerfect_of_three_sums`. -/
private theorem hPerfect_of_coprime (hf : Function.Injective f) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) (hcop : IsCoprime (s₂ - s₁) (s₃ - s₁))
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₂ ∨ f u + f v = s₃) : HPerfect G := by
  obtain ⟨k, hk, hc⟩ := exists_threeSums_functional h12 h13 h23 hcop
  let φ : G →g threeSums s₁ s₂ s₃ := ⟨f, fun {u v} h => ⟨hf.ne h.ne, hG u v h⟩⟩
  have hmap : ∀ u v (c : G.Walk u v),
      walkSum k (c.map φ) = walkSum (fun a b => k (f a) (f b)) c := fun u v c => by
    induction c with
    | nil => simp
    | cons h p ih => rw [Walk.map_cons, walkSum_cons, walkSum_cons, ih]; rfl
  refine hPerfect_of_parity_functional (fun a b => k (f a) (f b)) (fun u v _ => hk _ _)
    (fun v c h => ?_) fun v c h => ?_
  · have := (hc _ (c.map φ) (h.map hf)).1
    rwa [hmap, Walk.length_map] at this
  · have := (hc _ (c.map φ) (h.map hf)).2
    rwa [hmap] at this

/-- One residue class of the self-paired part. -/
private theorem hPerfect_of_class (hf : Function.Injective f) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) {g a b ρ : ℤ} (hg : g ≠ 0) (ha : s₂ - s₁ = a * g) (hb : s₃ - s₁ = b * g)
    (hab : IsCoprime a b) (hρ : g ∣ 2 * ρ - s₁) (hv : ∀ v, g ∣ f v - ρ)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₂ ∨ f u + f v = s₃) : HPerfect G := by
  obtain ⟨t, ht⟩ := hρ
  choose m hm using hv
  refine hPerfect_of_coprime (f := m) (s₁ := -t) (s₂ := a - t) (s₃ := b - t) (fun u v h => hf ?_)
    (fun h => h12 ?_) (fun h => h13 ?_) (fun h => h23 ?_) (by simpa using hab) fun u v h => ?_
  · have h1 := hm u
    rw [h, ← hm v] at h1
    omega
  · have : a = 0 := by omega
    rw [this] at ha
    omega
  · have : b = 0 := by omega
    rw [this] at hb
    omega
  · have : a = b := by omega
    rw [this] at ha
    omega
  · refine (hG u v h).imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_) <;>
      refine mul_left_cancel₀ hg ?_
    · linear_combination h - hm u - hm v - ht
    · linear_combination h - hm u - hm v - ht + ha
    · linear_combination h - hm u - hm v - ht + hb

private theorem hPerfect_of_isEmpty [IsEmpty V] : HPerfect G :=
  hPerfect_of_coloring_bool (Coloring.mk isEmptyElim fun {v} => isEmptyElim v)

/-- **THREE_SUMS.** A finite graph whose vertices are distinct integers `f v`, and whose edges `uv`
all have `f u + f v ∈ {s₁, s₂, s₃}`, is h-perfect. -/
theorem hPerfect_of_three_sums (hf : Function.Injective f) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₂ ∨ f u + f v = s₃) : HPerfect G := by
  obtain ⟨g, a, b, hg0, hab, ha, hb⟩ : ∃ g a b : ℤ, g ≠ 0 ∧ IsCoprime a b ∧ s₂ - s₁ = a * g ∧
      s₃ - s₁ = b * g := by
    have hpos : 0 < Int.gcd (s₂ - s₁) (s₃ - s₁) := Int.gcd_pos_of_ne_zero_left _ (by omega)
    obtain ⟨a, b, h, ha, hb⟩ := Int.exists_gcd_one hpos
    exact ⟨_, a, b, by exact_mod_cast hpos.ne', Int.isCoprime_iff_gcd_eq_one.2 h, ha, hb⟩
  rw [hPerfect_iff_induce_sums (S := {s₁, s₂, s₃}) (f := f) (s₀ := s₁) (g := g)
    (fun u v h => hG u v h) (by
      rintro s (rfl | rfl | rfl)
      · simp
      · exact ⟨a, by rw [ha, mul_comm]⟩
      · exact ⟨b, by rw [hb, mul_comm]⟩)]
  set W : Set V := {v | g ∣ 2 * f v - s₁} with hW
  have hsum : ∀ u v, G.Adj u v → g ∣ f u + f v - s₁ := fun u v h => by
    rcases hG u v h with h | h | h <;> rw [h]
    · simp
    · exact ⟨a, by rw [ha, mul_comm]⟩
    · exact ⟨b, by rw [hb, mul_comm]⟩
  rcases isEmpty_or_nonempty W with hE | ⟨⟨r, hr⟩⟩
  · exact hPerfect_of_isEmpty
  refine HPerfect.of_clique_cover (A := {v : W | g ∣ f v - f r}) (B := {v : W | ¬ g ∣ f v - f r})
    (by ext v; simp [em]) (fun a ha => absurd ha.1 ha.2) ?_ ?_ ?_
  · rintro u ⟨hu, -⟩ v ⟨hv, -⟩ huv
    refine hv ?_
    have h1 : g ∣ f u + f v - s₁ := hsum _ _ huv
    have h2 : g ∣ 2 * f r - s₁ := hr
    have h3 : g ∣ f u - f r := hu
    have := dvd_sub (dvd_sub h1 h2) h3
    rwa [show f u + f v - s₁ - (2 * f r - s₁) - (f u - f r) = f v - f r by ring] at this
  · exact hPerfect_of_class (f := fun v => f v.1.1)
      (hf.comp (Subtype.val_injective.comp Subtype.val_injective)) h12 h13 h23 hg0 ha hb hab hr
      (fun v => v.2) fun u v h => hG _ _ h
  · rcases isEmpty_or_nonempty {v : W | ¬ g ∣ f v - f r} with hE | ⟨⟨⟨q, hq⟩, hqr⟩⟩
    · exact hPerfect_of_isEmpty
    refine hPerfect_of_class (f := fun v => f v.1.1)
      (hf.comp (Subtype.val_injective.comp Subtype.val_injective)) h12 h13 h23 hg0 ha hb hab hq
      (fun v => ?_) fun u v h => hG _ _ h
    obtain ⟨⟨v, hv⟩, hvr⟩ := v
    obtain ⟨i, hi⟩ : g ∣ 2 * f r - s₁ := hr
    obtain ⟨j, hj⟩ : g ∣ 2 * f q - s₁ := hq
    obtain ⟨l, hl⟩ : g ∣ 2 * f v - s₁ := hv
    -- in the second class the quotients have parity opposite to that of `r`
    have odd : ∀ x n, 2 * f x - s₁ = g * n → ¬ g ∣ f x - f r → (n - i) % 2 = 1 := by
      intro x n hn hx
      by_contra hcon
      obtain ⟨e, he⟩ : 2 ∣ n - i := by omega
      exact hx ⟨e, by
        refine mul_left_cancel₀ two_ne_zero ?_
        linear_combination hn - hi + g * he⟩
    have h1 := odd q j hj hqr
    have h2 := odd v l hl hvr
    obtain ⟨e, he⟩ : 2 ∣ l - j := by omega
    exact ⟨e, by
      refine mul_left_cancel₀ two_ne_zero ?_
      linear_combination hl - hj + g * he⟩

/-- A concrete case: the sites `1, -1, 2, -2, 3` with the sums `0, 1, 4` give a `5`-cycle. -/
example : HPerfect (cycleGraph 5) :=
  hPerfect_of_three_sums (f := ![1, -1, 2, -2, 3]) (s₁ := 0) (s₂ := 1) (s₃ := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end ErdosSwarm.Erdos530HPerfect
