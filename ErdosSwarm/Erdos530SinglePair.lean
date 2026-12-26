import ErdosSwarm.Erdos530OnePair
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One-pair graphs split at the innermost rung in Erdős #530

This formalises the graph structure in
`experiments/erdos530/upper-marginal-sharp/terminal/SINGLE_PAIR.md`. Let `G` be a
graph on the integers in which every edge has length `d > 0` or sum `s`. When
`2 * c = s`, a rung is an edge joining `c - i * d` to `c + i * d` with `i ≥ 1`.

* `colorable_of_no_rung` covers "Residue classes" and the first sentence of
  "The innermost rung": with no rung, `G` is 2-colourable.
* `inner_union_outer`, `inner_inter_outer`, `no_cross`, `colorable_outer` and
  `inner_cases` cover the split at the least rung index `j`. The pieces meet in
  the two ends of that rung, no edge joins their private parts, the outer piece
  is 2-colourable, and the inner piece is 2-colourable or a cycle of length
  `2 * j + 1`.

`colorable_outer` and the part of `colorable_of_no_rung` away from the midpoint's
residue class use `Erdos530OnePair.colorable_two_of_pair`. The h-perfection of
such finite graphs is not proved here, and no Sidon bound changes.
-/

namespace ErdosSwarm.Erdos530SinglePair

open SimpleGraph

/-- Every edge has length `d` or sum `s`. -/
def Supported (d s : ℤ) (G : SimpleGraph ℤ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → |x - y| = d ∨ x + y = s

/-- The sites `c + i * d` with `|i| ≤ j`. -/
def inner (c d : ℤ) (j : ℕ) : Set ℤ := {x | ∃ i : ℤ, |i| ≤ j ∧ x = c + i * d}

/-- All sites except `c + i * d` with `|i| < j`. -/
def outer (c d : ℤ) (j : ℕ) : Set ℤ := {x | ∀ i : ℤ, |i| < j → x ≠ c + i * d}

variable {d s c : ℤ} {G : SimpleGraph ℤ} {j : ℕ}

/-- After dropping the edges at the midpoint, `colorable_two_of_pair` applies. -/
theorem exists_color_off_mid (hd : 0 < d) (hG : Supported d s G) (hc : 2 * c = s) :
    ∃ κ : ℤ → Fin 2, ∀ ⦃x y⦄, G.Adj x y → x ≠ c → y ≠ c → κ x ≠ κ y := by
  let H : SimpleGraph ℤ :=
    { Adj := fun x y => G.Adj x y ∧ x ≠ c ∧ y ≠ c
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  obtain ⟨κ⟩ := Erdos530OnePair.colorable_two_of_pair H s d hd
    (fun x y h => (hG h.1).symm) (fun x y h e => h.2.1 (by omega))
  exact ⟨κ, fun x y h hx hy => κ.valid (show H.Adj x y from ⟨h, hx, hy⟩)⟩

/-- An edge at the site of index `a` ends at index `a ± 1` or `-a`. -/
theorem adj_index (hd : 0 < d) (hG : Supported d s G) (hc : 2 * c = s) {a y : ℤ}
    (h : G.Adj (c + a * d) y) :
    y = c + (a + 1) * d ∨ y = c + (a - 1) * d ∨ y = c + (-a) * d := by
  rcases hG h with h | h
  · rcases (abs_eq hd.le).mp h with h | h
    · right; left; linarith
    · left; linarith
  · right; right; linarith

/-- Site indices are determined by the site. -/
theorem index_inj (hd : 0 < d) {a b : ℤ} (h : c + a * d = c + b * d) : a = b :=
  mul_right_cancel₀ hd.ne' (by linarith)

/-- With no rung, the graph is 2-colourable. -/
theorem colorable_of_no_rung (hd : 0 < d) (hG : Supported d s G)
    (h : ∀ c : ℤ, 2 * c = s → ∀ i : ℕ, 1 ≤ i → ¬ G.Adj (c - i * d) (c + i * d)) :
    G.Colorable 2 := by
  by_cases hs : ∃ c, 2 * c = s
  swap
  · exact Erdos530OnePair.colorable_two_of_pair G s d hd (fun x y e => (hG e).symm)
      (fun x _ _ e => hs ⟨x, e⟩)
  obtain ⟨c, hc⟩ := hs
  have norung : ∀ a : ℤ, ¬ G.Adj (c + a * d) (c + (-a) * d) := by
    intro a e
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
      refine h c hc n (by omega) ?_
      rw [← hn]
      convert e using 1
      ring
    · exact e.ne (by ring)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ha.le
      refine h c hc n (by omega) ?_
      rw [← hn]
      convert e.symm using 1
      ring
  obtain ⟨κ, hκ⟩ := exists_color_off_mid hd hG hc
  classical
  let col : ℤ → Fin 2 := fun x =>
    if d ∣ x - c then (if (x - c) / d % 2 = 0 then 0 else 1) else κ x
  have hcol : ∀ a : ℤ, col (c + a * d) = if a % 2 = 0 then 0 else 1 := by
    intro a
    have e : c + a * d - c = a * d := by ring
    simp only [col, e, dvd_mul_left, if_true, Int.mul_ediv_cancel _ hd.ne']
  have key : ∀ (a y : ℤ), G.Adj (c + a * d) y → col (c + a * d) ≠ col y := by
    intro a y e
    rcases adj_index hd hG hc e with rfl | rfl | rfl
    · rw [hcol, hcol]; split_ifs <;> omega
    · rw [hcol, hcol]; split_ifs <;> omega
    · exact (norung a e).elim
  refine ⟨Coloring.mk col fun {x y} e => ?_⟩
  by_cases hx : d ∣ x - c
  · obtain ⟨a, ha⟩ := hx
    obtain rfl : x = c + a * d := by linarith
    exact key a y e
  by_cases hy : d ∣ y - c
  · obtain ⟨a, ha⟩ := hy
    obtain rfl : y = c + a * d := by linarith
    exact (key a x e.symm).symm
  simp only [col, hx, hy, if_false]
  exact hκ e (by rintro rfl; simp at hx) (by rintro rfl; simp at hy)

/-- The outer piece is 2-colourable. -/
theorem colorable_outer (hd : 0 < d) (hG : Supported d s G) (hc : 2 * c = s)
    (hj : 1 ≤ j) : (G.induce (outer c d j)).Colorable 2 := by
  obtain ⟨κ, hκ⟩ := exists_color_off_mid hd hG hc
  have hne : ∀ x : outer c d j, (x : ℤ) ≠ c := fun x => by
    simpa using x.2 0 (by simpa using Nat.pos_of_ne_zero (by omega))
  exact ⟨Coloring.mk (fun x => κ x) fun {x y} e => hκ e (hne x) (hne y)⟩

/-- The two pieces cover the integers. -/
theorem inner_union_outer : inner c d j ∪ outer c d j = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h : ∃ i : ℤ, |i| < j ∧ x = c + i * d
  · obtain ⟨i, hi, hx⟩ := h
    exact Or.inl ⟨i, hi.le, hx⟩
  · exact Or.inr fun i hi hx => h ⟨i, hi, hx⟩

/-- The two pieces meet exactly in the ends of the rung of index `j`. -/
theorem inner_inter_outer (hd : 0 < d) (_hj : 1 ≤ j) :
    inner c d j ∩ outer c d j = {c - j * d, c + j * d} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ho⟩
    have h1 : ¬ |i| < j := fun h => ho i h rfl
    rcases (abs_eq (by omega : (0 : ℤ) ≤ j)).mp (le_antisymm hi (not_lt.mp h1)) with e | e
    · right; rw [e]
    · left; rw [e]; ring
  · have out : ∀ a : ℤ, |a| = j → c + a * d ∈ inner c d j ∧ c + a * d ∈ outer c d j :=
      fun a ha => ⟨⟨a, ha.le, rfl⟩, fun i hi e => by
        rw [index_inj hd e] at ha; omega⟩
    rintro (rfl | rfl)
    · have := out (-j) (by simp)
      rwa [show c + -(j : ℤ) * d = c - j * d by ring] at this
    · exact out j (by simp)

/-- No edge joins the private parts of the two pieces. -/
theorem no_cross (hd : 0 < d) (hG : Supported d s G) (hc : 2 * c = s) {x y : ℤ}
    (hx : x ∈ inner c d j \ outer c d j) (hy : y ∈ outer c d j \ inner c d j) :
    ¬ G.Adj x y := by
  intro e
  have hx' : ∃ i : ℤ, |i| < j ∧ x = c + i * d := by
    by_contra h
    exact hx.2 fun i hi he => h ⟨i, hi, he⟩
  obtain ⟨i, hi, rfl⟩ := hx'
  rw [abs_lt] at hi
  rcases adj_index hd hG hc e with rfl | rfl | rfl
  · exact hy.2 ⟨i + 1, by rw [abs_le]; omega, rfl⟩
  · exact hy.2 ⟨i - 1, by rw [abs_le]; omega, rfl⟩
  · exact hy.2 ⟨-i, by rw [abs_le]; omega, rfl⟩

/-- If `j` is the least rung index, the inner piece is 2-colourable or an odd cycle. -/
theorem inner_cases (hd : 0 < d) (hG : Supported d s G) (hc : 2 * c = s) (hj : 1 ≤ j)
    (hr : G.Adj (c - j * d) (c + j * d))
    (hmin : ∀ i : ℕ, 1 ≤ i → i < j → ¬ G.Adj (c - i * d) (c + i * d)) :
    (G.induce (inner c d j)).Colorable 2 ∨
      Nonempty (G.induce (inner c d j) ≃g cycleGraph (2 * j + 1)) := by
  -- the only possible edges are the path steps and the rung of index `j`
  have hadj : ∀ a b : ℤ, |a| ≤ j → |b| ≤ j → G.Adj (c + a * d) (c + b * d) →
      b = a + 1 ∨ a = b + 1 ∨ (a = -j ∧ b = j) ∨ (a = j ∧ b = -j) := by
    intro a b ha hb e
    rw [abs_le] at ha hb
    rcases adj_index hd hG hc e with h | h | h
    · exact Or.inl (index_inj hd h)
    · have := index_inj hd h; omega
    · obtain rfl := index_inj hd h
      by_contra hne
      rcases lt_trichotomy a 0 with h0 | rfl | h0
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
        refine hmin n (by omega) (by omega) ?_
        rw [← hn]
        convert e using 1
        ring
      · exact e.ne (by ring)
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0.le
        refine hmin n (by omega) (by omega) ?_
        rw [← hn]
        convert e.symm using 1
        ring
  by_cases hall : ∀ a : ℤ, -j ≤ a → a < j → G.Adj (c + a * d) (c + (a + 1) * d)
  · right
    let f : Fin (2 * j + 1) → inner c d j := fun k =>
      ⟨c + ((k : ℤ) - j) * d, (k : ℤ) - j, by rw [abs_le]; omega, rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro u v h
        have := index_inj hd (congrArg Subtype.val h)
        exact Fin.ext (by omega)
      · rintro ⟨x, i, hi, rfl⟩
        rw [abs_le] at hi
        refine ⟨⟨(i + j).toNat, by omega⟩, Subtype.ext ?_⟩
        have : (((i + j).toNat : ℕ) : ℤ) - j = i := by omega
        simp only [f, this]
    have hiff : ∀ u v : Fin (2 * j + 1), G.Adj (f u : ℤ) (f v) ↔
        (cycleGraph (2 * j + 1)).Adj u v := by
      have hsub : ∀ u v : Fin (2 * j + 1), (u - v).val = 1 ↔
          u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = 2 * j) := by
        intro u v
        have hu := u.2
        have hv := v.2
        rcases le_or_gt v u with h | h
        · rw [Fin.coe_sub_iff_le.mpr h]
          rw [Fin.le_def] at h
          omega
        · rw [Fin.coe_sub_iff_lt.mpr h]
          rw [Fin.lt_def] at h
          omega
      intro u v
      rw [cycleGraph_adj', hsub, hsub]
      have hu := u.2
      have hv := v.2
      constructor
      · intro e
        have := hadj _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega) e
        omega
      · have up : ∀ p q : Fin (2 * j + 1), p.val = q.val + 1 → G.Adj (f q : ℤ) (f p) := by
          intro p q hpq
          have hp := p.2
          have := hall ((q : ℤ) - j) (by omega) (by omega)
          rwa [show (q : ℤ) - j + 1 = (p : ℤ) - j by omega] at this
        have wrap : ∀ p q : Fin (2 * j + 1), p.val = 0 → q.val = 2 * j →
            G.Adj (f p : ℤ) (f q) := by
          intro p q hp hq
          convert hr using 1
          · simp only [f, hp]; push_cast; ring
          · simp only [f, hq]; push_cast; ring
        rintro ((h | h) | (h | h))
        · exact (up u v h).symm
        · exact wrap u v h.1 h.2
        · exact up v u h
        · exact (wrap v u h.1 h.2).symm
    exact ⟨(RelIso.mk (Equiv.ofBijective f hf) (hiff _ _) :
      cycleGraph (2 * j + 1) ≃g G.induce (inner c d j)).symm⟩
  · left
    push Not at hall
    obtain ⟨m, hm1, hm2, hm⟩ := hall
    classical
    let col : ℤ → Fin 2 := fun x =>
      if ((x - c) / d + if (x - c) / d ≤ m then 0 else 1) % 2 = 0 then 0 else 1
    have hcol : ∀ a : ℤ, col (c + a * d) =
        if (a + if a ≤ m then 0 else 1) % 2 = 0 then 0 else 1 := by
      intro a
      have e : c + a * d - c = a * d := by ring
      simp only [col, e, Int.mul_ediv_cancel _ hd.ne']
    refine ⟨Coloring.mk (fun x => col x) ?_⟩
    rintro ⟨x, a, ha, rfl⟩ ⟨y, b, hb, rfl⟩ e
    have e' : G.Adj (c + a * d) (c + b * d) := e
    have hne1 : ¬ (a = m ∧ b = m + 1) := by rintro ⟨rfl, rfl⟩; exact hm e'
    have hne2 : ¬ (b = m ∧ a = m + 1) := by rintro ⟨rfl, rfl⟩; exact hm e'.symm
    have h := hadj a b ha hb e'
    change col (c + a * d) ≠ col (c + b * d)
    rw [hcol, hcol]
    split_ifs <;> omega

/-- The pentagon `1, 3, 5, 7, 9` of SINGLE_PAIR.md (recorded pair `(4, 6)`). -/
def pentagon : SimpleGraph ℤ where
  Adj x y := (x % 2 = 1 ∧ 1 ≤ x ∧ x ≤ 9 ∧ 1 ≤ y ∧ y ≤ 9) ∧
    (x - y = 2 ∨ y - x = 2 ∨ (x = 1 ∧ y = 9) ∨ (x = 9 ∧ y = 1))
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- `inner_cases` on the pentagon: here the odd cycle occurs. -/
example : Nonempty (pentagon.induce (inner 5 2 2) ≃g cycleGraph 5) := by
  have hG : Supported 2 10 pentagon := by
    rintro x y ⟨-, h⟩
    rw [abs_eq (by norm_num)]
    omega
  refine (inner_cases (c := 5) (j := 2) (by norm_num) hG (by norm_num) (by norm_num)
    (by simp [pentagon]) ?_).resolve_left ?_
  · intro i h1 h2
    obtain rfl : i = 1 := by omega
    simp [pentagon]
  · rintro ⟨κ⟩
    have mem : ∀ i : ℤ, |i| ≤ (2 : ℕ) → 5 + i * 2 ∈ inner 5 2 2 := fun i hi => ⟨i, hi, rfl⟩
    let v : ∀ i : ℤ, |i| ≤ (2 : ℕ) → inner 5 2 2 := fun i hi => ⟨5 + i * 2, mem i hi⟩
    have a1 := κ.valid (show (pentagon.induce (inner 5 2 2)).Adj
      (v (-2) (by decide)) (v (-1) (by decide)) by simp [pentagon, v])
    have a2 := κ.valid (show (pentagon.induce (inner 5 2 2)).Adj
      (v (-1) (by decide)) (v 0 (by decide)) by simp [pentagon, v])
    have a3 := κ.valid (show (pentagon.induce (inner 5 2 2)).Adj
      (v 0 (by decide)) (v 1 (by decide)) by simp [pentagon, v])
    have a4 := κ.valid (show (pentagon.induce (inner 5 2 2)).Adj
      (v 1 (by decide)) (v 2 (by decide)) by simp [pentagon, v])
    have a5 := κ.valid (show (pentagon.induce (inner 5 2 2)).Adj
      (v (-2) (by decide)) (v 2 (by decide)) by simp [pentagon, v])
    omega

end ErdosSwarm.Erdos530SinglePair
