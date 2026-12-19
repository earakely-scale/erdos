import Mathlib
import ErdosSwarm.Erdos530InducedBm

/-!
# Erdős #530 BOUND P7b: `F(3, 2m+1)` is not h-perfect (the separating certificate, all `m ≥ 2`)

`F m = Erdos530InducedBm.F m` is `F(3, 2m+1)` on `Fin (2m+6)`: `K₄` on `v₀..v₃`, with `v₀v₃`
replaced by the path `0,4,5,3` (path a) and `v₁v₂` by the path `1,6,7,…,2m+5,2` (path b).
This module checks in Lean the certificate of COVER.md §2(ii) for `a = 3`, `b = 2m+1`:

* `x m`: `1/3` on `v₀..v₃`; `2/3, 1/3` on `4, 5`; `2/3, 1/3, …, 2/3, 1/3` on `6..2m+5`.
  `x_nonneg`, and `edge_row`: `x u + x v ≤ 1` on every edge of `F m`.
* The four faces (`face013`, `face023` through path a, `face012`, `face123` through path b) are
  duplicate-free odd cycles of `F m` (`face*_cycle`: cyclically consecutive entries are `adjN`,
  which is adjacency in `F m` by `F_adj`; `face*_nodup`; `face*_length`), and
  `face*_row` shows that `x` is **tight** on each: `Σ x = (len − 1)/2`.
* `w m` is the sum of the tight rows: the 4 faces and every path edge except the last of each path
  (`0-4`, `4-5`, `1-6`, `6-7`, …, `(2m+4)-(2m+5)`). `w_dot_x`: `Σ w·x = 4m+8`, the sum of those
  rows' right-hand sides `2 + 2 + (m+1) + (m+1) + (2 + 2m)`.
* **`not_stab`**: for every stable set `S` of `F m` (`m ≥ 2`), `w(S) < Σ w·x`. So `x` is not in the
  stable-set polytope of `F m`.

Lean-checked here: everything above. **[paper proof]** (COVER.md §2(i), checked by `cover.py` for
`n ≤ 40`, not formalized here): the face rows and edge rows above are all the clique and odd-hole
rows of `F(a, b)`, so `x` satisfies every row of `H(F)`, and together with `not_stab` this says
`F(3, 2m+1)` is not h-perfect.
-/

namespace Erdos530FNotHPerfect

open Erdos530InducedBm Finset

/-- Adjacency of `F m` on natural indices. -/
def adjN (m i j : ℕ) : Prop := i ≠ j ∧ ((i, j) ∈ edges m ∨ (j, i) ∈ edges m)

theorem F_adj (m : ℕ) (u v : Fin (2 * m + 6)) : (F m).Adj u v ↔ adjN m u.val v.val := by
  simp only [F, SimpleGraph.fromRel_adj, adjN, ne_eq, Fin.val_inj]

-- ### The point `x`

/-- `x` on natural indices. -/
def xN (i : ℕ) : ℚ :=
  if i < 4 then 1 / 3 else if i = 4 then 2 / 3 else if i = 5 then 1 / 3
  else if i % 2 = 0 then 2 / 3 else 1 / 3

/-- The fractional point `x`. -/
def x (m : ℕ) (v : Fin (2 * m + 6)) : ℚ := xN v.val

theorem xN_nonneg (i : ℕ) : 0 ≤ xN i := by unfold xN; split_ifs <;> norm_num

theorem x_nonneg (m : ℕ) (v : Fin (2 * m + 6)) : 0 ≤ x m v := xN_nonneg _

theorem xN_eq (i : ℕ) : xN i = if i = 4 ∨ (6 ≤ i ∧ i % 2 = 0) then 2 / 3 else 1 / 3 := by
  unfold xN; split_ifs <;> first | rfl | omega

theorem edge_rowN (m i j : ℕ) (h : (i, j) ∈ edges m) : xN i + xN j ≤ 1 := by
  rw [mem_edges_iff] at h
  unfold xN
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> (try norm_num) <;> omega

theorem edge_row (m : ℕ) (u v : Fin (2 * m + 6)) (h : (F m).Adj u v) : x m u + x m v ≤ 1 := by
  rw [F_adj] at h
  rcases h.2 with h | h
  · exact edge_rowN m _ _ h
  · rw [add_comm]; exact edge_rowN m _ _ h

-- ### The faces

/-- The interior `6, 7, …, 2m+5` of path b. -/
def pathB (m : ℕ) : List ℕ := (List.range (2 * m)).map (6 + ·)

def face013 : List ℕ := [0, 1, 3, 5, 4]
def face023 : List ℕ := [0, 2, 3, 5, 4]
def face012 (m : ℕ) : List ℕ := [0, 1] ++ pathB m ++ [2]
def face123 (m : ℕ) : List ℕ := [1] ++ pathB m ++ [2, 3]

/-- A list is a cycle of `F m`: consecutive entries, and the last and the first, are adjacent. -/
def IsCycle (m : ℕ) (l : List ℕ) : Prop := List.IsChain (adjN m) (l ++ l.take 1)

theorem pathB_chain (m : ℕ) (hm : 1 ≤ m) : List.IsChain (adjN m) (pathB m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pathB, List.isChain_map, show 2 * (k + 1) = (2 * k + 1).succ by omega,
    List.isChain_range_succ]
  intro t ht
  refine ⟨by omega, Or.inl ?_⟩
  rw [mem_edges_iff]; omega

theorem pathB_ne_nil (m : ℕ) (hm : 1 ≤ m) : pathB m ≠ [] := by
  simp [pathB]; omega

theorem pathB_head (m : ℕ) (hm : 1 ≤ m) : (pathB m).head (pathB_ne_nil m hm) = 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [pathB, show 2 * (k + 1) = (2 * k + 1).succ by omega, List.range_succ_eq_map]

theorem pathB_getLast (m : ℕ) (hm : 1 ≤ m) : (pathB m).getLast (pathB_ne_nil m hm) = 2 * m + 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [pathB, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ]
  omega

-- ### Sums of `x` along path b

theorem sum_xN_pathB (k : ℕ) : ∑ j ∈ range (2 * k), xN (6 + j) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : xN (6 + 2 * k) = 2 / 3 := by unfold xN; split_ifs <;> first | rfl | omega
    have h2 : xN (6 + (2 * k + 1)) = 1 / 3 := by unfold xN; split_ifs <;> first | rfl | omega
    rw [h1, h2]; push_cast; ring

theorem list_sum_xN_pathB (k : ℕ) : ((pathB k).map xN).sum = k := by
  rw [← sum_xN_pathB k, pathB, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rfl

-- ### The faces: odd cycles of `F m`, tight for `x`

theorem face013_length : face013.length = 5 := rfl
theorem face023_length : face023.length = 5 := rfl
theorem face012_length (m : ℕ) : (face012 m).length = 2 * m + 3 := by
  simp [face012, pathB]
theorem face123_length (m : ℕ) : (face123 m).length = 2 * m + 3 := by
  simp [face123, pathB]

theorem face013_nodup : face013.Nodup := by decide
theorem face023_nodup : face023.Nodup := by decide

theorem pathB_nodup (m : ℕ) : (pathB m).Nodup :=
  List.nodup_range.map (fun a b h => by omega)

theorem mem_pathB (m i : ℕ) : i ∈ pathB m ↔ 6 ≤ i ∧ i < 2 * m + 6 := by
  simp only [pathB, List.mem_map, List.mem_range]
  exact ⟨fun ⟨t, ht, h⟩ => by omega, fun h => ⟨i - 6, by omega, by omega⟩⟩

theorem face012_nodup (m : ℕ) : (face012 m).Nodup := by
  simp [face012, List.nodup_append, mem_pathB, pathB_nodup]
  intro a h1 h2; omega

theorem face123_nodup (m : ℕ) : (face123 m).Nodup := by
  simp [face123, List.nodup_append, mem_pathB, pathB_nodup]
  intro a h1 h2; omega

theorem adjN_of (m i j : ℕ) (h : (i, j) ∈ edges m) (hij : i ≠ j) : adjN m i j := ⟨hij, Or.inl h⟩
theorem adjN_of' (m i j : ℕ) (h : (j, i) ∈ edges m) (hij : i ≠ j) : adjN m i j := ⟨hij, Or.inr h⟩

theorem face013_cycle (m : ℕ) : IsCycle m face013 := by
  simp only [IsCycle, face013, List.take, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.IsChain.singleton, and_true]
  refine ⟨adjN_of _ _ _ ?_ (by omega), adjN_of _ _ _ ?_ (by omega), adjN_of' _ _ _ ?_ (by omega),
    adjN_of' _ _ _ ?_ (by omega), adjN_of' _ _ _ ?_ (by omega)⟩ <;> rw [mem_edges_iff] <;> omega

theorem face023_cycle (m : ℕ) : IsCycle m face023 := by
  simp only [IsCycle, face023, List.take, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.IsChain.singleton, and_true]
  refine ⟨adjN_of _ _ _ ?_ (by omega), adjN_of _ _ _ ?_ (by omega), adjN_of' _ _ _ ?_ (by omega),
    adjN_of' _ _ _ ?_ (by omega), adjN_of' _ _ _ ?_ (by omega)⟩ <;> rw [mem_edges_iff] <;> omega

theorem chain_pathB (m : ℕ) (hm : 1 ≤ m) (a b : ℕ) (post : List ℕ)
    (ha : adjN m a 6) (hb : adjN m (2 * m + 5) b) (hpost : List.IsChain (adjN m) (b :: post)) :
    List.IsChain (adjN m) (a :: (pathB m ++ b :: post)) := by
  have hne := pathB_ne_nil m hm
  rw [← List.singleton_append, ← List.append_assoc, List.isChain_append, List.isChain_append]
  refine ⟨⟨List.IsChain.singleton _, pathB_chain m hm, ?_⟩, hpost, ?_⟩
  · intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq, pathB_head m hm] at hy
    subst hx hy; exact ha
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne, Option.mem_def,
      Option.some.injEq, pathB_getLast m hm] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy; exact hb

theorem face012_cycle (m : ℕ) (hm : 1 ≤ m) : IsCycle m (face012 m) := by
  simp only [IsCycle, face012, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.append_assoc, List.isChain_cons_cons]
  refine ⟨adjN_of _ _ _ ?_ (by omega), chain_pathB m hm 1 2 [0] (adjN_of _ _ _ ?_ (by omega))
    (adjN_of _ _ _ ?_ (by omega)) ?_⟩
  · rw [mem_edges_iff]; omega
  · rw [mem_edges_iff]; omega
  · rw [mem_edges_iff]; omega
  · exact List.IsChain.cons_cons (adjN_of' _ _ _ (by rw [mem_edges_iff]; omega) (by omega))
      (List.IsChain.singleton _)

theorem face123_cycle (m : ℕ) (hm : 1 ≤ m) : IsCycle m (face123 m) := by
  simp only [IsCycle, face123, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.append_assoc]
  refine chain_pathB m hm 1 2 [3, 1] (adjN_of _ _ _ ?_ (by omega)) (adjN_of _ _ _ ?_ (by omega)) ?_
  · rw [mem_edges_iff]; omega
  · rw [mem_edges_iff]; omega
  · exact List.IsChain.cons_cons (adjN_of _ _ _ (by rw [mem_edges_iff]; omega) (by omega))
      (List.IsChain.cons_cons (adjN_of' _ _ _ (by rw [mem_edges_iff]; omega) (by omega))
        (List.IsChain.singleton _))

/-- `face_row`: `x` is tight on each face, `Σ x = (len − 1)/2`. -/
theorem face013_row : (face013.map xN).sum = ((face013.length - 1) / 2 : ℕ) := by
  simp [face013, xN]; norm_num

theorem face023_row : (face023.map xN).sum = ((face023.length - 1) / 2 : ℕ) := by
  simp [face023, xN]; norm_num

theorem face012_row (m : ℕ) : ((face012 m).map xN).sum = (((face012 m).length - 1) / 2 : ℕ) := by
  rw [face012_length, show (2 * m + 3 - 1) / 2 = m + 1 by omega]
  simp only [face012, List.map_append, List.sum_append, list_sum_xN_pathB]
  simp [xN]; norm_num; ring

theorem face123_row (m : ℕ) : ((face123 m).map xN).sum = (((face123 m).length - 1) / 2 : ℕ) := by
  rw [face123_length, show (2 * m + 3 - 1) / 2 = m + 1 by omega]
  simp only [face123, List.map_append, List.sum_append, list_sum_xN_pathB]
  simp [xN]; norm_num; ring

-- ### The weight `w` (sum of the tight rows) and `w·x`

/-- `w` on natural indices: how many tight rows contain `i`. The tight rows are the 4 faces and
the path edges `0-4`, `4-5`, `1-6`, `6-7`, …, `(2m+4)-(2m+5)`. So `v₀`: 3 faces + `0-4`;
`v₁`: 3 faces + `1-6`; `v₂, v₃`: 3 faces; `4`: 2 faces + 2 edges; `5`: 2 faces + `4-5`;
`6..2m+4`: 2 faces + 2 edges; `2m+5`: 2 faces + 1 edge. -/
def wN (m i : ℕ) : ℕ :=
  if i = 0 ∨ i = 1 ∨ i = 4 then 4 else if i < 6 then 3 else if i = 2 * m + 5 then 3 else 4

/-- The weight `w`. -/
def w (m : ℕ) (v : Fin (2 * m + 6)) : ℕ := wN m v.val

theorem wN_path (m j : ℕ) (hj : j < 2 * m - 1) : wN m (6 + j) = 4 := by
  unfold wN; split_ifs <;> omega

/-- `Σ w·x = 4m+8`, which is the sum of the tight rows' right-hand sides:
faces `2 + 2 + (m+1) + (m+1)` and `2 + 2m` tight edges. -/
theorem w_dot_x (m : ℕ) (hm : 1 ≤ m) :
    ∑ v, (w m v : ℚ) * x m v = (2 + 2 + (m + 1) + (m + 1) : ℚ) + (2 + 2 * m) := by
  have hs := sum_xN_pathB m
  have hl : xN (6 + (2 * m - 1)) = 1 / 3 := by unfold xN; split_ifs <;> first | rfl | omega
  have hw : wN m (6 + (2 * m - 1)) = 3 := by unfold wN; split_ifs <;> omega
  have h2 : 2 * m = 2 * m - 1 + 1 := by omega
  rw [h2, sum_range_succ, hl] at hs
  have hb : ∑ j ∈ range (2 * m), (wN m (6 + j) : ℚ) * xN (6 + j) = 4 * m - 1 / 3 := by
    rw [h2, sum_range_succ, sum_congr rfl (fun j hj => by rw [wN_path m j (mem_range.mp hj)]),
      ← mul_sum, hl, hw]
    push_cast
    linarith
  simp only [w, x]
  rw [Fin.sum_univ_eq_sum_range (fun i => (wN m i : ℚ) * xN i), show 2 * m + 6 = 6 + 2 * m by ring,
    sum_range_add, hb]
  simp [sum_range_succ, wN, xN]
  norm_num
  ring

-- ### Stable sets

theorem pair_sum (f : ℕ → ℕ) (n : ℕ) (hf : ∀ j, j + 1 < 2 * n → f j + f (j + 1) ≤ 1) :
    ∀ k ≤ n, ∑ j ∈ range (2 * k), f j ≤ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have := ih (by omega)
    have := hf (2 * k) (by omega)
    omega

theorem pair_sum_ends (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hf : ∀ j, j + 1 < 2 * n → f j + f (j + 1) ≤ 1) (h0 : f 0 = 0) (hl : f (2 * n - 1) = 0) :
    ∑ j ∈ range (2 * n), f j + 1 ≤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ']
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hl
  have := pair_sum (fun j => f (j + 1)) k (fun j hj => hf (j + 1) (by omega)) k le_rfl
  omega

/-- `S` as a 0/1 function on natural indices. -/
def sN (m : ℕ) (S : Finset (Fin (2 * m + 6))) (i : ℕ) : ℕ :=
  if h : i < 2 * m + 6 then (if (⟨i, h⟩ : Fin (2 * m + 6)) ∈ S then 1 else 0) else 0

theorem sN_le (m : ℕ) (S : Finset (Fin (2 * m + 6))) (i : ℕ) : sN m S i ≤ 1 := by
  unfold sN; split_ifs <;> omega

theorem sN_edge (m : ℕ) (S : Finset (Fin (2 * m + 6))) (hS : (F m).IsIndepSet ↑S) (i j : ℕ)
    (h : (i, j) ∈ edges m) : sN m S i + sN m S j ≤ 1 := by
  have hij : i ≠ j := by rw [mem_edges_iff] at h; omega
  unfold sN
  split_ifs with hi hu hj hv hj hv <;> try omega
  exact absurd ((F_adj m _ _).mpr ⟨hij, Or.inl h⟩) (hS hu hv (fun e => hij (congrArg Fin.val e)))

/-- **`F(3, 2m+1)` is not h-perfect: `x` is cut off from the stable-set polytope by `w`.**
For every stable set `S` of `F m` (`m ≥ 2`), `w(S) < w·x`. -/
theorem not_stab (m : ℕ) (hm : 2 ≤ m) (S : Finset (Fin (2 * m + 6))) (hS : (F m).IsIndepSet ↑S) :
    (∑ v ∈ S, (w m v : ℚ)) < ∑ v, (w m v : ℚ) * x m v := by
  rw [w_dot_x m (by omega)]
  have hsum : ∑ v ∈ S, w m v = ∑ i ∈ range (2 * m + 6), wN m i * sN m S i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => wN m i * sN m S i)]
    calc ∑ v ∈ S, w m v = ∑ v ∈ univ ∩ S, w m v := by rw [univ_inter]
      _ = ∑ v, if v ∈ S then w m v else 0 := (sum_ite_mem univ S _).symm
      _ = _ := sum_congr rfl (fun v _ => by
        simp only [w, sN, dif_pos v.isLt, Fin.eta]
        split_ifs <;> simp)
  have hpath : ∀ j, j + 1 < 2 * m → sN m S (6 + j) + sN m S (6 + (j + 1)) ≤ 1 := fun j hj =>
    sN_edge m S hS (6 + j) (6 + (j + 1)) (by rw [mem_edges_iff]; omega)
  have h2 : 2 * m = 2 * m - 1 + 1 := by omega
  have hA := pair_sum (fun j => sN m S (6 + j)) m hpath m le_rfl
  have hA2 := pair_sum_ends (fun j => sN m S (6 + j)) m (by omega) hpath
  rw [h2, sum_range_succ] at hA hA2
  rw [show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega] at hA2
  have hw : wN m (6 + (2 * m - 1)) = 3 := by unfold wN; split_ifs <;> omega
  have hb : ∑ j ∈ range (2 * m), wN m (6 + j) * sN m S (6 + j) =
      4 * ∑ j ∈ range (2 * m - 1), sN m S (6 + j) + 3 * sN m S (6 + (2 * m - 1)) := by
    rw [h2, sum_range_succ, sum_congr rfl (fun j hj => by rw [wN_path m j (mem_range.mp hj)]),
      ← mul_sum, hw, show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega]
  have hnat : ∑ v ∈ S, w m v + 1 ≤ 4 * m + 8 := by
    rw [hsum, show 2 * m + 6 = 6 + 2 * m by ring, sum_range_add, hb]
    have e01 := sN_edge m S hS 0 1 (by rw [mem_edges_iff]; omega)
    have e02 := sN_edge m S hS 0 2 (by rw [mem_edges_iff]; omega)
    have e13 := sN_edge m S hS 1 3 (by rw [mem_edges_iff]; omega)
    have e23 := sN_edge m S hS 2 3 (by rw [mem_edges_iff]; omega)
    have e04 := sN_edge m S hS 0 4 (by rw [mem_edges_iff]; omega)
    have e45 := sN_edge m S hS 4 5 (by rw [mem_edges_iff]; omega)
    have e53 := sN_edge m S hS 5 3 (by rw [mem_edges_iff]; omega)
    have e16 := sN_edge m S hS 1 (6 + 0) (by rw [mem_edges_iff]; omega)
    have e2 := sN_edge m S hS (6 + (2 * m - 1)) 2 (by rw [mem_edges_iff]; omega)
    have l0 := sN_le m S 0
    have l1 := sN_le m S 1
    have l2 := sN_le m S 2
    have l3 := sN_le m S 3
    have l4 := sN_le m S 4
    have l5 := sN_le m S 5
    have ll := sN_le m S (6 + (2 * m - 1))
    simp only [sum_range_succ, sum_range_zero, wN] at hA2 ⊢
    norm_num
    omega
  have hq : ((∑ v ∈ S, w m v : ℕ) : ℚ) + 1 ≤ 4 * m + 8 := by exact_mod_cast hnat
  push_cast at hq
  linarith

/-- Spot check of `x` at `m = 2` (vertices `0..9`). -/
example : (List.range 10).map xN = [1/3, 1/3, 1/3, 1/3, 2/3, 1/3, 2/3, 1/3, 2/3, 1/3] := by
  simp [List.range_succ, xN]

/-- Spot check of `w` at `m = 2`. -/
example : (List.range 10).map (wN 2) = [4, 4, 3, 3, 4, 3, 4, 4, 4, 3] := by decide

/-- Spot check of the faces at `m = 2`. -/
example : face012 2 = [0, 1, 6, 7, 8, 9, 2] ∧ face123 2 = [1, 6, 7, 8, 9, 2, 3] := by decide

end Erdos530FNotHPerfect

/--
info: 'Erdos530FNotHPerfect.not_stab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos530FNotHPerfect.not_stab
