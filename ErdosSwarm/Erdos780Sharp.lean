import FormalConjectures.ErdosProblems.«780»
import ErdosSwarm.Erdos780Inside
import ErdosSwarm.Erdos780Meeting

/-!
# Erdős Problem 780: the bound `kr + (t - 1)(k - 1)` is sharp

FC's textbook variant `Erdos780.erdos_780.variants.sharp`: on `n = kr - 1 + (t - 1)(k - 1)`
vertices there is a `t`-colouring of the `r`-sets with no colour class containing `k` pairwise
disjoint edges.

Split `[0, n)` into `X₀ = [0, kr - 1)` and `t - 1` consecutive blocks of `k - 1` points, and put
`x` in block `blk x`. Colour an edge by the block of its largest point.
- The edges of colour `0` lie inside `X₀`, which has `kr - 1 < kr` points, so `k` of them can't be
  pairwise disjoint (`not_disjoint_family_of_card_lt`, Erdos780Inside).
- An edge of colour `i ≥ 1` meets block `i`, which has `k - 1 < k` points, so `k` of them can't be
  pairwise disjoint (`not_disjoint_family_meeting`, Erdos780Meeting).
-/

namespace ErdosSwarm.Erdos780

/-- The block of `x`: `0` below `N`, then blocks `1, 2, …` of `k - 1` points each. -/
def blk (k N x : ℕ) : ℕ := if x < N then 0 else 1 + (x - N) / (k - 1)

lemma blk_lt {k N t x : ℕ} (ht : 1 ≤ t) (hx : x < N + (t - 1) * (k - 1)) : blk k N x < t := by
  unfold blk
  split_ifs with h
  · omega
  · have hk : 0 < k - 1 := by
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
      · rw [h0, mul_zero] at hx; omega
      · exact h0
    have : (x - N) / (k - 1) < t - 1 := by
      rw [Nat.div_lt_iff_lt_mul hk]; omega
    omega

/-- Block `0` is `[0, N)`. -/
lemma blk_eq_zero {k N x : ℕ} (h : blk k N x = 0) : x < N := by
  unfold blk at h
  split_ifs at h with h2
  · exact h2
  · generalize (x - N) / (k - 1) = q at h
    omega

/-- Below `n = N + (t - 1)(k - 1)`, a block `i ≥ 1` lies in `[N + (i - 1)(k - 1), N + i(k - 1))`. -/
lemma blk_mem_Ico {k N t x i : ℕ} (hx : x < N + (t - 1) * (k - 1)) (hi : i ≠ 0)
    (h : blk k N x = i) :
    x ∈ Finset.Ico (N + (i - 1) * (k - 1)) (N + (i - 1) * (k - 1) + (k - 1)) := by
  unfold blk at h
  split_ifs at h with h2
  · omega
  have hk : 0 < k - 1 := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · rw [h0, mul_zero] at hx; omega
    · exact h0
  have hq : (x - N) / (k - 1) = i - 1 := by omega
  have hlo : (i - 1) * (k - 1) ≤ x - N := (Nat.le_div_iff_mul_le hk).mp hq.ge
  have hhi : x - N < (i - 1 + 1) * (k - 1) := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  rw [add_one_mul] at hhi
  simp only [Finset.mem_Ico]
  omega

/-- The colouring by the block of the largest point has no colour class with `k` pairwise disjoint
edges, for any `N + 1 = k r` and `n = N + (t - 1)(k - 1)`. -/
theorem sharp_aux (k r t N n : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hN : N + 1 = k * r) (hn : n = N + (t - 1) * (k - 1)) :
    ∃ c : {e : Finset (Fin n) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin n) // e.card = r}),
        (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 := by
  let top : Finset (Fin n) → ℕ := fun s => s.sup fun x => (x : ℕ)
  have hne : ∀ e : {e : Finset (Fin n) // e.card = r}, e.1.Nonempty := fun e => by
    rw [← Finset.card_pos, e.2]; omega
  have hlt : ∀ x : Fin n, (x : ℕ) < N + (t - 1) * (k - 1) := fun x => hn ▸ x.isLt
  have top_lt : ∀ e : {e : Finset (Fin n) // e.card = r}, top e.1 < N + (t - 1) * (k - 1) := by
    intro e
    obtain ⟨x, -⟩ := hne e
    rw [← hn]
    exact (Finset.sup_lt_iff (show (⊥ : ℕ) < n from x.pos)).mpr fun y _ => y.isLt
  refine ⟨fun e => ⟨blk k N (top e.1), blk_lt ht (top_lt e)⟩, ?_⟩
  rintro ⟨i, e, hc, hdisj⟩
  have hd : Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 := hdisj
  have hci : ∀ j, blk k N (top (e j).1) = i := fun j => by
    simpa using congrArg Fin.val (hc j)
  by_cases hi : (i : ℕ) = 0
  · -- colour `0`: every edge lies in `[0, N)`, which has `N = kr - 1` points
    refine not_disjoint_family_of_card_lt (Finset.univ.filter fun x : Fin n => (x : ℕ) < N) k r
      ?_ (fun j => (e j).1) ?_ (fun j => (e j).2) hd
    · calc _ ≤ (Finset.range N).card :=
            Finset.card_le_card_of_injOn (fun x : Fin n => (x : ℕ))
              (fun x hx => by simpa using hx) (fun x _ y _ h => Fin.ext h)
        _ = N := Finset.card_range N
        _ < k * r := by omega
    · intro j x hx
      have h1 : blk k N (top (e j).1) = 0 := (hci j).trans hi
      have hle : (x : ℕ) ≤ top (e j).1 := Finset.le_sup (f := fun x : Fin n => (x : ℕ)) hx
      simpa using lt_of_le_of_lt hle (blk_eq_zero h1)
  · -- colour `i ≥ 1`: every edge meets block `i`, which has `k - 1` points
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    refine not_disjoint_family_meeting (Finset.univ.filter fun x : Fin n => blk k N x = i) k
      ?_ (fun j => (e j).1) ?_ hd
    · calc _ ≤ (Finset.Ico (N + (i - 1) * (k - 1)) (N + (i - 1) * (k - 1) + (k - 1))).card :=
            Finset.card_le_card_of_injOn (fun x : Fin n => (x : ℕ))
              (fun x hx => blk_mem_Ico (hlt x) hi (by simpa using hx))
              (fun x _ y _ h => Fin.ext h)
        _ = k - 1 := by simp
        _ < k := by omega
    · intro j
      obtain ⟨x, hx, hx'⟩ :=
        Finset.exists_mem_eq_sup _ (hne (e j)) fun x : Fin n => (x : ℕ)
      refine ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
      have := hci j
      simp only [top] at this
      simpa [← hx'] using this

/-- FC's `Erdos780.erdos_780.variants.sharp`. -/
theorem sharp (k r t : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ c : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) //
          e.card = r}), (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 :=
  sharp_aux k r t (k * r - 1) _ hr ht (by have := Nat.mul_le_mul hk hr; omega) rfl

end ErdosSwarm.Erdos780
