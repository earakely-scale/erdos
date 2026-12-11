import FormalConjectures.ErdosProblems.«261»

/-!
# Erdős #261: soundness of the remainder walk

`Good p U` says that `U / 2^p` is a finite sum of distinct `a / 2^a` with every `a > p`.
Writing `n / 2^n` greedily from `a = n + 1` upward, the remainder after deciding `a = p` is
`U / 2^p`, and the next decision is either to skip `p + 1` (new remainder `2U / 2^(p+1)`) or to
take it (new remainder `(2U - (p+1)) / 2^(p+1)`). `walk` replays such decisions, read from the
bits of a natural number, and `good_of_walk` turns a replay that ends in a good state into a good
start state. `prop_of_good` turns `Good n n` into `Erdos261Prop n` for `n ≥ 2` (a single term
`a / 2^a` with `a > n ≥ 2` is too small, so at least two terms are used).
-/

open _root_.Erdos261

namespace ErdosSwarm.Erdos261Walk

/-- `U / 2^p` is a finite sum of distinct `a / 2^a`, all with `a > p`. -/
def Good (p U : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ a ∈ S, p < a) ∧ (U : ℚ) / 2 ^ p = ∑ a ∈ S, (a : ℚ) / 2 ^ a

lemma good_zero (p : ℕ) : Good p 0 := ⟨∅, by simp, by simp⟩

/-- Skip `p + 1`. -/
lemma good_of_double {p U : ℕ} (h : Good (p + 1) (2 * U)) : Good p U := by
  obtain ⟨S, hS, hsum⟩ := h
  refine ⟨S, fun a ha => by have := hS a ha; omega, ?_⟩
  rw [← hsum]
  push_cast
  rw [pow_succ]
  field_simp

/-- Take `p + 1`. -/
lemma good_of_take {p U : ℕ} (hle : p + 1 ≤ 2 * U) (h : Good (p + 1) (2 * U - (p + 1))) :
    Good p U := by
  obtain ⟨S, hS, hsum⟩ := h
  have hnot : p + 1 ∉ S := fun hm => lt_irrefl _ (hS _ hm)
  refine ⟨insert (p + 1) S, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · omega
    · have := hS a ha
      omega
  · rw [Finset.sum_insert hnot, ← hsum, Nat.cast_sub hle]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Replay `k` decisions from the state `(p, U)`, reading them from the bits of `m`, lowest bit
first (`1` = take `p + 1`). A take that would make the remainder negative fails. -/
def walk : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, p, U, _ => some (p, U)
  | k + 1, p, U, m =>
    if m % 2 = 1 then
      if p + 1 ≤ 2 * U then walk k (p + 1) (2 * U - (p + 1)) (m / 2) else none
    else walk k (p + 1) (2 * U) (m / 2)

theorem good_of_walk {k p U m q V : ℕ} (h : walk k p U m = some (q, V)) (hg : Good q V) :
    Good p U := by
  induction k generalizing p U m with
  | zero =>
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hg
  | succ k ih =>
    simp only [walk] at h
    split_ifs at h with h1 h2
    · exact good_of_take h2 (ih h)
    · exact good_of_double (ih h)

/-- A walk that ends at remainder `0`. -/
theorem good_of_walk_zero {k p U m q : ℕ} (h : walk k p U m = some (q, 0)) : Good p U :=
  good_of_walk h (good_zero q)

/-- One term `a / 2^a` with `a > n ≥ 2` is smaller than `n / 2^n`. -/
lemma single_ne {n a : ℕ} (hn : 2 ≤ n) (ha : n < a) :
    (n : ℚ) / 2 ^ n ≠ (a : ℚ) / 2 ^ a := by
  intro h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ha
  rw [pow_add, pow_add] at h
  field_simp at h
  have h' : n * 2 ^ k * 2 = n + k + 1 := by exact_mod_cast h
  have hk : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  rw [pow_succ] at hk
  have h2 : n * (k + 2) ≤ n * (2 ^ k * 2) := Nat.mul_le_mul_left n hk
  nlinarith

theorem prop_of_good {n : ℕ} (hn : 2 ≤ n) (h : Good n n) : Erdos261Prop n := by
  obtain ⟨S, hS, hsum⟩ := h
  have hcard : 2 ≤ S.card := by
    by_contra hc
    have hc' : S.card < 2 := not_le.1 hc
    interval_cases hs : S.card
    · rw [Finset.card_eq_zero] at hs
      subst hs
      rw [Finset.sum_empty] at hsum
      exact div_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) (by positivity) hsum
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
      rw [Finset.sum_singleton] at hsum
      exact single_ne hn (hS a (Finset.mem_singleton_self a)) hsum
  refine ⟨S.card, hcard, fun i => S.orderEmbOfFin rfl i, (S.orderEmbOfFin rfl).injective, ?_, ?_⟩
  · intro i
    have := hS _ (S.orderEmbOfFin_mem rfl i)
    simp only [Pi.one_apply]
    omega
  · rw [hsum, ← Finset.sum_coe_sort S, ← (S.orderIsoOfFin rfl).toEquiv.sum_comp]
    simp [Finset.coe_orderIsoOfFin_apply]

/-- `n = 1`: `1/2 = 4/16 + 5/32 + 6/64`. -/
theorem prop_one : Erdos261Prop 1 := by
  refine ⟨3, le_refl _ |>.trans' (by norm_num), ![4, 5, 6], ?_, ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    norm_num

/-- Every `n` with `2 ≤ n ≤ N` is a good start. -/
def GoodUpTo (N : ℕ) : Prop := ∀ n, 2 ≤ n → n ≤ N → Good n n

lemma goodUpTo_one : GoodUpTo 1 := fun _ h1 h2 => absurd (h1.trans h2) (by norm_num)

lemma goodUpTo_succ {N : ℕ} (M : ℕ) (hM : N + 1 = M) (h : GoodUpTo N) (g : Good M M) :
    GoodUpTo M := by
  intro n h2 hn
  rcases Nat.lt_or_ge n M with hlt | hge
  · exact h n h2 (by omega)
  · obtain rfl : n = M := le_antisymm hn hge
    exact g

theorem prop_of_goodUpTo {N : ℕ} (h : GoodUpTo N) {n : ℕ} (hn0 : 0 < n) (hn : n ≤ N) :
    Erdos261Prop n := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact prop_one
  · exact prop_of_good h2 (h n h2 hn)

/- A stack checker for many segments at once.

The segments are listed in depth-first order of the merge tree. A segment `(d, p, U, k, m)` first
drops `d` entries from a stack of good states, then replays `k` decisions from `(p, U)`. The walk
must end at remainder `0` or at the state now on top of the stack, and `(p, U)` is pushed. Starts
with `p = U` are recorded as bit `p` of a mask. -/

/-- The top of the stack is `(q, V)`. -/
def topIs : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | (a, b) :: _, q, V => Nat.beq a q && Nat.beq b V
  | [], _, _ => false

/-- Check a list of segments against a stack `st` and a mask `M`, returning the new stack and
mask, or `none` if some segment fails. -/
def run : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Option (List (ℕ × ℕ) × ℕ)
  | st, M, [] => some (st, M)
  | st, M, (d, p, U, k, m) :: rest =>
    match walk k p U m with
    | some (q, V) =>
      if Nat.beq V 0 || topIs (st.drop d) q V then
        run ((p, U) :: st.drop d) (if Nat.beq p U then M ||| 2 ^ p else M) rest
      else none
    | none => none

/-- Every stack entry is good, and every bit of the mask marks a good start. -/
def Inv (st : List (ℕ × ℕ)) (M : ℕ) : Prop :=
  (∀ x ∈ st, Good x.1 x.2) ∧ ∀ n, M.testBit n = true → Good n n

lemma inv_nil : Inv [] 0 := ⟨by simp, fun n h => by simp at h⟩

lemma good_of_topIs {st : List (ℕ × ℕ)} {q V : ℕ} (h : topIs st q V = true)
    (hst : ∀ x ∈ st, Good x.1 x.2) : Good q V := by
  match st, h with
  | (a, b) :: _, h =>
    simp only [topIs, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hst _ List.mem_cons_self

theorem run_sound {segs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {st : List (ℕ × ℕ)} {M : ℕ}
    {st' : List (ℕ × ℕ)} {M' : ℕ} (h : run st M segs = some (st', M')) (hi : Inv st M) :
    Inv st' M' := by
  induction segs generalizing st M with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hi
  | cons s rest ih =>
    obtain ⟨d, p, U, k, m⟩ := s
    simp only [run] at h
    split at h
    · rename_i q V hw
      by_cases hc : (Nat.beq V 0 || topIs (st.drop d) q V) = true
      · rw [if_pos hc] at h
        have hdrop : ∀ x ∈ st.drop d, Good x.1 x.2 := fun x hx =>
          hi.1 x (List.mem_of_mem_drop hx)
        have hg : Good p U := by
          rcases Bool.or_eq_true_iff.1 hc with h0 | ht
          · rw [Nat.beq_eq] at h0
            subst h0
            exact good_of_walk_zero hw
          · exact good_of_walk hw (good_of_topIs ht hdrop)
        refine ih h ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hg
          · exact hdrop x hx
        · intro n hn
          by_cases hpU : Nat.beq p U = true
          · rw [if_pos hpU] at hn
            rw [Nat.beq_eq] at hpU
            subst hpU
            rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at hn
            rcases hn with hn | rfl
            · exact hi.2 n hn
            · exact hg
          · rw [if_neg hpU] at hn
            exact hi.2 n hn
      · rw [if_neg hc] at h
        simp at h
    · simp at h

/-- Bits `2, …, N` of `2^(N+1) - 4` are set. -/
lemma testBit_full {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N) : (2 ^ (N + 1) - 4).testBit n = true := by
  have hN : 2 ^ (N + 1) - 4 = (2 ^ (N - 1) - 1) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← pow_add]
    congr 1
    congr 1
    omega
  rw [hN, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem goodUpTo_of_inv {st : List (ℕ × ℕ)} {N : ℕ} (h : Inv st (2 ^ (N + 1) - 4)) :
    GoodUpTo N := fun n h2 hn => h.2 n (testBit_full h2 hn)

end ErdosSwarm.Erdos261Walk
