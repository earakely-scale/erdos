import ErdosSwarm.Erdos902Lower

/-!
# Erdős Problem 902: Szekeres's bound `(n+2)·2^(n-1) - 1 ≤ f(n)` and `f(3) = 19`

E. and G. Szekeres [SzSz65] improved Erdős's `2^(n+1) - 1 ≤ f(n)` to
`(n+2)·2^(n-1) - 1 ≤ f(n)`. This file proves that bound and the two solved FC variants that
follow from it.

Fix a tournament with property `S_k` on a vertex set `U` with `k ≤ |U|`, and write
`D(X) = {v ∈ U \ X | v → x for all x ∈ X}` for the common dominators of `X ⊆ U` (`dom`).

* **Top level** (`succ_le_card_dom`): every `(k-1)`-set `X` has at least `k + 1` common
  dominators. Otherwise `D(X)` fits in a `k`-set `E`; the dominator `w` of `E` beats every vertex
  of `D(X)`, so it lies outside `D(X)` and (as `D(X)` is nonempty and beats `X`) outside `X`. The
  dominator `v` of the `k`-set `X ∪ {w}` then lies in `D(X)` and beats `w`, while `w` beats `v`.
* **Step** (`card_dom_ge`): for `y ∈ D(X)` the in-neighbourhood of `y` inside `D(X)` is
  `D(X ∪ {y})` (`dom_insert`). In a tournament the in-degrees inside `D(X)` sum to at most
  `|D(X)| (|D(X)| - 1) / 2`, so `|D(X)| ≥ 2 L + 1` when every `D(X ∪ {y})` has at least `L`
  vertices. Starting from `k + 1` at `|X| = k - 1` this gives
  `|D(X)| ≥ (k+2)·2^(k-1-|X|) - 1`, and `X = ∅` gives `|U| ≥ (k+2)·2^(k-1) - 1`.

Results:
* `szekeres_le_card`: a tournament with property `S_k` (`k ≥ 1`) on at least `k` vertices has at
  least `(k+2)·2^(k-1) - 1` vertices.
* `szekeres_le_f`: `(n+2)·2^(n-1) - 1 ≤ f n` for `n ≥ 1`.
* `f_three`: FC's `erdos_902.variants.szekeres_f_three`, `f 3 = 19`. The upper bound is the
  Paley tournament on `ℤ/19` (`a → b` iff `b - a` is a nonzero square).
* `szekeres_lower`: FC's `erdos_902.variants.szekeres_lower`, `n 2^n ≪ f(n)` (with `c = 1/2`).
-/

open Finset Filter Topology

namespace ErdosSwarm.Erdos902

variable {V : Type*} [DecidableEq V]

/-- The common dominators inside `U` of a set `X`: the vertices of `U` outside `X` that beat
every vertex of `X`. -/
def dom (G : Digraph V) [DecidableRel G.Adj] (U X : Finset V) : Finset V :=
  U.filter (fun v => v ∉ X ∧ ∀ x ∈ X, G.Adj v x)

/-- A set of at most `k` vertices of `U` has a common dominator when `U` has property `S_k` and
at least `k` vertices. -/
lemma dom_nonempty {G : Digraph V} [DecidableRel G.Adj] {U : Finset V} {k : ℕ}
    (hS : SOn G U k) (hU : k ≤ U.card) {X : Finset V} (hXU : X ⊆ U) (hX : X.card ≤ k) :
    (dom G U X).Nonempty := by
  obtain ⟨E, hXE, hEU, hE⟩ := exists_subsuperset_card_eq hXU hX hU
  obtain ⟨v, hvU, hvE, hv⟩ := hS E hEU hE
  exact ⟨v, mem_filter.2 ⟨hvU, fun h => hvE (hXE h), fun x hx => hv x (hXE hx)⟩⟩

/-- **Szekeres's key step**: in a set with property `S_k`, every `(k-1)`-set has at least `k + 1`
common dominators. -/
lemma succ_le_card_dom {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U : Finset V} {k : ℕ} (hS : SOn G U k) (hU : k ≤ U.card) {X : Finset V} (hXU : X ⊆ U)
    (hX : X.card + 1 = k) : k + 1 ≤ (dom G U X).card := by
  by_contra! hlt
  obtain ⟨y₀, hy₀⟩ := dom_nonempty hS hU hXU (by omega)
  have hYU : dom G U X ⊆ U := filter_subset _ _
  obtain ⟨E, hYE, hEU, hE⟩ := exists_subsuperset_card_eq hYU (by omega) hU
  obtain ⟨w, hwU, hwE, hw⟩ := hS E hEU hE
  have hwX : w ∉ X := by
    intro hwX
    have h1 : G.Adj y₀ w := (mem_filter.1 hy₀).2.2 w hwX
    have h2 : G.Adj w y₀ := hw y₀ (hYE hy₀)
    have hne : y₀ ≠ w := by
      rintro rfl
      exact hG.1 _ h1
    exact (hG.2 y₀ w hne).1 h1 h2
  obtain ⟨v, hvU, hvX, hv⟩ := hS (insert w X) (insert_subset hwU hXU)
    (by rw [card_insert_of_notMem hwX]; omega)
  have hvY : v ∈ dom G U X := mem_filter.2 ⟨hvU, fun h => hvX (mem_insert_of_mem h),
    fun x hx => hv x (mem_insert_of_mem hx)⟩
  have h1 : G.Adj v w := hv w (mem_insert_self _ _)
  have h2 : G.Adj w v := hw v (hYE hvY)
  have hne : v ≠ w := by
    rintro rfl
    exact hG.1 _ h1
  exact (hG.2 v w hne).1 h1 h2

/-- The in-neighbourhood of `y` inside `D(X)` is `D(X ∪ {y})`. -/
lemma dom_insert {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament) (U X : Finset V)
    (y : V) : dom G U (insert y X) = (dom G U X).filter (G.Adj · y) := by
  ext v
  simp only [dom, mem_filter, mem_insert, forall_eq_or_imp, not_or]
  constructor
  · rintro ⟨hv, ⟨-, hvX⟩, hvy, hall⟩
    exact ⟨⟨hv, hvX, hall⟩, hvy⟩
  · rintro ⟨⟨hv, hvX, hall⟩, hvy⟩
    refine ⟨hv, ⟨?_, hvX⟩, hvy, hall⟩
    rintro rfl
    exact hG.1 _ hvy

/-- `|D(X)| ≥ (k+2)·2^i - 1` for every `X ⊆ U` with `|X| + 1 + i = k`. -/
theorem card_dom_ge {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U : Finset V} {k : ℕ} (hS : SOn G U k) (hU : k ≤ U.card) (i : ℕ) :
    ∀ X ⊆ U, X.card + 1 + i = k → (k + 2) * 2 ^ i - 1 ≤ (dom G U X).card := by
  induction i with
  | zero =>
    intro X hXU hX
    have := succ_le_card_dom hG hS hU hXU (by omega)
    rw [pow_zero, mul_one]
    omega
  | succ i ih =>
    intro X hXU hX
    have hZU : dom G U X ⊆ U := filter_subset _ _
    obtain ⟨L, hL⟩ : ∃ L, L = (k + 2) * 2 ^ i := ⟨_, rfl⟩
    have hD : ∀ y ∈ dom G U X, L - 1 ≤ ((dom G U X).filter (G.Adj · y)).card := by
      intro y hy
      have hyX : y ∉ X := (mem_filter.1 hy).2.1
      rw [← dom_insert hG, hL]
      exact ih (insert y X) (insert_subset (hZU hy) hXU)
        (by rw [card_insert_of_notMem hyX]; omega)
    have hsum : (dom G U X).card * (L - 1) ≤
        ∑ y ∈ dom G U X, ((dom G U X).filter (G.Adj · y)).card := by
      simpa [mul_comm] using sum_le_sum hD
    have htwo := two_mul_sum_card_inNbhd_le G hG (dom G U X)
    have hpos : 0 < (dom G U X).card := card_pos.2 (dom_nonempty hS hU hXU (by omega))
    have key : (dom G U X).card * (2 * (L - 1)) ≤
        (dom G U X).card * ((dom G U X).card - 1) := by
      calc (dom G U X).card * (2 * (L - 1)) = 2 * ((dom G U X).card * (L - 1)) := by ring
        _ ≤ _ := by omega
    have h2 := Nat.le_of_mul_le_mul_left key hpos
    have hL1 : 1 ≤ L := by
      rw [hL]
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    have hpow : (k + 2) * 2 ^ (i + 1) = 2 * L := by rw [hL, pow_succ]; ring
    rw [hpow]
    omega

/-- **Szekeres's bound** [SzSz65]: a tournament with property `S_k`, `k ≥ 1`, on a set of at
least `k` vertices has at least `(k+2)·2^(k-1) - 1` vertices. -/
theorem szekeres_le_card {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U : Finset V} {k : ℕ} (hk : 1 ≤ k) (hS : SOn G U k) (hU : k ≤ U.card) :
    (k + 2) * 2 ^ (k - 1) - 1 ≤ U.card := by
  have h := card_dom_ge hG hS hU (k - 1) ∅ (empty_subset _) (by rw [card_empty]; omega)
  have hU' : dom G U ∅ = U := by
    ext v
    simp [dom]
  rwa [hU'] at h

/-- `(n+2)·2^(n-1) - 1 ≤ f n` for `n ≥ 1` (Szekeres and Szekeres [SzSz65]). -/
theorem szekeres_le_f (n : ℕ) (hn : 1 ≤ n) : (n + 2) * 2 ^ (n - 1) - 1 ≤ Erdos902.f n := by
  obtain ⟨hm, G, hG, hS⟩ := Nat.sInf_mem (exists_hasPropertyS n)
  classical
  have h := szekeres_le_card hG hn (sOn_univ_of_hasPropertyS hS) (by simpa using hm)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- The nonzero squares modulo `19`. -/
def sq19 : Finset (Fin 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}

/-- In the Paley tournament on `ℤ/19` every three vertices `0, b, c` have a common dominator. -/
lemma paley19_key :
    ∀ b c : Fin 19, b ≠ 0 → c ≠ 0 → b ≠ c → ∃ x : Fin 19, x ≠ 0 ∧ x ≠ b ∧ x ≠ c ∧
      0 - x ∈ sq19 ∧ b - x ∈ sq19 ∧ c - x ∈ sq19 := by
  decide

/-- `f 3 ≤ 19`: the Paley tournament on `ℤ/19` (`a → b` iff `b - a` is a nonzero square) has
property `S_3`. -/
theorem f_three_le : Erdos902.f 3 ≤ 19 := by
  refine Nat.sInf_le ⟨by norm_num, ⟨fun a b => b - a ∈ sq19⟩, ⟨by decide, by decide⟩, ?_⟩
  intro E hE
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hE
  obtain ⟨x, hx0, hxb, hxc, ha, hb, hc⟩ :=
    paley19_key (b - a) (c - a) (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hac.symm)
      (fun h => hbc (sub_left_injective h))
  refine ⟨x + a, ?_, fun e he => ?_⟩
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => hx0 ?_, fun h => hxb ?_, fun h => hxc ?_⟩
    · rw [← add_left_cancel_iff (a := a)]
      rw [add_comm a x, h, add_zero]
    · rw [← h, add_sub_cancel_right]
    · rw [← h, add_sub_cancel_right]
  · simp only [mem_insert, mem_singleton] at he
    show e - (x + a) ∈ sq19
    obtain h | h | h := he <;> rw [h]
    · rwa [show a - (x + a) = 0 - x by abel]
    · rwa [show b - (x + a) = b - a - x by abel]
    · rwa [show c - (x + a) = c - a - x by abel]

/-- FC's solved variant `erdos_902.variants.szekeres_f_three`: `f 3 = 19`. -/
theorem f_three : Erdos902.f 3 = 19 :=
  le_antisymm f_three_le (by simpa using szekeres_le_f 3 (by norm_num))

/-- FC's solved variant `erdos_902.variants.szekeres_lower`: `n 2^n ≪ f(n)`, here with
`c = 1/2` and all `n ≥ 1`. -/
theorem szekeres_lower :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * n * 2 ^ n ≤ (Erdos902.f n : ℝ) := by
  refine ⟨1 / 2, by norm_num, eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  have h := szekeres_le_f n hn
  have h2 : n * 2 ^ (n - 1) ≤ Erdos902.f n := by
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    have h3 : (n + 2) * 2 ^ (n - 1) = n * 2 ^ (n - 1) + 2 * 2 ^ (n - 1) := by ring
    omega
  have h3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc (1 / 2 : ℝ) * n * 2 ^ n = ((n * 2 ^ (n - 1) : ℕ) : ℝ) := by
        rw [h3]
        push_cast
        ring
    _ ≤ _ := by exact_mod_cast h2

end ErdosSwarm.Erdos902
