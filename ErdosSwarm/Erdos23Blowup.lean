import FormalConjectures.ErdosProblems.«23»

/-!
# Erdős #23 `blowupC5_tight`: the blow-up of `C₅` needs `n²` edge deletions

FC `Erdos23.blowupC5_tight` says that every bipartite subgraph `H` of the blow-up
`blowupC5 n` (vertex set `ZMod 5 × Fin n`) misses at least `n²` of its edges.

Fix a `2`-colouring `col` of `H`. For a triple `(i, a, b)` with
`col (i, a) = col (i + 1, b)` the edge `s((i, a), (i + 1, b))` of `blowupC5 n` is missing from
`H`, and different triples give different edges (`blowupEdge_injective`). Let `x_i` count the
vertices of class `i` with colour `0`. Class pair `(i, i + 1)` contributes at least
`x_i x_{i+1} + (n - x_i)(n - x_{i+1})` such triples (`pair_card_ge`). Around the cycle this
sum is at least `n²` (`cycle_bound_int`, the certificate in founder's draft, swarm entry 32359):
`n (F - n²) = 2(abc + ade + a(n-c)(n-d) + cd(n-a) + (n-a)(n-b)(n-c) + (n-a)(n-d)(n-e))` with
every term nonnegative, and `n = 0` forces every `x_i = 0`.

The names here are disjoint from `ErdosSwarm.Erdos23Tight` (the kernel-checked `n = 5` case)
and `ErdosSwarm.Erdos23Five`.
-/

namespace ErdosSwarm.Erdos23

open Finset SimpleGraph

/-- The cycle bound over `ℤ`: for `0 ≤ a, b, c, d, e ≤ n` the monochromatic pair counts around the
`5`-cycle add up to at least `n²`. The certificate is founder's (swarm entry 32359). -/
theorem cycle_bound_int (n a b c d e : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ n) (hb0 : 0 ≤ b) (hb : b ≤ n)
    (hc0 : 0 ≤ c) (hc : c ≤ n) (hd0 : 0 ≤ d) (hd : d ≤ n) (he0 : 0 ≤ e) (he : e ≤ n) :
    n ^ 2 ≤ (a*b + (n-a)*(n-b)) + (b*c + (n-b)*(n-c)) + (c*d + (n-c)*(n-d)) +
      (d*e + (n-d)*(n-e)) + (e*a + (n-e)*(n-a)) := by
  have key : n * ((a*b + (n-a)*(n-b)) + (b*c + (n-b)*(n-c)) + (c*d + (n-c)*(n-d)) +
      (d*e + (n-d)*(n-e)) + (e*a + (n-e)*(n-a)) - n^2) = 2 * (a*b*c + a*d*e + a*(n-c)*(n-d) +
      c*d*(n-a) + (n-a)*(n-b)*(n-c) + (n-a)*(n-d)*(n-e)) := by ring
  have := sub_nonneg.2 ha; have := sub_nonneg.2 hb; have := sub_nonneg.2 hc
  have := sub_nonneg.2 hd; have := sub_nonneg.2 he
  rcases (ha0.trans ha).lt_or_eq with hn | hn
  · have h : 0 ≤ n * ((a*b + (n-a)*(n-b)) + (b*c + (n-b)*(n-c)) + (c*d + (n-c)*(n-d)) +
        (d*e + (n-d)*(n-e)) + (e*a + (n-e)*(n-a)) - n^2) := by rw [key]; positivity
    nlinarith [(mul_nonneg_iff_of_pos_left hn).1 h]
  · subst hn
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    obtain rfl : d = 0 := by omega
    obtain rfl : e = 0 := by omega
    simp

/-- The cycle bound over `ℕ`, with truncated subtraction (all counts are at most `n`). -/
theorem cycle_bound_nat {n a b c d e : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (he : e ≤ n) :
    n ^ 2 ≤ (a*b + (n-a)*(n-b)) + (b*c + (n-b)*(n-c)) + (c*d + (n-c)*(n-d)) +
      (d*e + (n-d)*(n-e)) + (e*a + (n-e)*(n-a)) := by
  have h := cycle_bound_int n a b c d e (by positivity) (by exact_mod_cast ha) (by positivity)
    (by exact_mod_cast hb) (by positivity) (by exact_mod_cast hc) (by positivity)
    (by exact_mod_cast hd) (by positivity) (by exact_mod_cast he)
  zify [ha, hb, hc, hd, he]
  exact h

/-- The edge of `blowupC5 n` between vertex `a` of class `i` and vertex `b` of class `i + 1`. -/
def blowupEdge (n : ℕ) (t : ZMod 5 × Fin n × Fin n) : Sym2 (ZMod 5 × Fin n) :=
  s((t.1, t.2.1), (t.1 + 1, t.2.2))

theorem blowupEdge_injective (n : ℕ) : Function.Injective (blowupEdge n) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  simp only [blowupEdge, Sym2.eq_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, -, rfl⟩ | ⟨⟨h1, -⟩, h2, -⟩
  · rfl
  · subst h1
    have hj : ∀ j : ZMod 5, j + 1 + 1 ≠ j := by decide
    exact absurd h2 (hj j)

theorem blowupEdge_mem (n : ℕ) (t : ZMod 5 × Fin n × Fin n) :
    blowupEdge n t ∈ (Erdos23.blowupC5 n).edgeSet := by
  obtain ⟨i, a, b⟩ := t
  rw [blowupEdge, mem_edgeSet, Erdos23.blowupC5, fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inl rfl)⟩
  have hi : ∀ i : ZMod 5, i ≠ i + 1 := by decide
  exact hi i (congrArg Prod.fst h)

/-- Between classes `i` and `i + 1`, the pairs `(a, b)` with equal colours number at least
`x_i x_{i+1} + (n - x_i)(n - x_{i+1})`, where `x_j` counts the colour-`0` vertices of class `j`. -/
theorem pair_card_ge (n : ℕ) (col : ZMod 5 × Fin n → Fin 2) (i : ZMod 5) :
    #{a : Fin n | col (i, a) = 0} * #{b : Fin n | col (i + 1, b) = 0} +
      (n - #{a : Fin n | col (i, a) = 0}) * (n - #{b : Fin n | col (i + 1, b) = 0}) ≤
      #{ab : Fin n × Fin n | col (i, ab.1) = col (i + 1, ab.2)} := by
  have hneg : ∀ j : ZMod 5,
      n - #{a : Fin n | col (j, a) = 0} = #{a : Fin n | ¬ col (j, a) = 0} := by
    intro j
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun a => col (j, a) = 0)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  rw [hneg i, hneg (i + 1), ← card_product, ← card_product, ← card_union_of_disjoint]
  · apply card_le_card
    rintro ⟨a, b⟩ h
    simp only [mem_union, mem_product, mem_filter, mem_univ, true_and] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [Fin.ext_iff] at h1 h2 ⊢
      have := (col (i, a)).isLt
      have := (col (i + 1, b)).isLt
      simp only [Fin.val_zero] at h1 h2
      omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_filter, mem_univ, true_and] at h1 h2
    exact h2.1 h1.1

/-- Every `2`-colouring of `ZMod 5 × Fin n` has at least `n²` triples `(i, a, b)` whose two
vertices `(i, a)` and `(i + 1, b)` get the same colour. -/
theorem mono_card_ge (n : ℕ) (col : ZMod 5 × Fin n → Fin 2) :
    n ^ 2 ≤ #{t : ZMod 5 × Fin n × Fin n | col (t.1, t.2.1) = col (t.1 + 1, t.2.2)} := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  have hx : ∀ j : ZMod 5, #{a : Fin n | col (j, a) = 0} ≤ n :=
    fun j => (card_filter_le _ _).trans (by simp)
  refine le_trans ?_ (sum_le_sum fun i _ => pair_card_ge n col i)
  have h5 : ∀ f : ZMod 5 → ℕ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
    fun f => Fin.sum_univ_five f
  rw [h5]
  have e1 : (0 : ZMod 5) + 1 = 1 := by decide
  have e2 : (1 : ZMod 5) + 1 = 2 := by decide
  have e3 : (2 : ZMod 5) + 1 = 3 := by decide
  have e4 : (3 : ZMod 5) + 1 = 4 := by decide
  have e5 : (4 : ZMod 5) + 1 = 0 := by decide
  rw [e1, e2, e3, e4, e5]
  exact cycle_bound_nat (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)

/-- FC `Erdos23.blowupC5_tight`: every bipartite subgraph of the blow-up of `C₅` with classes of
size `n` misses at least `n²` of its edges. -/
theorem blowupC5_tight : type_of% @_root_.Erdos23.blowupC5_tight := by
  intro n _ H hle hbip
  obtain ⟨C⟩ := hbip
  refine le_trans (mono_card_ge n fun x => C x)
    (card_le_card_of_injOn (blowupEdge n) ?_ (blowupEdge_injective n).injOn)
  intro t ht
  rw [mem_coe, mem_filter] at ht
  rw [mem_coe, mem_sdiff]
  simp only [mem_edgeFinset]
  exact ⟨blowupEdge_mem n t, fun hH => C.valid ((mem_edgeSet H).1 hH) ht.2⟩

end ErdosSwarm.Erdos23
