import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530HPerfectPieces

/-!
# Erdős #530 BOUND P9dk: sum-labelled graphs reduce to the self-paired class

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/THREE_SUMS.md` §1 and the cylinder case
of §4. The vertices of `G` carry integers `f v`, and every edge `uv` has `f u + f v ∈ S`. Fix `s₀`
and let `g` divide `s - s₀` for every `s ∈ S`. Put `h v = 2 * f v - s₀`, so that an edge gives
`h u + h v = 2 * (s - s₀)`, a multiple of `2 * g`. The *self-paired* class is `{v | g ∣ h v}`.

* `dvd_iff_of_sum_adj`: an edge never leaves the self-paired class.
* `colorable_two_of_sums`: off the self-paired class the graph is bipartite. Colour `v` by whether
  the residue of `h v` modulo `2 * |g|` is below `|g|`, or by the sign of `h v` if `g = 0`.
* `hPerfect_iff_induce_sums`: so `G` is h-perfect if and only if its self-paired part is.
* `colorable_two_of_sums_odd`, `hPerfect_of_sums_odd`: if all sums are odd, `G` is bipartite, hence
  h-perfect.

`S` may have any number of elements. That the self-paired part is h-perfect for three sums (the cone
case of THREE_SUMS §§3–5) is not proved here.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {f : V → ℤ} {S : Set ℤ} {s₀ g : ℤ}

/-- The ends of an edge are both in the self-paired class or both outside it. -/
theorem dvd_iff_of_sum_adj (hG : ∀ u v, G.Adj u v → f u + f v ∈ S) (hS : ∀ s ∈ S, g ∣ s - s₀)
    {u v : V} (h : G.Adj u v) : g ∣ 2 * f u - s₀ ↔ g ∣ 2 * f v - s₀ := by
  have key : g ∣ (2 * f u - s₀) + (2 * f v - s₀) := by
    obtain ⟨t, ht⟩ := hS _ (hG u v h)
    exact ⟨2 * t, by linear_combination 2 * ht⟩
  exact ⟨fun hu => (dvd_add_right hu).1 key, fun hv => (dvd_add_left hv).1 key⟩

/-- If `n ∤ a`, `n ∤ b` and `2 * n ∣ a + b`, then exactly one of `a`, `b` has its residue modulo
`2 * n` below `n`. -/
private theorem emod_lt_iff_not {n a b : ℤ} (hn : 0 < n) (ha : ¬ n ∣ a) (hb : ¬ n ∣ b)
    (hab : 2 * n ∣ a + b) : a % (2 * n) < n ↔ ¬ b % (2 * n) < n := by
  have h2 : (0 : ℤ) < 2 * n := by omega
  have bounds : ∀ c : ℤ, ¬ n ∣ c → 0 < c % (2 * n) ∧ c % (2 * n) ≠ n ∧ c % (2 * n) < 2 * n := by
    intro c hc
    have hr : ¬ n ∣ c % (2 * n) := fun h =>
      hc ((Int.dvd_iff_emod_eq_zero.2 (by
        rw [← Int.emod_emod_of_dvd c (Dvd.intro_left 2 rfl : n ∣ 2 * n)]
        exact Int.emod_eq_zero_of_dvd h)))
    refine ⟨lt_of_le_of_ne (Int.emod_nonneg _ h2.ne') fun h => hr (h ▸ dvd_zero n),
      fun h => hr (h.symm ▸ dvd_refl n), Int.emod_lt_of_pos _ h2⟩
  obtain ⟨a0, an, a2⟩ := bounds a ha
  obtain ⟨b0, bn, b2⟩ := bounds b hb
  obtain ⟨t, ht⟩ : 2 * n ∣ a % (2 * n) + b % (2 * n) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.add_emod]
    exact Int.emod_eq_zero_of_dvd hab
  have t0 : 0 < t := pos_of_mul_pos_right (by omega : 0 < 2 * n * t) h2.le
  have t2 : t < 2 := lt_of_mul_lt_mul_left (by omega : 2 * n * t < 2 * n * 2) h2.le
  obtain rfl : t = 1 := by omega
  omega

/-- **The cylinder case.** Off the self-paired class, a sum-labelled graph is bipartite. -/
theorem colorable_two_of_sums (hG : ∀ u v, G.Adj u v → f u + f v ∈ S)
    (hS : ∀ s ∈ S, g ∣ s - s₀) : (G.induce {v | ¬ g ∣ 2 * f v - s₀}).Colorable 2 := by
  have key : ∀ u v, G.Adj u v → 2 * |g| ∣ (2 * f u - s₀) + (2 * f v - s₀) := by
    intro u v h
    obtain ⟨t, ht⟩ := (abs_dvd g _).2 (hS _ (hG u v h))
    exact ⟨t, by linear_combination 2 * ht⟩
  suffices c : (G.induce {v | ¬ g ∣ 2 * f v - s₀}).Coloring Bool by simpa using c.colorable
  by_cases hg : g = 0
  · refine Coloring.mk (fun v => decide (0 < 2 * f v.1 - s₀)) ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have h' := key u v h
    simp only [Set.mem_ofPred_eq, hg, zero_dvd_iff, abs_zero, mul_zero] at hu hv h'
    simp only [ne_eq, decide_eq_decide]
    omega
  · refine Coloring.mk (fun v => decide ((2 * f v.1 - s₀) % (2 * |g|) < |g|)) ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have := emod_lt_iff_not (abs_pos.2 hg) (fun h => hu ((abs_dvd _ _).1 h))
      (fun h => hv ((abs_dvd _ _).1 h)) (key u v h)
    simp only [ne_eq, decide_eq_decide]
    tauto

/-- **Reduction to the self-paired class.** A finite sum-labelled graph is h-perfect if and only if
its part on `{v | g ∣ 2 * f v - s₀}` is. -/
theorem hPerfect_iff_induce_sums [Finite V] (hG : ∀ u v, G.Adj u v → f u + f v ∈ S)
    (hS : ∀ s ∈ S, g ∣ s - s₀) :
    HPerfect G ↔ HPerfect (G.induce {v | g ∣ 2 * f v - s₀}) := by
  refine ⟨HPerfect.of_embedding (Embedding.induce _), fun h => ?_⟩
  refine HPerfect.of_clique_cover (A := {v | g ∣ 2 * f v - s₀}) (B := {v | ¬ g ∣ 2 * f v - s₀})
    (by ext v; simp [em]) (fun a ha => absurd ha.1 ha.2) ?_ h
    (hPerfect_of_coloring_bool ((colorable_two_of_sums hG hS).toColoring (by simp)))
  exact fun a ha b hb hab => hb.1 ((dvd_iff_of_sum_adj hG hS hab).1 ha.1)

/-- If every sum is odd, the graph is bipartite: colour by the parity of `f v`. -/
theorem colorable_two_of_sums_odd (hG : ∀ u v, G.Adj u v → f u + f v ∈ S)
    (hS' : ∀ s ∈ S, Odd s) : G.Colorable 2 := by
  suffices c : G.Coloring Bool by simpa using c.colorable
  refine Coloring.mk (fun v => decide (f v % 2 = 0)) ?_
  intro u v h
  have := Int.odd_iff.1 (hS' _ (hG u v h))
  simp only [ne_eq, decide_eq_decide]
  omega

/-- If every sum is odd, a finite sum-labelled graph is h-perfect. -/
theorem hPerfect_of_sums_odd [Finite V] (hG : ∀ u v, G.Adj u v → f u + f v ∈ S)
    (hS' : ∀ s ∈ S, Odd s) : HPerfect G :=
  hPerfect_of_coloring_bool ((colorable_two_of_sums_odd hG hS').toColoring (by simp))

/-- Three sums, as in THREE_SUMS §1: with `g = gcd (s₂ - s₁) (s₃ - s₁)`, only the class
`g ∣ 2 * f v - s₁` matters. -/
example [Finite V] {s₁ s₂ s₃ : ℤ}
    (hG : ∀ u v, G.Adj u v → f u + f v ∈ ({s₁, s₂, s₃} : Set ℤ)) :
    HPerfect G ↔
      HPerfect (G.induce {v | (Int.gcd (s₂ - s₁) (s₃ - s₁) : ℤ) ∣ 2 * f v - s₁}) := by
  refine hPerfect_iff_induce_sums hG ?_
  rintro s (rfl | rfl | rfl)
  · simp
  · exact Int.gcd_dvd_left ..
  · exact Int.gcd_dvd_right ..

end ErdosSwarm.Erdos530HPerfect
