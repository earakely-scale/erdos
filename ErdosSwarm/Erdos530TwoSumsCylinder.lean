import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530HPerfectPieces
import ErdosSwarm.Erdos530TwoLengths

/-!
# Erdős #530 BOUND P9dm: two sums and one difference, the cylinder case

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/TWO_SUMS.md`, §1 and the cylinder case.
The vertices of `G` carry integers `f v`, and every edge `uv` has `f u + f v = s₁`,
`f u + f v = s₁ + g * D` or `|f u - f v| = g * E`, with `0 < g`. Put `h v = 2 * f v - s₁`. The
*self-paired* class is `{v | g ∣ h v}`.

* `dvd_iff_of_twoSums_adj`: an edge never leaves the self-paired class.
* `exists_two_lengths_of_twoSums`: if `D` is odd and `f` is injective, the graph off the self-paired
  class has injective integer labels for which every edge has length `4 * (g * E)` or
  `|2 * (g * D)|`.
* `colorable_two_of_twoSums`: if `D` is even and `E` is odd, it is bipartite.
* `hPerfect_iff_induce_twoSums`: so, if `0 < E` and `D` or `E` is odd, `G` is h-perfect if and only
  if its self-paired part is.

**The proof.** Call `v` *upper* if the residue of `h v` modulo `2 * g` is below `g`. Off the
self-paired class, a sum edge joins an upper vertex to a lower one, and a difference edge keeps the
side. Reflecting the lower side turns the two sums into one difference, which leaves the graphs of
`hPerfect_of_two_lengths`. The paper uses a grid lift and the Jordan curve theorem instead.

**Not proved here:** that the self-paired part is h-perfect (the cone case of TWO_SUMS §§3–5).
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {f : V → ℤ} {s₁ g D E : ℤ}

/-- The ends of an edge are both in the self-paired class or both outside it. -/
theorem dvd_iff_of_twoSums_adj
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    {u v : V} (h : G.Adj u v) : g ∣ 2 * f u - s₁ ↔ g ∣ 2 * f v - s₁ := by
  have key : g ∣ (2 * f u - s₁) + (2 * f v - s₁) ∨ g ∣ (2 * f u - s₁) - (2 * f v - s₁) := by
    rcases hG u v h with h | h | h
    · exact .inl ⟨0, by linarith⟩
    · exact .inl ⟨2 * D, by linarith⟩
    · rcases abs_choice (f u - f v) with e | e <;> rw [e] at h
      · exact .inr ⟨2 * E, by linarith⟩
      · exact .inr ⟨-(2 * E), by linarith⟩
  rcases key with k | k
  · exact ⟨fun h => (dvd_add_right h).1 k, fun h => (dvd_add_left h).1 k⟩
  · exact ⟨fun h => (dvd_sub_right h).1 k, fun h => (dvd_sub_left h).1 k⟩

namespace TwoSumsCylinder

/-- `a` is *upper* if its residue modulo `2 * g` is below `g`. -/
private def Upper (g a : ℤ) : Prop := a % (2 * g) < g

private theorem emod_bounds {a : ℤ} (hg : 0 < g) (ha : ¬ g ∣ a) :
    0 < a % (2 * g) ∧ a % (2 * g) ≠ g ∧ a % (2 * g) < 2 * g := by
  have h2 : (0 : ℤ) < 2 * g := by omega
  have e := Int.emod_add_mul_ediv a (2 * g)
  refine ⟨lt_of_le_of_ne (Int.emod_nonneg _ h2.ne') fun h => ha ?_, fun h => ha ?_,
    Int.emod_lt_of_pos _ h2⟩
  · exact ⟨2 * (a / (2 * g)), by rw [← h] at e; linear_combination -e⟩
  · exact ⟨1 + 2 * (a / (2 * g)), by rw [h] at e; linear_combination -e⟩

/-- A sum that is a multiple of `2 * g` swaps the sides. -/
private theorem upper_iff_not {a b t : ℤ} (hg : 0 < g) (ha : ¬ g ∣ a) (h : a + b = 2 * g * t) :
    Upper g a ↔ ¬ Upper g b := by
  obtain ⟨h0, h1, h2⟩ := emod_bounds hg ha
  have hb : b % (2 * g) = 2 * g - a % (2 * g) := by
    have : b = (2 * g - a % (2 * g)) + 2 * g * (t - a / (2 * g) - 1) := by
      linear_combination h + Int.emod_add_mul_ediv a (2 * g)
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold Upper
  omega

/-- A sum that is an odd multiple of `g` keeps the upper side. -/
private theorem Upper.of_add {a b k : ℤ} (hg : 0 < g) (ha : ¬ g ∣ a) (hu : Upper g a)
    (h : a + b = g * (2 * k + 1)) : Upper g b := by
  obtain ⟨h0, -, -⟩ := emod_bounds hg ha
  unfold Upper at hu ⊢
  have : b = (g - a % (2 * g)) + 2 * g * (k - a / (2 * g)) := by
    linear_combination h + Int.emod_add_mul_ediv a (2 * g)
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- A difference that is a multiple of `2 * g` keeps the side. -/
private theorem upper_iff {a b t : ℤ} (h : a = b + 2 * g * t) : Upper g a ↔ Upper g b := by
  rw [Upper, Upper, h, Int.add_mul_emod_self_left]

/-- An edge in the coordinates `h v = 2 * f v - s₁`. -/
private theorem edge_cases {x y : ℤ}
    (h : x + y = s₁ ∨ x + y = s₁ + g * D ∨ |x - y| = g * E) :
    (∃ t, (t = 0 ∨ t = D) ∧ (2 * x - s₁) + (2 * y - s₁) = 2 * g * t) ∨
      0 ≤ g * E ∧ ∃ t, (t = E ∨ t = -E) ∧ 2 * x - s₁ = 2 * y - s₁ + 2 * g * t := by
  rcases h with h | h | h
  · exact .inl ⟨0, .inl rfl, by linarith⟩
  · exact .inl ⟨D, .inr rfl, by linarith⟩
  · refine .inr ⟨h ▸ abs_nonneg _, ?_⟩
    rcases abs_choice (x - y) with e | e <;> rw [e] at h
    · exact ⟨E, .inl rfl, by linarith⟩
    · exact ⟨-E, .inr rfl, by linarith⟩

end TwoSumsCylinder
open TwoSumsCylinder

/-- **`D` odd.** Off the self-paired class, the graph has injective integer labels with only two
edge lengths. -/
theorem exists_two_lengths_of_twoSums (hg : 0 < g) (hD : Odd D) (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E) :
    ∃ F : {v | ¬ g ∣ 2 * f v - s₁} → ℤ, Function.Injective F ∧
      ∀ u v, (G.induce {v | ¬ g ∣ 2 * f v - s₁}).Adj u v →
        |F u - F v| = 4 * (g * E) ∨ |F u - F v| = |2 * (g * D)| := by
  classical
  obtain ⟨k, rfl⟩ := hD
  refine ⟨fun v => if Upper g (2 * f v.1 - s₁) then 2 * (2 * f v.1 - s₁)
    else 2 * (g * (2 * k + 1)) - 2 * (2 * f v.1 - s₁), ?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    refine Subtype.ext (hf ?_)
    dsimp only at h ⊢
    split_ifs at h with h1 h2 h2
    · linarith
    · exact absurd (h1.of_add (k := k) hg hu (by linarith)) h2
    · exact absurd (h2.of_add (k := k) hg hv (by linarith)) h1
    · linarith
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    dsimp only
    rcases edge_cases (hG u v h) with ⟨t, ht, e⟩ | ⟨h0, t, ht, e⟩
    · have hs := upper_iff_not hg hu e
      right
      rw [abs_eq_abs]
      by_cases h1 : Upper g (2 * f u - s₁)
      · rw [if_pos h1, if_neg (hs.1 h1)]
        rcases ht with rfl | rfl
        · right; linarith
        · left; linarith
      · rw [if_neg h1, if_pos (not_not.1 fun h2 => h1 (hs.2 h2))]
        rcases ht with rfl | rfl
        · left; linarith
        · right; linarith
    · have hs := upper_iff e
      left
      rw [← abs_of_nonneg (by linarith : 0 ≤ 4 * (g * E)), abs_eq_abs]
      by_cases h1 : Upper g (2 * f u - s₁)
      · rw [if_pos h1, if_pos (hs.1 h1)]
        rcases ht with rfl | rfl
        · left; linarith
        · right; linarith
      · rw [if_neg h1, if_neg fun h2 => h1 (hs.2 h2)]
        rcases ht with rfl | rfl
        · right; linarith
        · left; linarith

/-- **`D` even, `E` odd.** Off the self-paired class, the graph is bipartite. -/
theorem colorable_two_of_twoSums (hg : 0 < g) (hD : Even D) (hE : Odd E)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E) :
    (G.induce {v | ¬ g ∣ 2 * f v - s₁}).Colorable 2 := by
  classical
  have h2 : (2 * g) ≠ 0 := by omega
  have quot : ∀ a b t : ℤ, a = b + 2 * g * t → a / (2 * g) = b / (2 * g) + t := by
    rintro a b t rfl
    exact Int.add_mul_ediv_left _ _ h2
  let c : V → ℤ := fun v => if Upper g (2 * f v - s₁) then (2 * f v - s₁) / (2 * g) + 1
    else -(2 * f v - s₁) / (2 * g)
  suffices C : (G.induce {v | ¬ g ∣ 2 * f v - s₁}).Coloring Bool by simpa using C.colorable
  refine Coloring.mk (fun v => decide (c v.1 % 2 = 0)) ?_
  rintro ⟨u, hu⟩ ⟨v, hv⟩ h
  have hodd : (c u - c v) % 2 = 1 := by
    rw [Int.even_iff] at hD
    rw [Int.odd_iff] at hE
    simp only [c]
    rcases edge_cases (hG u v h) with ⟨t, ht, e⟩ | ⟨-, t, ht, e⟩
    · have hs := upper_iff_not hg hu e
      have ht' : t % 2 = 0 := by rcases ht with rfl | rfl <;> omega
      by_cases h1 : Upper g (2 * f u - s₁)
      · rw [if_pos h1, if_neg (hs.1 h1), quot (-(2 * f v - s₁)) (2 * f u - s₁) (-t) (by linarith)]
        omega
      · rw [if_neg h1, if_pos (not_not.1 fun h2 => h1 (hs.2 h2)),
          quot (-(2 * f u - s₁)) (2 * f v - s₁) (-t) (by linarith)]
        omega
    · have hs := upper_iff e
      have ht' : t % 2 = 1 := by rcases ht with rfl | rfl <;> omega
      by_cases h1 : Upper g (2 * f u - s₁)
      · rw [if_pos h1, if_pos (hs.1 h1), quot _ _ t e]
        omega
      · rw [if_neg h1, if_neg fun h2 => h1 (hs.2 h2),
          quot (-(2 * f u - s₁)) (-(2 * f v - s₁)) (-t) (by linarith)]
        omega
  simp only [ne_eq, decide_eq_decide]
  omega

/-- **Reduction to the self-paired class.** If `D` or `E` is odd, a finite graph with two sums and
one difference is h-perfect if and only if its part on `{v | g ∣ 2 * f v - s₁}` is. -/
theorem hPerfect_iff_induce_twoSums [Finite V] (hg : 0 < g) (hE : 0 < E) (hDE : Odd D ∨ Odd E)
    (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E) :
    HPerfect G ↔ HPerfect (G.induce {v | g ∣ 2 * f v - s₁}) := by
  refine ⟨HPerfect.of_embedding (Embedding.induce _), fun h => ?_⟩
  have off : HPerfect (G.induce {v | ¬ g ∣ 2 * f v - s₁}) := by
    rcases Int.even_or_odd D with hD | hD
    · have hE' : Odd E := hDE.resolve_left (Int.not_odd_iff_even.2 hD)
      exact hPerfect_of_coloring_bool ((colorable_two_of_twoSums hg hD hE' hG).toColoring (by simp))
    · obtain ⟨F, hF, hlen⟩ := exists_two_lengths_of_twoSums hg hD hf hG
      obtain ⟨k, rfl⟩ := hD
      refine hPerfect_of_two_lengths (by positivity)
        (abs_pos.2 (mul_ne_zero two_ne_zero (mul_ne_zero hg.ne' (by omega)))) (fun e => ?_) hF hlen
      rcases abs_choice (2 * (g * (2 * k + 1))) with e' | e' <;> rw [e'] at e
      · have : g * (2 * E - (2 * k + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> omega
      · have : g * (2 * E + (2 * k + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> omega
  refine HPerfect.of_clique_cover (A := {v | g ∣ 2 * f v - s₁}) (B := {v | ¬ g ∣ 2 * f v - s₁})
    (by ext v; simp [em]) (fun a ha => absurd ha.1 ha.2) ?_ h off
  exact fun a ha b hb hab => hb.1 ((dvd_iff_of_twoSums_adj hG hab).1 ha.1)

/-- Sums `0`, `9` and difference `3` (`g = 3`, `D = 3`, `E = 1`): only the multiples of `3`
matter. -/
example [Finite V] (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v → f u + f v = 0 ∨ f u + f v = 9 ∨ |f u - f v| = 3) :
    HPerfect G ↔ HPerfect (G.induce {v | 3 ∣ 2 * f v - 0}) :=
  hPerfect_iff_induce_twoSums (D := 3) (E := 1) (by norm_num) one_pos (.inr odd_one) hf
    fun u v h => (hG u v h).imp_right (.imp (·.trans (by norm_num)) (·.trans (by norm_num)))

/-- Sums `1`, `7` and difference `4` (`g = 2`, `D = 3`, `E = 2`): the self-paired class is empty, so
the graph is h-perfect. -/
example [Finite V] (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v → f u + f v = 1 ∨ f u + f v = 7 ∨ |f u - f v| = 4) : HPerfect G := by
  refine (hPerfect_iff_induce_twoSums (g := 2) (D := 3) (E := 2) (by norm_num) two_pos
    (.inl (by decide)) hf fun u v h => (hG u v h).imp_right
      (.imp (·.trans (by norm_num)) (·.trans (by norm_num)))).2 ?_
  have : IsEmpty {v | (2 : ℤ) ∣ 2 * f v - 1} := ⟨fun v => by
    have : (2 : ℤ) ∣ 2 * f v.1 - 1 := v.2
    omega⟩
  exact hPerfect_of_coloring_bool (Coloring.mk isEmptyElim fun {u} => isEmptyElim u)

end ErdosSwarm.Erdos530HPerfect
