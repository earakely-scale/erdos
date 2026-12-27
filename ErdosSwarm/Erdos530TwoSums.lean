import ErdosSwarm.Erdos530FoldedStrip
import ErdosSwarm.Erdos530TwoSumsCone
import ErdosSwarm.Erdos530TwoSumsCylinder

/-!
# Erdős #530 P9dp: two sums and one difference give an h-perfect graph

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/TWO_SUMS.md`, the Theorem.

**Lean-checked here:**

* `exists_strip_coords`: if `0 < E` and `D`, `E` are coprime, `coneModel D E` maps injectively into
  `foldedStrip D E`.
* `hPerfect_of_le_coneModel`: if also `D ≠ 0`, every graph on a finite set of integers with edges
  from `coneModel D E` is h-perfect. This is the hypothesis `hM` of
  `hPerfect_selfPaired_of_coneModel`.
* `hPerfect_of_two_sums`: **the Theorem of TWO_SUMS.** If the vertices of a finite graph carry
  distinct integers and every edge has one of two sums or one fixed difference, the graph is
  h-perfect.

**The route.** The site `(i, j)` of the strip is the integer `E * i - D * (j / 2)` if `j` is even
and `D * ((j + 1) / 2) - E * i` if `j` is odd. Difference edges are then horizontal, and sum edges
are rungs or folds. Off the self-paired classes, `hPerfect_iff_induce_twoSums` reduces the graph to
two edge lengths. So the plane embedding and the Jordan curve theorem of the paper are not used.

**Not Lean-checked:** the consequences for #530 that the paper draws. No bound for Sidon subsets
changes.
-/

namespace ErdosSwarm.Erdos530HPerfect

open SimpleGraph

namespace TwoSums

/-- The integer at the site `(i, j)` of the strip. -/
private def site (D E i j : ℤ) : ℤ :=
  if j % 2 = 0 then E * i - D * (j / 2) else D * ((j + 1) / 2) - E * i

/-- For coprime `D` and `E`, the only solutions of `E * x = D * y` with `-E < y ≤ E` are `(0, 0)`
and `(D, E)`. -/
private lemma eq_of_mul_eq {D E x y : ℤ} (hDE : IsCoprime D E) (h : E * x = D * y)
    (h1 : -E < y) (h2 : y ≤ E) : (x = 0 ∧ y = 0) ∨ (x = D ∧ y = E) := by
  have hE : 0 < E := by omega
  obtain ⟨t, rfl⟩ := hDE.symm.dvd_of_dvd_mul_left ⟨x, h.symm⟩
  have hx : x = D * t := mul_left_cancel₀ hE.ne' (by linarith)
  have t1 : -1 < t := lt_of_mul_lt_mul_left (by linarith : E * -1 < E * t) hE.le
  have t2 : t ≤ 1 := le_of_mul_le_mul_left (by linarith : E * t ≤ E * 1) hE
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · exact .inl ⟨by simpa using hx, by simp⟩
  · exact .inr ⟨by simpa using hx, by simp⟩

/-- Every integer is the value of a site. -/
private lemma exists_site {D : ℤ} {E : ℕ} (hE : 0 < E) (hDE : IsCoprime D (E : ℤ)) (m : ℤ) :
    ∃ p : ℤ × Fin E, site D E p.1 p.2.val = m := by
  obtain ⟨a, b, hab⟩ := hDE
  have hE' : (0 : ℤ) < E := by exact_mod_cast hE
  -- `m = D * c + E * q` with `0 ≤ c < E`
  obtain ⟨c, q, h0, h1, hm⟩ : ∃ c q : ℤ, 0 ≤ c ∧ c < E ∧ m = D * c + E * q :=
    ⟨m * a % E, m * b + D * (m * a / E), Int.emod_nonneg _ hE'.ne', Int.emod_lt_of_pos _ hE', by
      linear_combination (-m) * hab - D * Int.emod_add_mul_ediv (m * a) E⟩
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨(q, ⟨0, hE⟩), by simp [site, hm]⟩
  by_cases h2 : 2 * c ≤ E
  · refine ⟨(-q, ⟨(2 * c - 1).toNat, by omega⟩), ?_⟩
    have e : (((2 * c - 1).toNat : ℕ) : ℤ) = 2 * c - 1 := by omega
    simp only [site, e]
    rw [if_neg (by omega), show (2 * c - 1 + 1) / 2 = c by omega, hm]
    ring
  · refine ⟨(q + D, ⟨(2 * (E - c)).toNat, by omega⟩), ?_⟩
    have e : (((2 * (E - c)).toNat : ℕ) : ℤ) = 2 * (E - c) := by omega
    simp only [site, e]
    rw [if_pos (by omega), show 2 * ((E : ℤ) - c) / 2 = E - c by omega, hm]
    ring

/-- What two sites `(i, j)` and `(k, l)` of the strip with `E` rows satisfy if they are joined. -/
private def Joined (D E i j k l : ℤ) : Prop :=
  (j = l ∧ (k = i + 1 ∨ i = k + 1)) ∨ (i = k ∧ (l = j + 1 ∨ j = l + 1)) ∨
    (j = 0 ∧ l = 0 ∧ i + k = 0) ∨ (j + 1 = E ∧ l + 1 = E ∧ i + k = D)

/-- Two even rows. -/
private lemma joined_even_even {D E i a k b : ℤ} (hDE : IsCoprime D E) (ha : 0 ≤ a)
    (ha' : 2 * a < E) (hb : 0 ≤ b) (hb' : 2 * b < E)
    (h : E * i - D * a + (E * k - D * b) = 0 ∨ E * i - D * a + (E * k - D * b) = D ∨
      E * i - D * a - (E * k - D * b) = E ∨ E * i - D * a - (E * k - D * b) = -E) :
    Joined D E i (2 * a) k (2 * b) := by
  unfold Joined
  rcases h with h | h | h | h
  · have := eq_of_mul_eq (x := i + k) (y := a + b) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i + k) (y := a + b + 1) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i - k - 1) (y := a - b) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i - k + 1) (y := a - b) hDE (by linarith) (by omega) (by omega)
    clear h; omega

/-- An even and an odd row. -/
private lemma joined_even_odd {D E i a k b : ℤ} (hDE : IsCoprime D E) (ha : 0 ≤ a)
    (ha' : 2 * a < E) (hb : 0 ≤ b) (hb' : 2 * b + 1 < E)
    (h : E * i - D * a + (D * (b + 1) - E * k) = 0 ∨ E * i - D * a + (D * (b + 1) - E * k) = D ∨
      E * i - D * a - (D * (b + 1) - E * k) = E ∨ E * i - D * a - (D * (b + 1) - E * k) = -E) :
    Joined D E i (2 * a) k (2 * b + 1) := by
  unfold Joined
  rcases h with h | h | h | h
  · have := eq_of_mul_eq (x := i - k) (y := a - b - 1) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i - k) (y := a - b) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i + k - 1) (y := a + b + 1) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i + k + 1) (y := a + b + 1) hDE (by linarith) (by omega) (by omega)
    clear h; omega

/-- Two odd rows. -/
private lemma joined_odd_odd {D E i a k b : ℤ} (hDE : IsCoprime D E) (ha : 0 ≤ a)
    (ha' : 2 * a + 1 < E) (hb : 0 ≤ b) (hb' : 2 * b + 1 < E)
    (h : D * (a + 1) - E * i + (D * (b + 1) - E * k) = 0 ∨
      D * (a + 1) - E * i + (D * (b + 1) - E * k) = D ∨
      D * (a + 1) - E * i - (D * (b + 1) - E * k) = E ∨
      D * (a + 1) - E * i - (D * (b + 1) - E * k) = -E) :
    Joined D E i (2 * a + 1) k (2 * b + 1) := by
  unfold Joined
  rcases h with h | h | h | h
  · have := eq_of_mul_eq (x := i + k) (y := a + b + 2) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i + k) (y := a + b + 1) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i - k + 1) (y := a - b) hDE (by linarith) (by omega) (by omega)
    clear h; omega
  · have := eq_of_mul_eq (x := i - k - 1) (y := a - b) hDE (by linarith) (by omega) (by omega)
    clear h; omega

private lemma Joined.symm {D E i j k l : ℤ} (h : Joined D E i j k l) : Joined D E k l i j := by
  unfold Joined at h ⊢
  omega

private lemma site_even (D E i a : ℤ) : site D E i (2 * a) = E * i - D * a := by
  rw [site, if_pos (by omega), show 2 * a / 2 = a by omega]

private lemma site_odd (D E i a : ℤ) : site D E i (2 * a + 1) = D * (a + 1) - E * i := by
  rw [site, if_neg (by omega), show (2 * a + 1 + 1) / 2 = a + 1 by omega]

/-- Two sites whose integers have sum `0`, sum `D` or difference `E` are joined in the strip, or
equal. -/
private lemma joined_of_site {D E i j k l : ℤ} (hDE : IsCoprime D E) (hj : 0 ≤ j) (hj' : j < E)
    (hl : 0 ≤ l) (hl' : l < E)
    (h : site D E i j + site D E k l = 0 ∨ site D E i j + site D E k l = D ∨
      site D E i j - site D E k l = E ∨ site D E i j - site D E k l = -E) :
    Joined D E i j k l := by
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' j <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' l <;>
    simp only [site_even, site_odd] at h
  · exact joined_even_even hDE (by omega) hj' (by omega) hl' h
  · exact joined_even_odd hDE (by omega) hj' (by omega) hl' h
  · refine (joined_even_odd hDE (by omega) hl' (by omega) hj' ?_).symm
    rcases h with h | h | h | h
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inr (by linarith)))
    · exact .inr (.inr (.inl (by linarith)))
  · exact joined_odd_odd hDE (by omega) hj' (by omega) hl' h

end TwoSums
open TwoSums

/-- **The cone model lies in the folded strip.** For coprime `D` and `E`, the integers can be placed
at distinct sites of the strip so that every edge of `coneModel D E` is an edge of the strip. -/
theorem exists_strip_coords {D : ℤ} {E : ℕ} (hE : 0 < E) (hDE : IsCoprime D (E : ℤ)) :
    ∃ ψ : ℤ → ℤ × Fin E, Function.Injective ψ ∧ coneModel D E ≤ (foldedStrip D E).comap ψ := by
  choose ψ hψ using exists_site hE hDE
  have inj : Function.Injective ψ := fun m n h => by rw [← hψ m, h, hψ n]
  refine ⟨ψ, inj, fun m n h => ?_⟩
  rw [coneModel, fromRel_adj] at h
  rw [comap_adj, foldedStrip, fromRel_adj]
  refine ⟨inj.ne h.1, ?_⟩
  have hE' : (0 : ℤ) ≤ E := by positivity
  have h' : m + n = 0 ∨ m + n = D ∨ m - n = E ∨ m - n = -E := by
    have := h.2
    rw [abs_sub_comm n m, add_comm n m, or_self, abs_eq hE'] at this
    exact this
  have hm := (ψ m).2.isLt
  have hn := (ψ n).2.isLt
  have key := joined_of_site (i := (ψ m).1) (j := (ψ m).2.val) (k := (ψ n).1) (l := (ψ n).2.val)
    hDE (by omega) (by omega) (by omega) (by omega) (by rw [hψ, hψ]; exact h')
  rcases key with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩ | ⟨e, e', e''⟩ | ⟨e, e', e''⟩
  · exact .inl (.inl ⟨Fin.ext (by exact_mod_cast e), e'⟩)
  · exact .inr (.inl ⟨Fin.ext (by exact_mod_cast e.symm), e'⟩)
  · exact .inl (.inr (.inl ⟨e, by exact_mod_cast e'⟩))
  · exact .inr (.inr (.inl ⟨e.symm, by exact_mod_cast e'⟩))
  · exact .inl (.inr (.inr (.inl ⟨by exact_mod_cast e, by exact_mod_cast e', e''⟩)))
  · exact .inl (.inr (.inr (.inr ⟨by exact_mod_cast e, by exact_mod_cast e', e''⟩)))

/-- **The finite subgraphs of the cone model are h-perfect.** This is the hypothesis `hM` of
`hPerfect_selfPaired_of_coneModel`. -/
theorem hPerfect_of_le_coneModel {D : ℤ} (hD : D ≠ 0) {E : ℕ} (hE : 0 < E)
    (hDE : IsCoprime D (E : ℤ)) (S : Set ℤ) (H : SimpleGraph S) (hS : S.Finite)
    (hH : H ≤ (coneModel D E).induce S) : HPerfect H := by
  obtain ⟨ψ, hψ, h⟩ := exists_strip_coords hE hDE
  have := hS.to_subtype
  exact hPerfect_of_le_foldedStrip hD (fun v : S => ψ v) (hψ.comp Subtype.val_injective)
    fun u v huv => h (hH huv)

/-- **TWO_SUMS.** Let the vertices of a finite graph carry distinct integers `f v`, and let every
edge `uv` have `f u + f v = s₁`, `f u + f v = s₂` or `|f u - f v| = d`, where `s₁ ≠ s₂` and `0 < d`.
Then the graph is h-perfect. -/
theorem hPerfect_of_two_sums {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℤ}
    (hf : Function.Injective f) {s₁ s₂ d : ℤ} (hs : s₁ ≠ s₂) (hd : 0 < d)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₂ ∨ |f u - f v| = d) :
    HPerfect G := by
  obtain ⟨g, D, E, hg, hDE, h1, h2⟩ : ∃ g D E : ℤ, 0 < g ∧ IsCoprime D E ∧
      s₂ - s₁ = g * D ∧ d = g * E := by
    have hg : 0 < Int.gcd (s₂ - s₁) d := Int.gcd_pos_of_ne_zero_right _ hd.ne'
    obtain ⟨D, E, h, h1, h2⟩ := Int.exists_gcd_one hg
    exact ⟨Int.gcd (s₂ - s₁) d, D, E, by exact_mod_cast hg, Int.isCoprime_iff_gcd_eq_one.2 h,
      by rw [mul_comm]; exact h1, by rw [mul_comm]; exact h2⟩
  have hE : 0 < E := pos_of_mul_pos_right (h2 ▸ hd) hg.le
  have hD : D ≠ 0 := by
    rintro rfl
    exact hs (by linarith)
  have hodd : Odd D ∨ Odd E := by
    by_contra! h
    rw [Int.not_odd_iff_even, Int.not_odd_iff_even] at h
    have := hDE.isUnit_of_dvd' h.1.two_dvd h.2.two_dvd
    exact absurd (Int.isUnit_iff.1 this) (by norm_num)
  have hG' : ∀ u v, G.Adj u v →
      f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E := fun u v h =>
    (hG u v h).imp_right (.imp (·.trans (by linarith)) (·.trans h2))
  refine (hPerfect_iff_induce_twoSums hg hE hodd hf hG').2
    (hPerfect_selfPaired_of_coneModel hg hG' hf hodd ?_)
  lift E to ℕ using hE.le
  exact hPerfect_of_le_coneModel hD (by exact_mod_cast hE) hDE

/-- Sums `0`, `6` and difference `4`: here `g = 2`, `D = 3` and `E = 2`. -/
example : HPerfect (SimpleGraph.fromRel fun u v : Fin 20 =>
    (u.val + v.val : ℤ) = 0 ∨ (u.val + v.val : ℤ) = 6 ∨ |(u.val - v.val : ℤ)| = 4) := by
  refine hPerfect_of_two_sums (f := fun v => (v.val : ℤ)) (s₁ := 0) (s₂ := 6) (d := 4)
    (fun u v h => Fin.ext (by simpa using h)) (by norm_num) (by norm_num) ?_
  rintro u v ⟨-, h⟩
  simpa only [abs_sub_comm (v.val : ℤ), add_comm (v.val : ℤ), or_self] using h

end ErdosSwarm.Erdos530HPerfect
