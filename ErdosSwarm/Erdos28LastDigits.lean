import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Erdős Problem 28 for sets with prescribed last digits

For `D ⊆ {0, ..., d - 1}` let `A'` be the set of all `d * a + r` with `a ∈ A` and `r ∈ D`. If
`D + D` contains `0, ..., d - 1`, then `A' + A'` contains every `n` with `n / d ∈ A + A`, and the
ordered representation counts of `A'` are at most `2 * d` times the largest one of `A`. So
Problem 28 holds if and only if it holds for the sets of this shape, for any single choice of `d`
and `D`. With `D = {0, ..., d - 1}` it is enough to treat unions of aligned blocks of length `d`.

These are only reformulations: they give no new bound for the limsup.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- The numbers whose quotient by `d` lies in `A` and whose remainder lies in `D`. -/
def withLastDigits (d : ℕ) (D : Finset ℕ) (A : Set ℕ) : Set ℕ := {x | x / d ∈ A ∧ x % d ∈ D}

/-- Each ordered representation count of `withLastDigits d D A` is at most `d` times the sum of
two neighbouring counts of `A`. -/
theorem sumRep_withLastDigits_le {d : ℕ} (hd : 0 < d) (D : Finset ℕ) (A : Set ℕ) (n : ℕ) :
    sumRep (withLastDigits d D A) n ≤ (sumRep A (n / d) + sumRep A (n / d - 1)) * d := by
  classical
  rw [sumRep_def, sumRep_def, sumRep_def]
  refine le_trans ?_ (Nat.mul_le_mul (card_union_le _ _) (card_range d).le)
  rw [← card_product]
  refine card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1 / d, p.2 / d), p.1 % d)) ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨hxy, hx, hy⟩ := (@mem_filter _ _ (_) _ _).1 (mem_coe.1 hp)
    have hxy' : x + y = n := mem_antidiagonal.1 hxy
    have h1 : x / d + y / d = n / d ∨ x / d + y / d = n / d - 1 := by
      have := Nat.add_div (a := x) (b := y) hd
      rw [hxy'] at this
      generalize x / d + y / d = q at this ⊢
      split_ifs at this <;> omega
    simp only [coe_product, Set.mem_prod, mem_coe, mem_union, mem_filter,
      HasAntidiagonal.mem_antidiagonal, mem_range]
    exact ⟨h1.imp (fun h => ⟨h, hx.1, hy.1⟩) (fun h => ⟨h, hx.1, hy.1⟩), Nat.mod_lt _ hd⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    have h1 : x + y = n := mem_antidiagonal.1 ((@mem_filter _ _ (_) _ _).1 (mem_coe.1 hp)).1
    have h2 : x' + y' = n := mem_antidiagonal.1 ((@mem_filter _ _ (_) _ _).1 (mem_coe.1 hp')).1
    simp only [Prod.mk.injEq] at h
    have h3 : x = x' := by rw [← Nat.div_add_mod x d, ← Nat.div_add_mod x' d, h.1.1, h.2]
    ext <;> simp only <;> omega

/-- If every remainder is a sum of two digits in `D`, then `withLastDigits d D A` represents every
`n` whose quotient by `d` is represented by `A`. -/
theorem mem_withLastDigits_add {d : ℕ} (hd : 0 < d) {D : Finset ℕ} (hD : range d ⊆ D + D)
    {A : Set ℕ} {n : ℕ} (hn : n / d ∈ A + A) :
    n ∈ withLastDigits d D A + withLastDigits d D A := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.mem_add.1 (hD (mem_range.2 (Nat.mod_lt n hd)))
  have hlt := Nat.mod_lt n hd
  have key : ∀ c ∈ A, ∀ t ∈ D, t < d → d * c + t ∈ withLastDigits d D A := by
    intro c hc t ht htd
    refine ⟨?_, ?_⟩
    · rwa [Nat.mul_add_div hd, Nat.div_eq_of_lt htd, add_zero]
    · rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt htd]
  refine ⟨d * a + r, key a ha r hr (by omega), d * b + s, key b hb s hs (by omega), ?_⟩
  dsimp only at hab ⊢
  have h1 := Nat.div_add_mod n d
  rw [← hab, ← hrs] at h1
  rw [← h1]
  ring

/-- The sumset of `withLastDigits d D A` is cofinite if the one of `A` is. -/
theorem finite_compl_withLastDigits_add {d : ℕ} (hd : 0 < d) {D : Finset ℕ}
    (hD : range d ⊆ D + D) {A : Set ℕ} (h : (A + A)ᶜ.Finite) :
    (withLastDigits d D A + withLastDigits d D A)ᶜ.Finite := by
  refine (h.preimage' (f := (· / d)) fun q _ => ?_).subset fun n hn hq =>
    hn (mem_withLastDigits_add hd hD hq)
  refine (Set.finite_Iio (d * (q + 1))).subset fun n hn => ?_
  have h1 : n / d = q := hn
  rw [Set.mem_Iio, mul_comm]
  exact (Nat.div_lt_iff_lt_mul hd).1 (h1.trans_lt q.lt_succ_self)

/-- **Prescribed last digits.** Let every number below `d` be a sum of two elements of `D`. Then
Problem 28 holds if and only if it holds for the sets `withLastDigits d D A`. The right side is
the open part. -/
theorem erdos_28_iff_withLastDigits {d : ℕ} (hd : 0 < d) {D : Finset ℕ} (hD : range d ⊆ D + D) :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (withLastDigits d D A + withLastDigits d D A)ᶜ.Finite →
        limsup (fun n : ℕ => (sumRep (withLastDigits d D A) n : ℕ∞)) atTop = ⊤ := by
  refine ⟨fun h A hA => h _ hA, fun h A hA => ?_⟩
  have h1 := h A (finite_compl_withLastDigits_add hd hD hA)
  by_contra htop
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 htop
  have hlt : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ((b + 1 : ℕ) : ℕ∞) := by
    rw [← hb]
    exact_mod_cast Nat.lt_succ_self b
  obtain ⟨H, hH⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
  have h2 : limsup (fun n : ℕ => (sumRep (withLastDigits d D A) n : ℕ∞)) atTop ≤
      ((2 * b * d : ℕ) : ℕ∞) := by
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨d * (H + 1), fun n hn => ?_⟩)
    have h3 : H + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])
    have h4 : sumRep A (n / d) < b + 1 := by exact_mod_cast hH (n / d) (by omega)
    have h5 : sumRep A (n / d - 1) < b + 1 := by exact_mod_cast hH (n / d - 1) (by omega)
    exact_mod_cast (sumRep_withLastDigits_le hd D A n).trans (Nat.mul_le_mul_right d (by omega))
  rw [h1] at h2
  exact (ENat.natCast_lt_top _).not_ge h2

/-- **Unions of blocks.** For every `d > 0`, Problem 28 holds if and only if it holds for the sets
that are unions of aligned blocks `{d * k, ..., d * k + d - 1}`. -/
theorem erdos_28_iff_blocks {d : ℕ} (hd : 0 < d) :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (∀ x y, x / d = y / d → x ∈ A → y ∈ A) → (A + A)ᶜ.Finite →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  refine ⟨fun h A _ hA => h A hA, fun h => ?_⟩
  have hD : range d ⊆ range d + range d := fun r hr =>
    Finset.mem_add.2 ⟨0, mem_range.2 hd, r, hr, zero_add r⟩
  refine (erdos_28_iff_withLastDigits hd hD).2 fun A hA => h _ (fun x y hxy hx => ?_) hA
  exact ⟨hxy ▸ hx.1, mem_range.2 (Nat.mod_lt y hd)⟩

end ErdosSwarm.Erdos28
