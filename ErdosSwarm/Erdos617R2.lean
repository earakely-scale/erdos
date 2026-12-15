import FormalConjectures.ErdosProblems.«617»

/-!
# Erdős Problem 617, `variants.r2`: balanced `p`-colourings of `K_{p²}`

FC `erdos_617.variants.r2` (Erdős–Gyárfás): for infinitely many `r` the edges of `K_{r²}` have an
`r`-colouring in which every `r + 1` vertices span an edge of every colour. So `r² + 1` in the
(open) main conjecture `erdos_617` can't be lowered to `r²`. This file proves it for every prime
`r = p` with the affine plane `AG(2, p)`.

* The vertices are `V = ZMod p × ZMod p`. The edge `{u, v}` gets the slope colour
  `slope p u v = (v.2 - u.2) / (v.1 - u.1)` in `ZMod p`, and `0` if `v.1 = u.1` (vertical edges).
  The slope is symmetric (`slope_comm`), so `col p := Sym2.lift ⟨slope p, slope_comm p⟩` is a
  colouring of `Sym2 V`.
* `exists_pair`: take `p + 1` vertices `S` and a slope `k`. The map `x ↦ x.2 - k * x.1` takes only
  `p` values, so two distinct `u, v ∈ S` share a value (pigeonhole), and then
  `v.2 - u.2 = k * (v.1 - u.1)`. If `v.1 = u.1` this forces `u = v`, so `v.1 ≠ u.1` and the slope
  of `uv` is `k`.
* `mem`: each prime `p` is in FC's set, with the colours moved to `Fin p` by `ZMod.finEquiv p`.
* `r2`: the primes are infinite (`Nat.infinite_setOfPred_prime`).
-/

namespace ErdosSwarm.Erdos617.R2

variable (p : ℕ) [Fact p.Prime]

/-- The slope colour of the ordered pair `(u, v)` of points of `AG(2, p)`: `0` on vertical
pairs. -/
def slope (u v : ZMod p × ZMod p) : ZMod p :=
  if v.1 - u.1 = 0 then 0 else (v.2 - u.2) / (v.1 - u.1)

theorem slope_comm (u v : ZMod p × ZMod p) : slope p u v = slope p v u := by
  unfold slope
  by_cases h : v.1 - u.1 = 0
  · rw [if_pos h, if_pos (by rw [← neg_sub, h, neg_zero])]
  · rw [if_neg h, if_neg (by rwa [← neg_sub, neg_eq_zero]), ← neg_sub v.1 u.1, ← neg_sub v.2 u.2,
      neg_div_neg_eq]

/-- The slope colouring of the edges of `K_{p²}`. -/
def col : Sym2 (ZMod p × ZMod p) → ZMod p :=
  Sym2.lift ⟨slope p, slope_comm p⟩

theorem col_mk (u v : ZMod p × ZMod p) : col p s(u, v) = slope p u v := rfl

/-- Every `p + 1` points of `AG(2, p)` contain two on a line of any given slope `k`. -/
theorem exists_pair (S : Finset (ZMod p × ZMod p)) (hS : S.card = p + 1) (k : ZMod p) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ slope p u v = k := by
  have hlt : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card, hS]
    omega
  obtain ⟨u, hu, v, hv, huv, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun x => x.2 - k * x.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  refine ⟨u, hu, v, hv, huv, ?_⟩
  have hb : v.2 - u.2 = k * (v.1 - u.1) := by linear_combination -h
  unfold slope
  by_cases ha : v.1 - u.1 = 0
  · exfalso
    rw [ha, mul_zero] at hb
    exact huv (Prod.ext (sub_eq_zero.1 ha).symm (sub_eq_zero.1 hb).symm)
  · rw [if_neg ha, hb, mul_div_cancel_right₀ _ ha]

/-- Each prime `p` is in the set of FC's `erdos_617.variants.r2`. -/
theorem mem : p ∈ {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
    Fintype.card V = r ^ 2 ∧ ∃ (coloring : Sym2 V → Fin r),
      ∀ (S : Finset V), S.card = r + 1 →
        ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k} := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, ?_,
    fun e => (ZMod.finEquiv p).symm (col p e), ?_⟩
  · rw [Fintype.card_prod, ZMod.card, sq]
  · intro S hS k
    obtain ⟨u, hu, v, hv, huv, h⟩ := exists_pair p S hS (ZMod.finEquiv p k)
    refine ⟨u, hu, v, hv, huv, ?_⟩
    show (ZMod.finEquiv p).symm (col p s(u, v)) = k
    rw [col_mk, h, RingEquiv.symm_apply_apply]

/-- FC `erdos_617.variants.r2`: for every prime `r`, `K_{r²}` has an `r`-colouring in which every
`r + 1` vertices see all `r` colours. -/
theorem r2 : type_of% @Erdos617.erdos_617.variants.r2 :=
  Nat.infinite_setOfPred_prime.mono fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact mem p

end ErdosSwarm.Erdos617.R2
