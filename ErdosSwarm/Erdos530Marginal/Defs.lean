import Mathlib

/-!
# Bernoulli sums, weighted independence and marginals for the squared-marginal plan

The Lemma 1 definitions of `Plan.lean` (Erdős #530, `ℓ(N) < (41/50)√N`), moved here verbatim
so that the briefs L1a–L1 and L2 can import them. `bern U b f` is the Bernoulli(`b`)
expectation of `f` over the subsets of `U`, as a finite sum. `alphaW`/`coverW` are the weighted
independence and cover numbers with weights in `ℕ`. `marg U b sel v` is the marginal
`p_v = P(v ∈ sel S)` of a selection rule. `dq b = b(2 + b³)/3` is the coefficient of Lemma 1.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset
open scoped Classical

noncomputable section

/-- `E_b f(S)` for a Bernoulli(`b`) subset `S` of `U`, as a finite sum. -/
def bern (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, b ^ S.card * (1 - b) ^ (U.card - S.card) * f S

/-- `α_w(G[T])`: the largest weight of an independent subset of `T`. -/
def alphaW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : ℕ :=
  (T.powerset.filter fun S : Finset ℕ => G.IsIndepSet (S : Set ℕ)).sup
    fun S : Finset ℕ => ∑ v ∈ S, w v

/-- `τ_w(G[T]) = w(T) − α_w(G[T])`, the least weight of a vertex cover of `G[T]`. -/
def coverW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : ℕ :=
  (∑ v ∈ T, w v) - alphaW G w T

/-- A selection rule: an independent subset of every retained set. -/
def Selection (G : SimpleGraph ℕ) (U : Finset ℕ) (sel : Finset ℕ → Finset ℕ) : Prop :=
  ∀ S ⊆ U, sel S ⊆ S ∧ G.IsIndepSet (sel S : Set ℕ)

/-- The marginal `p_v = P(v ∈ sel S)` for a Bernoulli(`b`) subset `S` of `U`. -/
def marg (U : Finset ℕ) (b : ℝ) (sel : Finset ℕ → Finset ℕ) (v : ℕ) : ℝ :=
  bern U b fun S => if v ∈ sel S then 1 else 0

/-- The squared-marginal coefficient `d(q) = q(2 + q³)/3`. -/
def dq (b : ℝ) : ℝ := b * (2 + b ^ 3) / 3

end

end ErdosSwarm.Erdos530Marginal
