import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Erdős Problem 122

* [Erdős Problem 122](https://www.erdosproblems.com/122)
* P. Erdős, *Problems in number theory*, New Zealand J. Math. 26 (1997), p. 155.
-/

namespace ErdosSwarm.Statements

open Filter
open scoped Topology

/-- Placeholder for the classification sought in Erdős Problem 122. The empty set
is a stand-in for the unknown answer. -/
opaque erdos_122.answer : Set (ℕ → ℕ) := ∅

/--
[Erdős Problem 122](https://www.erdosproblems.com/122) asks:
“For which number theoretic functions $f$ is it true that, for any $F(n)$ such that
$F(n)/f(n)\to 0$ for almost all $n$, there are infinitely many $x$ such that
$$\frac{\#\{ n\in \mathbb{N} : n+f(n)\in (x,x+F(x))\}}{F(x)}\to \infty?$$”

Locations are natural numbers. We interpret $F$ as a positive real window width
that tends to infinity. This rules out choices such as $F(x)=1/(x+1)$,
which make every open window contain no integer.
The quotient $F/f$ is defined and converges to zero along a set of natural density one.
The limit to infinity is taken along a strictly increasing sequence of locations.
-/
def erdos_122 : Prop :=
  ∀ f : ℕ → ℕ, f ∈ erdos_122.answer ↔
    ∀ F : ℕ → ℝ, (∀ n, 0 < F n) → Tendsto F atTop atTop →
      (∃ S : Set ℕ, S.HasDensity 1 ∧ (∀ n ∈ S, f n ≠ 0) ∧
        Tendsto (fun n ↦ F n / (f n : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 0)) →
      ∃ x : ℕ → ℕ, StrictMono x ∧
        Tendsto (fun i ↦
          (Set.ncard {n : ℕ | ((n + f n : ℕ) : ℝ) ∈
            Set.Ioo (x i : ℝ) ((x i : ℝ) + F (x i))} : ℝ) / F (x i)) atTop atTop

end ErdosSwarm.Statements
