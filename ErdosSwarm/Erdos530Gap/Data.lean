import ErdosSwarm.Erdos530Gap.Interval
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Data for the finite upper bound in Erdős #530

The covering, graph refinement and deletion arguments all use the same interval of
natural numbers. A deletion outcome assigns a Boolean to each point of this interval.
These definitions can be imported by the individual proof modules.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset ProbabilityTheory MeasureTheory

noncomputable section

abbrev host (M : ℕ) : Finset ℕ := Icc 1 M

def seedSize (M : ℕ) (τ : ℝ) : ℕ := ⌈(1 - τ) * Real.sqrt M⌉₊

/-- The uncapped rate. Sampling uses its minimum with one. -/
def fingerprintRate (M : ℕ) (τ : ℝ) : ℝ :=
  (3240000 * Real.log M / (τ * Real.sqrt M)) ^ (1 / 3 : ℝ)

def extension (M : ℕ) (T : Finset ℕ) : Finset ℕ :=
  open scoped Classical in
  (host M).filter fun x => IsSidon ((insert x T : Finset ℕ) : Set ℕ)

/-- Ordered triples with `a + b = x + c`, including `a = b`. -/
def tripleCount (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 = x + t.2.2).card

def exceptional (M : ℕ) (τ : ℝ) (S : Finset ℕ) : Finset ℕ :=
  ((host M \ S).filter fun x => (tripleCount S x : ℝ) < τ * Real.sqrt M / 10000)

def fingerprints (M : ℕ) (τ : ℝ) : Finset (Finset ℕ) :=
  (host M).powerset.filter fun T =>
    (T.card : ℝ) ≤ 2 * fingerprintRate M τ * Real.sqrt M ∧
    ((extension M T).card : ℝ) ≤ (1 + 96 * τ) * Real.sqrt M

/-- An upper bound on the logarithm of the number of fingerprints. -/
def coverLog (M : ℕ) (τ : ℝ) : ℝ :=
  (2 * fingerprintRate M τ * Real.sqrt M + 1) * Real.log M

/-- A terminal pair from §1 of the canonical deletion note. Only adjacencies
between live vertices enter any of the conditions. -/
structure Leaf where
  fixed : Finset ℕ
  live : Finset ℕ
  graph : SimpleGraph ℕ

def Leaf.follows (L : Leaf) (I : Finset ℕ) : Prop :=
  I ⊆ L.fixed ∪ L.live ∧ L.graph.IsIndepSet ((I ∩ L.live : Finset ℕ) : Set ℕ)

def Leaf.valid (L : Leaf) (C : Finset ℕ) (m : ℝ) : Prop :=
  L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
    (L.fixed.card : ℝ) ≤ 64 * m ^ (3 / 4 : ℝ) ∧
    ∀ J ⊆ L.live, L.graph.IsIndepSet (J : Set ℕ) →
      ((additiveQuadruples J).card : ℝ) ≤ 16 * m ^ (7 / 4 : ℝ)

def refinementLog (m : ℝ) : ℝ := 96 * m ^ (3 / 4 : ℝ) * Real.log m

def intervalError (m : ℝ) : ℝ :=
  52 * m ^ (-(1 / 8 : ℝ)) + 64 * m ^ (-(1 / 4 : ℝ))

abbrev Mask (Ω : Finset ℕ) := (i : Ω) → Bool

/-- The true coordinates are deleted independently with probability `p`. -/
def deletionLaw (Ω : Finset ℕ) (p : unitInterval) : Measure (Mask Ω) :=
  Measure.pi fun _ : Ω => bernoulliMeasure true false p

instance (Ω : Finset ℕ) (p : unitInterval) : IsProbabilityMeasure (deletionLaw Ω p) := by
  unfold deletionLaw
  infer_instance

def deleted (Ω : Finset ℕ) (ω : Mask Ω) : Finset ℕ :=
  (Ω.attach.filter fun i => ω i = true).map ⟨Subtype.val, Subtype.val_injective⟩

def containsSidon (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ S.card = k

def deficit : ℝ := 1 / 340

def deleteProb : unitInterval := ⟨1 / 240, by constructor <;> norm_num⟩

def slack : ℝ := 1 / 20400

def hostSize (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / (1 - (deleteProb : ℝ) - (deleteProb : ℝ) ^ 2)⌋₊

end

end ErdosSwarm.Erdos530Gap
