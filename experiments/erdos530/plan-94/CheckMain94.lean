import ErdosSwarm

/-!
# Root-import checks for `Erdos530Gap94/Main94.lean` (47/50 at `N ≥ 2^448`)

Each `example` below states a theorem of the former `Erdos530Gap94/Plan.lean` (at 47e581f,
the head before Main94) with its binders and conclusion copied verbatim (only `theorem <name>`
is replaced by `example`), in Plan.lean's namespace, `open`s and options, and closes it with
the theorem exported from the library root. Run: `lake env lean
experiments/erdos530/plan-94/CheckMain94.lean`.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves isoR)
open ErdosSwarm.Erdos530Gap96 (progCount tent)
open scoped Classical

noncomputable section

-- F1 (Plan.lean `scaled_records`).
example {u : ℝ} (hu : 12 ≤ u) (C I : Finset ℕ)
    (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    ((follow C (level u) I).1.fixed.card : ℝ) ≤ (12 / u) * C.card ∧
      ((leaves C (level u)).card : ℝ) ≤
        Real.exp ((12 / u) * C.card * (1 - Real.log (12 / u))) :=
  scaled_records hu C I hI hs

-- H2 (Plan.lean `host_bounds`).
example (N : ℕ) (hN : 2 ^ 448 ≤ N) :
    let M := host94 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (47 / 50 : ℝ) * Real.sqrt N :=
  host_bounds N hN

-- H3 (Plan.lean `host_of_events`).
example (N : ℕ) (hN : 2 ^ 448 ≤ N)
    (hbad : (deletionLaw (host (host94 N)) delta).real
      {ω | containsSidon (survivors (host94 N) ω) (target (host94 N))} <
        1 / ((host94 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (47 / 50 : ℝ) * Real.sqrt N :=
  host_of_events N hN hbad hmass

-- Target (Plan.lean `visible_gap_94`).
example :
    ∀ N : ℕ, 2 ^ 448 ≤ N → (Erdos530FC.ell N : ℝ) < (47 / 50) * Real.sqrt N :=
  visible_gap_94

end

end ErdosSwarm.Erdos530Gap94

-- The criterion's form, outside the namespace.
example : ∀ N : ℕ, 2 ^ 448 ≤ N → (Erdos530FC.ell N : ℝ) < (47 / 50) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap94.visible_gap_94

/-- info: 'ErdosSwarm.Erdos530Gap94.scaled_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.scaled_records

/-- info: 'ErdosSwarm.Erdos530Gap94.host_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.host_bounds

/-- info: 'ErdosSwarm.Erdos530Gap94.host_of_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.host_of_events

/-- info: 'ErdosSwarm.Erdos530Gap94.visible_gap_94' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap94.visible_gap_94
