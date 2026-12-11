import ErdosSwarm.Erdos530Gap93.Termination

/-!
# The final record fraction from the insertion counts

Equation (4) of threshold Lemma 5 in
`experiments/erdos530/upper-slope-threshold/NOTES.md` bounds the recorded set of a
terminal leaf of the five-threshold refinement at `Thresholds.final L`. Its input is a
count along every prefix of the run: there are naturals `g` and `t`, the inserted edges
and triples, with

* `g + 3 L |U| ≤ 3 L |C| + |E|`,
* `t + 24 L² |U| ≤ 24 L² |C| + (2L + 2) g + |T|`,
* `1024 L³ |F| + 1024 L² |U| ≤ 1024 L² |C| + 128 L g + t`,

where `F`, `U`, `E` and `T` are the fixed set, the live set, the stored edges and the
stored triples. At termination every vertex lies in at most `L` stored edges and at
most `8 L²` stored triples, so `2 |E| ≤ L |U|` and `3 |T| ≤ 8 L² |U|`. With `|C| ≤ A m`
and `l m ≤ |U|` this gives `g ≤ L e m` and `t ≤ L² z m` for the `e` and `z` of
`recordFrac`, and then `|F| ≤ recordFrac A l L · m`.

`fixed_le_recordFrac` is that scalar step with explicit counts. `final_record_of_counts`
is the `record` field of `FinalRules`, conditional only on the prefix counts.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open scoped Classical

/-- The scalar step of equation (4): the three insertion counts and the two terminal
face bounds give the record fraction. -/
theorem fixed_le_recordFrac {L c u f E T g t : ℕ} {m A l : ℝ} (hL : 0 < L)
    (h₁ : g + 3 * L * u ≤ 3 * L * c + E)
    (h₂ : t + 24 * L ^ 2 * u ≤ 24 * L ^ 2 * c + (2 * L + 2) * g + T)
    (h₃ : 1024 * L ^ 3 * f + 1024 * L ^ 2 * u ≤ 1024 * L ^ 2 * c + 128 * L * g + t)
    (hE : 2 * E ≤ L * u) (hT : 3 * T ≤ 8 * L ^ 2 * u)
    (hC : (c : ℝ) ≤ A * m) (hu : l * m ≤ u) :
    (f : ℝ) ≤ recordFrac A l L * m := by
  have r₁ : (g : ℝ) + 3 * L * u ≤ 3 * L * c + E := by exact_mod_cast h₁
  have r₂ : (t : ℝ) + 24 * L ^ 2 * u ≤ 24 * L ^ 2 * c + (2 * L + 2) * g + T := by
    exact_mod_cast h₂
  have r₃ : 1024 * (L : ℝ) ^ 3 * f + 1024 * L ^ 2 * u ≤ 1024 * L ^ 2 * c + 128 * L * g + t := by
    exact_mod_cast h₃
  have rE : 2 * (E : ℝ) ≤ L * u := by exact_mod_cast hE
  have rT : 3 * (T : ℝ) ≤ 8 * L ^ 2 * u := by exact_mod_cast hT
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hLc : (L : ℝ) * c ≤ L * (A * m) := mul_le_mul_of_nonneg_left hC hL'.le
  have hLu : (L : ℝ) * (l * m) ≤ L * u := mul_le_mul_of_nonneg_left hu hL'.le
  have hL2c : (L : ℝ) ^ 2 * c ≤ L ^ 2 * (A * m) := mul_le_mul_of_nonneg_left hC (by positivity)
  have hL2u : (L : ℝ) ^ 2 * (l * m) ≤ L ^ 2 * u := mul_le_mul_of_nonneg_left hu (by positivity)
  -- `g ≤ L e m` with `e = 3 (A - l) + l / 2`
  have hg : (g : ℝ) ≤ L * (3 * (A - l) + l / 2) * m := by nlinarith
  -- `t ≤ L² (24 (A - l) + 8 l / 3) m + (2 L + 2) L e m`
  have hg' : (2 * L + 2 : ℝ) * g ≤ (2 * L + 2) * (L * (3 * (A - l) + l / 2) * m) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have ht : (t : ℝ) ≤ L ^ 2 * (24 * (A - l) + 8 * l / 3) * m +
      (2 * L + 2) * (L * (3 * (A - l) + l / 2) * m) := by nlinarith
  have hg'' : 128 * (L : ℝ) * g ≤ 128 * L * (L * (3 * (A - l) + l / 2) * m) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have hF : 1024 * (L : ℝ) ^ 3 * f ≤ 1024 * L ^ 2 * (A - l) * m +
      128 * L * (L * (3 * (A - l) + l / 2) * m) + (L ^ 2 * (24 * (A - l) + 8 * l / 3) * m +
      (2 * L + 2) * (L * (3 * (A - l) + l / 2) * m)) := by nlinarith
  have hexp : recordFrac A l L * m * (1024 * L ^ 3) = 1024 * L ^ 2 * (A - l) * m +
      128 * L * (L * (3 * (A - l) + l / 2) * m) + (L ^ 2 * (24 * (A - l) + 8 * l / 3) * m +
      (2 * L + 2) * (L * (3 * (A - l) + l / 2) * m)) := by
    simp only [recordFrac]
    field_simp
    ring
  have hpos : (0 : ℝ) < 1024 * L ^ 3 := by positivity
  rw [← hexp] at hF
  nlinarith

/-- The `record` field of `FinalRules`, conditional on the prefix insertion counts of
threshold Lemma 5 (proved separately). The positivity of `m` and `l` and the Sidon set `I`
are not needed beyond fixing the followed run. -/
theorem final_record_of_counts
    (hcount : ∀ (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) (L i : ℕ), 1024 ≤ L →
      let s := (runT C (Thresholds.final L) answer i).1
      ∃ g t : ℕ, g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
        t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
        1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
          1024 * L ^ 2 * C.card + 128 * L * g + t)
    {C I : Finset ℕ} {L : ℕ} {m A l : ℝ} (hL : 1024 ≤ L) (_hm : 0 < m)
    (hC : (C.card : ℝ) ≤ A * m) (_hl : 0 ≤ l) (_hI : I ⊆ C) (_hs : IsSidon (I : Set ℕ))
    (hu : l * m ≤ ((followT C (Thresholds.final L) I).1.live.card : ℝ)) :
    ((followT C (Thresholds.final L) I).1.fixed.card : ℝ) ≤ recordFrac A l L * m := by
  have hpos : 0 < L := by omega
  let answer : ℕ → Finset ℕ → Bool := fun _ f => decide (f ⊆ I)
  obtain ⟨g, t, h₁, h₂, h₃⟩ := hcount C answer L (steps C) hL
  have hb := runT_terminal_bounds C (Thresholds.final L) answer
    (by dsimp [Thresholds.final]; positivity) (by dsimp [Thresholds.final]; positivity)
  have hst := runT_storedFaces C (Thresholds.final L) answer
    (by dsimp [Thresholds.final]; positivity) (by dsimp [Thresholds.final]; positivity) (steps C)
  let s := (runT C (Thresholds.final L) answer (steps C)).1
  have hE : s.edges.card * 2 ≤ s.live.card * L := card_mul_width_le hst.edges hb.1
  have hT : s.triples.card * 3 ≤ s.live.card * (8 * L ^ 2) :=
    card_mul_width_le hst.triples hb.2.2.1
  exact fixed_le_recordFrac hpos h₁ h₂ h₃ (by linarith) (by linarith) hC hu

end ErdosSwarm.Erdos530Gap93
