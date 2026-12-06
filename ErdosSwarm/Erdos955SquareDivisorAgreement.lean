import ErdosSwarm.Erdos955InjectiveVisits
import ErdosSwarm.Erdos955SquareDivisorLoss

/-!
# Agreement of square divisors along finite aliquot orbits

On any set of starting values, changes of square divisors through a fixed
time have density zero exactly when visits to multiples of large squares have
arbitrarily small upper density. All densities are taken in `ℕ`.

The visit estimates give agreement on all starts assuming Erdős #955 and
unconditionally on forward-invariant sets where the aliquot sum is injective.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Bases of all natural squares dividing `n`, including base zero when `n = 0`. -/
def squareDivisorBases (n : ℕ) : Set ℕ := {d | d ^ 2 ∣ n}

/-- Multiples of a square whose base is strictly greater than `Y`. -/
def largeSquareMultiples (Y : ℕ) : Set ℕ := {n | ∃ d > Y, d ^ 2 ∣ n}

/-- Starts whose aliquot orbit visits `A` at some time from zero through `k`. -/
def aliquotOrbitVisits (k : ℕ) (A : Set ℕ) : Set ℕ := {n | ∃ j ≤ k, s^[j] n ∈ A}

/-- Starts at which the set of square divisors changes by time `k`. -/
def aliquotSquareDivisorDisagreement (k : ℕ) : Set ℕ :=
  {n | ∃ j ≤ k, squareDivisorBases (s^[j] n) ≠ squareDivisorBases n}

private theorem exists_largeSquareMultiples_upperDensity_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ Y > 0, (largeSquareMultiples Y).upperDensity < ε := by
  obtain ⟨Y, hY, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hε)).exists
  exact ⟨Y, hY, (upperDensity_large_square_divisors_le hY).trans_lt hsmall⟩

private theorem squareDivisorBases_eq_of_bounded_agreement {Y m n : ℕ}
    (hm : m ∉ largeSquareMultiples Y) (hn : n ∉ largeSquareMultiples Y)
    (hsmall : ∀ d, 0 < d → d ≤ Y → (d ^ 2 ∣ m ↔ d ^ 2 ∣ n)) :
    squareDivisorBases m = squareDivisorBases n := by
  have nonzero {a : ℕ} (ha : a ∉ largeSquareMultiples Y) : a ≠ 0 := by
    rintro rfl
    exact ha ⟨Y + 1, Nat.lt_succ_self _, dvd_zero _⟩
  ext d
  change d ^ 2 ∣ m ↔ d ^ 2 ∣ n
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [nonzero hm, nonzero hn]
  rcases le_or_gt d Y with hle | hgt
  · exact hsmall d hd hle
  · exact iff_of_false (fun h => hm ⟨d, hgt, h⟩) (fun h => hn ⟨d, hgt, h⟩)

/-- On any set of starts, disagreement by time `k` has density zero iff visits
through time `k` to multiples of large squares have arbitrarily small upper density. -/
theorem hasDensity_zero_aliquotSquareDivisorDisagreement_iff (P : Set ℕ) (k : ℕ) :
    (P ∩ aliquotSquareDivisorDisagreement k).HasDensity 0 ↔
      ∀ ε > (0 : ℝ), ∃ Y > 0,
        (P ∩ aliquotOrbitVisits k (largeSquareMultiples Y)).upperDensity < ε := by
  constructor
  · intro hD ε hε
    obtain ⟨Y, hY, htail⟩ := exists_largeSquareMultiples_upperDensity_lt hε
    have hcover : P ∩ aliquotOrbitVisits k (largeSquareMultiples Y) ⊆
        (P ∩ aliquotSquareDivisorDisagreement k) ∪ largeSquareMultiples Y := by
      rintro n ⟨hnP, j, hj, d, hd, hdvd⟩
      by_cases heq : squareDivisorBases (s^[j] n) = squareDivisorBases n
      · exact Or.inr ⟨d, hd, (Set.ext_iff.mp heq d).mp hdvd⟩
      · exact Or.inl ⟨hnP, j, hj, heq⟩
    refine ⟨Y, hY, (upperDensity_le_add_of_subset_union hcover).trans_lt ?_⟩
    simpa only [show (P ∩ aliquotSquareDivisorDisagreement k).upperDensity = 0 from
      hD.limsup_eq, zero_add] using htail
  · intro hvisits
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
    intro ε hε
    obtain ⟨Y, _, hvisit⟩ := hvisits ε hε
    let E := {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, 0 < d ∧ d ≤ Y ∧ ¬ (d ^ 2 ∣ n ↔ d ^ 2 ∣ s^[j] n)}
    have hE : E.upperDensity = 0 :=
      (hasBuckDensityZero_bounded_square_divisor_disagreement Y k).hasDensity_zero.limsup_eq
    have hcover : P ∩ aliquotSquareDivisorDisagreement k ⊆
        E ∪ (P ∩ aliquotOrbitVisits k (largeSquareMultiples Y)) := by
      rintro n ⟨hnP, j, hj, hne⟩
      by_cases he : n ∈ E
      · exact Or.inl he
      refine Or.inr ⟨hnP, ?_⟩
      by_contra hv
      have havoid (i : ℕ) (hi : i ≤ k) : s^[i] n ∉ largeSquareMultiples Y :=
        fun ht => hv ⟨i, hi, ht⟩
      apply hne
      symm
      apply squareDivisorBases_eq_of_bounded_agreement (havoid 0 (Nat.zero_le _)) (havoid j hj)
      intro d hd hle
      by_contra hdiff
      exact he ⟨j, hj, d, hd, hle, hdiff⟩
    apply eventually_lt_of_limsup_lt (u := (P ∩ aliquotSquareDivisorDisagreement k).partialDensity
      Set.univ) _ (isBoundedUnder_of ⟨1, Set.partialDensity_le_one _ Set.univ⟩)
    exact (upperDensity_le_add_of_subset_union hcover).trans_lt (by
      simpa only [hE, zero_add] using hvisit)

/-- Assuming Erdős #955, almost every start keeps precisely its initial square
divisors throughout a fixed finite orbit. -/
theorem hasDensity_zero_aliquotSquareDivisorDisagreement
    (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) :
    (aliquotSquareDivisorDisagreement k).HasDensity 0 := by
  have hiff := hasDensity_zero_aliquotSquareDivisorDisagreement_iff Set.univ k
  simp only [Set.univ_inter] at hiff
  apply hiff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_upperDensity_aliquot_orbit_visits_lt h k hε
  obtain ⟨Y, hY, htail⟩ := exists_largeSquareMultiples_upperDensity_lt hδ
  exact ⟨Y, hY, hbound _ htail⟩

/-- On a forward-invariant domain where the aliquot sum is injective,
square-divisor disagreement through any fixed time has natural density zero. -/
theorem hasDensity_zero_aliquotSquareDivisorDisagreement_of_injOn {P : Set ℕ}
    (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k : ℕ) :
    (P ∩ aliquotSquareDivisorDisagreement k).HasDensity 0 := by
  apply (hasDensity_zero_aliquotSquareDivisorDisagreement_iff P k).mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_upperDensity_aliquot_orbit_visits_lt_of_injOn k hε
  obtain ⟨Y, hY, htail⟩ := exists_largeSquareMultiples_upperDensity_lt hδ
  exact ⟨Y, hY, hbound P hmap hinj _ htail⟩

private theorem squarefree_disagreement_subset (k : ℕ) :
    {n : ℕ | ∃ j ≤ k, ¬ (Squarefree (s^[j] n) ↔ Squarefree n)} ⊆
      aliquotSquareDivisorDisagreement k := by
  have hsf (a : ℕ) : Squarefree a ↔ ∀ d ∈ squareDivisorBases a, IsUnit d := by
    simp only [Squarefree, squareDivisorBases, Set.mem_ofPred_eq, pow_two]
  rintro n ⟨j, hj, hchange⟩
  refine ⟨j, hj, fun heq => hchange ?_⟩
  rw [hsf (s^[j] n), hsf n, heq]

/-- Assuming Erdős #955, starts whose squarefree status changes by a fixed
time have density zero. -/
theorem hasDensity_zero_aliquot_squarefree_disagreement
    (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) :
    {n : ℕ | ∃ j ≤ k, ¬ (Squarefree (s^[j] n) ↔ Squarefree n)}.HasDensity 0 :=
  tendsto_const_nhds.squeeze (hasDensity_zero_aliquotSquareDivisorDisagreement h k)
    (fun _ => by positivity) (partialDensity_mono_nat (squarefree_disagreement_subset k))

/-- On a forward-invariant injective domain, starts whose squarefree status
changes by a fixed time have natural density zero. -/
theorem hasDensity_zero_aliquot_squarefree_disagreement_of_injOn {P : Set ℕ}
    (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k : ℕ) :
    (P ∩ {n : ℕ | ∃ j ≤ k, ¬ (Squarefree (s^[j] n) ↔ Squarefree n)}).HasDensity 0 :=
  tendsto_const_nhds.squeeze (hasDensity_zero_aliquotSquareDivisorDisagreement_of_injOn hmap hinj k)
    (fun _ => by positivity) (partialDensity_mono_nat (Set.inter_subset_inter_right P
      (squarefree_disagreement_subset k)))

end ErdosSwarm.Erdos955
