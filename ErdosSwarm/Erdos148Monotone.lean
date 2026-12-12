import ErdosSwarm.Erdos148FFive

/-!
# Erdős #148: the solution sets are finite and `F` is monotone from `k = 2`

For FC's `Erdos148.F k`, the number of `k`-element sets of positive integers whose reciprocals sum
to `1`:

* `solutionSet_finite`: for every `k` the set counted by `F k` is finite. It lies in the image of
  the finite search `sols k 1 1 0`, by `mem_sols`, so `F k` counts actual solutions.
* `F_le_F_succ`: `F k ≤ F (k + 1)` for `k ≥ 2`. Replacing the largest element `m` of a solution
  by `m + 1` and `m (m + 1)` uses `1 / m = 1 / (m + 1) + 1 / (m (m + 1))`. For `m ≥ 2` the new
  elements are distinct and exceed every other element. The largest element of the image is
  `m (m + 1)`, which determines `m`, so the map is injective. (`F 1 = 1 > 0 = F 2`, so `k ≥ 2` is
  needed.)
* `F_pos`: `0 < F k` for `k ≥ 3`, from `F 3 = 1`.
-/

namespace ErdosSwarm.Erdos148

open Finset

/-- FC's set of `k`-element representations of `1` is finite for every `k`. -/
theorem solutionSet_finite (k : ℕ) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.Finite := by
  apply (((sols k 1 1 0).map List.toFinset).toFinset : Set (Finset ℕ)).toFinite.subset
  rintro S ⟨hS, h0, hsum⟩
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => Nat.pos_of_ne_zero fun h => h0 (h ▸ hn)
  obtain ⟨l, hl, rfl⟩ := mem_sols k 1 1 0 S one_pos hS hpos (by rw [hsum]; norm_num)
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨l, hl, rfl⟩

/-- Split the largest element `m` of `S` into `m + 1` and `m (m + 1)`. -/
def splitMax (S : Finset ℕ) : Finset ℕ :=
  insert (S.sup id + 1) (insert ((S.sup id) * (S.sup id + 1)) (S.erase (S.sup id)))

private theorem two_le_sup {S : Finset ℕ} (hS : 2 ≤ S.card) (h0 : 0 ∉ S) : 2 ≤ S.sup id := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun h => h0 (h ▸ hb)
  have hla : a ≤ S.sup id := Finset.le_sup (f := id) ha
  have hlb : b ≤ S.sup id := Finset.le_sup (f := id) hb
  omega

private theorem sup_mem {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup S hS id
  rw [hxs]; exact hx

private theorem sup_splitMax {S : Finset ℕ} (hS : 2 ≤ S.card) (h0 : 0 ∉ S) :
    (splitMax S).sup id = S.sup id * (S.sup id + 1) := by
  have h2 := two_le_sup hS h0
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    simp only [splitMax, Finset.mem_insert, Finset.mem_erase] at hb
    rcases hb with rfl | rfl | ⟨_, hb⟩
    · simp only [id]; nlinarith
    · exact le_rfl
    · have := Finset.le_sup (f := id) hb
      simp only [id] at this ⊢; nlinarith
  · exact Finset.le_sup (f := id) (by simp [splitMax])

private theorem splitMax_mem {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1) :
    splitMax S ∈ {S : Finset ℕ | S.card = k + 1 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  obtain ⟨hcard, h0, hsum⟩ := hS
  set m := S.sup id with hm
  have h2 : 2 ≤ m := two_le_sup (hcard ▸ hk) h0
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmS : m ∈ S := sup_mem hne
  have hle : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_sup (f := id) hx
  have hA : m * (m + 1) ∉ S.erase m := by
    intro h
    have := hle _ (Finset.mem_of_mem_erase h)
    nlinarith
  have hB : m + 1 ∉ insert (m * (m + 1)) (S.erase m) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨by nlinarith, fun h => ?_⟩
    have := hle _ h.2
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [splitMax, ← hm]
    rw [Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem hA,
      Finset.card_erase_of_mem hmS, hcard]
    omega
  · simp only [splitMax, ← hm, Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨by omega, by positivity, fun h => h0 h.2⟩
  · simp only [splitMax, ← hm]
    rw [Finset.sum_insert hB, Finset.sum_insert hA]
    rw [← Finset.add_sum_erase S _ hmS] at hsum
    have hmq : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have key : (1 : ℚ) / ((m : ℚ) + 1) + 1 / ((m : ℚ) * ((m : ℚ) + 1)) = 1 / (m : ℚ) := by
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    push_cast at hsum ⊢
    linarith

private theorem splitMax_injOn (k : ℕ) (hk : 2 ≤ k) :
    Set.InjOn splitMax {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  rintro S ⟨hS, h0, -⟩ T ⟨hT, h0', -⟩ hST
  have hS2 : 2 ≤ S.card := hS ▸ hk
  have hT2 : 2 ≤ T.card := hT ▸ hk
  have hsup := sup_splitMax hS2 h0
  rw [hST, sup_splitMax hT2 h0'] at hsup
  have hmm : S.sup id = T.sup id := by
    rcases lt_trichotomy (S.sup id) (T.sup id) with h | h | h
    · exfalso; nlinarith
    · exact h
    · exfalso; nlinarith
  have hmS : S.sup id ∈ S := sup_mem (Finset.card_pos.mp (by omega))
  have hmT : T.sup id ∈ T := sup_mem (Finset.card_pos.mp (by omega))
  have hrec : ∀ U : Finset ℕ, 2 ≤ U.card → 0 ∉ U →
      ((splitMax U).erase (U.sup id + 1)).erase (U.sup id * (U.sup id + 1)) = U.erase (U.sup id) := by
    intro U hU hU0
    have h2 := two_le_sup hU hU0
    have hle : ∀ x ∈ U, x ≤ U.sup id := fun x hx => Finset.le_sup (f := id) hx
    ext x
    simp only [splitMax, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hx1, hx2, (rfl | rfl | ⟨hx3, hx4⟩)⟩
      · exact absurd rfl hx2
      · exact absurd rfl hx1
      · exact ⟨hx3, hx4⟩
    · rintro ⟨hx3, hx4⟩
      have := hle x hx4
      refine ⟨by nlinarith, by omega, Or.inr (Or.inr ⟨hx3, hx4⟩)⟩
  have hE : S.erase (S.sup id) = T.erase (T.sup id) := by
    rw [← hrec S hS2 h0, ← hrec T hT2 h0', hST, hmm]
  rw [← Finset.insert_erase hmS, ← Finset.insert_erase hmT, hE, hmm]

/-- `F k ≤ F (k + 1)` for `k ≥ 2`: split the largest denominator `m` into `m + 1` and
`m (m + 1)`. -/
theorem F_le_F_succ (k : ℕ) (hk : 2 ≤ k) : Erdos148.F k ≤ Erdos148.F (k + 1) := by
  unfold Erdos148.F
  exact Set.ncard_le_ncard_of_injOn splitMax (fun S hS => splitMax_mem hk hS)
    (splitMax_injOn k hk) (solutionSet_finite (k + 1))

/-- `F` is monotone on `k ≥ 2`. -/
theorem F_monotoneOn : MonotoneOn Erdos148.F (Set.Ici 2) := by
  intro a ha b _ hab
  clear ‹b ∈ Set.Ici 2›
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (F_le_F_succ n (le_trans (Set.mem_Ici.mp ha) hn))

/-- `0 < F k` for every `k ≥ 3`. -/
theorem F_pos (k : ℕ) (hk : 3 ≤ k) : 0 < Erdos148.F k := by
  have h3 : Erdos148.F 3 = 1 := Erdos148.F_three
  have := F_monotoneOn (show (3 : ℕ) ∈ Set.Ici 2 by simp) (show k ∈ Set.Ici 2 by simp; omega) hk
  omega

end ErdosSwarm.Erdos148
