import ErdosSwarm.Erdos20MarkMatching
import ErdosSwarm.Erdos20SpreadReduction

/-!
# A logarithmic-base upper bound for the sunflower threshold

Take a spread link, find disjoint members there, then put the core back.
This uses the spread method of Alweiss, Lovett, Wu and Zhang
and gives an explicit logarithmic dependence on rank. The base
still grows with the rank, so the fixed-base question remains open.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

variable {n k l : ℕ}

/-- The same number of colors suffices for every rank below 2 ^ l. -/
theorem f_le_of_lt_two_pow (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : n < 2 ^ l) :
    f n k ≤ (32 * k * l) ^ n + 1 := by
  classical
  have pos : 1 ≤ l := by
    by_contra! h
    rw [show l = 0 by omega, pow_zero] at hl
    omega
  apply Nat.sInf_le
  intro α F ⟨hu, hc⟩
  obtain ⟨T, hT, mem⟩ := exists_finset_family hn (by omega : 0 < F.ncard) hu
  have rank (A) (ha : A ∈ T) : A.card = n := by
    simpa only [Set.ncard_coe_finset] using hu _ ((mem A).mp ha)
  obtain ⟨K, lt, rk, large, spread, -⟩ :=
    exists_strictSpread_coreLink rank (by omega : (32 * k * l) ^ n < T.card)
  obtain ⟨D, sub, size, disj⟩ := Mark.matching hk pos spread (card_pos.mp (by omega))
    (by
      intro B hb
      rw [← card_pos, rk _ hb]
      omega)
  have flower : HasFlower k (coreLink T K) :=
    ⟨D, sub, size, ∅, fun _ ha _ hb ne => disjoint_iff_inter_eq_empty.mp (disj ha hb ne)⟩
  obtain ⟨G, hg, hsize, R, hR⟩ := flower.of_coreLink
  refine ⟨((↑) : Finset α → Set α) '' (G : Set _), ?_, ?_, (R : Set α), ?_⟩
  · rintro _ ⟨A, ha, rfl⟩
    exact (mem A).mp (hg ha)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hsize]
  · rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ ne
    rw [← coe_inter, hR A ha B hb (fun e => ne (by rw [e]))]

theorem f_le_log (hn : 1 ≤ n) (hk : 1 ≤ k) :
    f n k ≤ (32 * k * (Nat.log 2 n + 1)) ^ n + 1 :=
  f_le_of_lt_two_pow hn hk (Nat.lt_pow_succ_log_self (by decide) _)

end ErdosSwarm.Erdos20
