import ErdosSwarm.Erdos20Growth

/-!
# Monotonicity in the number of petals

Selecting any `k` petals from an `l`-petal sunflower preserves its common intersection.
Thus every family avoiding `k` petals also avoids `l` petals when `2 ≤ k ≤ l`.
This orders the thresholds and their growth rates. It does not decide Erdős #20.
-/

namespace ErdosSwarm.Erdos20

open _root_.Erdos20 (f)

/-- Requiring more petals can only increase the sunflower threshold. -/
theorem f_le_f_of_petals_le {n k l : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hkl : k ≤ l) :
    f n k ≤ f n l := by
  apply le_of_forall_lt
  intro t ht
  obtain ⟨α, F, hu, hc, hfree⟩ := (lt_f_iff_exists_sunflower_free hn hk).mp ht
  apply (lt_f_iff_exists_sunflower_free hn (hk.trans hkl)).mpr
  refine ⟨α, F, hu, hc, ?_⟩
  rintro ⟨S, hS, hsize, K, hK⟩
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_card_eq (hkl.trans_eq hsize.symm)
  exact hfree ⟨T, hT.trans hS, hcard, K, hK.mono hT⟩

/-- The same order holds after taking roots and the supremum over positive ranks. -/
theorem growthRate_le_of_petals_le {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    growthRate k ≤ growthRate l := by
  apply iSup_mono
  intro n
  have h := Nat.sub_le_sub_right (f_le_f_of_petals_le n.pos hk hkl) 1
  exact ENNReal.rpow_le_rpow (by exact_mod_cast h) (by positivity)

end ErdosSwarm.Erdos20
