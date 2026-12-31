import ErdosSwarm.Erdos30MinLengthGaps

/-!
# How often `h` takes each value in Erdős Problem 30

`minLength k` is the least `N` with `k ≤ h N`, so `h N = k` holds exactly for the `N` with
`minLength k ≤ N < minLength (k + 1)`. Hence exactly `minLength (k + 1) - minLength k` values of
`N`, counted from `N = 0`, satisfy `h N = k`.

Both statements are direct consequences of `minLength_le_iff`. They give no new bound for `h`.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- `h N = k` exactly when `N` lies in `[minLength k, minLength (k + 1))`. -/
theorem h_eq_iff_mem_minLength_Ico (N k : ℕ) :
    h N = k ↔ N ∈ Finset.Ico (minLength k) (minLength (k + 1)) := by
  rw [Finset.mem_Ico, minLength_le_iff, ← not_le, minLength_le_iff]
  omega

/-- Exactly `minLength (k + 1) - minLength k` natural numbers `N` satisfy `h N = k`. -/
theorem ncard_h_eq_minLength_gap (k : ℕ) :
    {N : ℕ | h N = k}.ncard = minLength (k + 1) - minLength k := by
  have hs : {N : ℕ | h N = k} = ↑(Finset.Ico (minLength k) (minLength (k + 1))) :=
    Set.ext fun N => h_eq_iff_mem_minLength_Ico N k
  rw [hs, Set.ncard_coe_finset, Nat.card_Ico]

end ErdosSwarm.Erdos30
