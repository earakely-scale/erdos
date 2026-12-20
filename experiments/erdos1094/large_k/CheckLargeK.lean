import ErdosSwarm

/-! Check the large-`k` bound for Erdős problem 1094 through the root import. -/

example {n k : ℕ} (hn : n ≤ 1000) (hk : 28 < k) (hkn : 2 * k ≤ n) :
    (n.choose k).minFac ≤ max (n / k) k :=
  ErdosSwarm.Erdos1094LargeK.minFac_le_of_28_lt hn hk hkn

example : (Nat.choose 1000 29).minFac ≤ max (1000 / 29) 29 :=
  ErdosSwarm.Erdos1094LargeK.minFac_le_of_28_lt (by norm_num) (by norm_num) (by norm_num)
