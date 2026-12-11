import ErdosSwarm.Erdos261Walk.C0
import ErdosSwarm.Erdos261Walk.C1
import ErdosSwarm.Erdos261Walk.C2
import ErdosSwarm.Erdos261Walk.C3
import ErdosSwarm.Erdos261Walk.C4
import ErdosSwarm.Erdos261Walk.C5
import ErdosSwarm.Erdos261Walk.C6
import ErdosSwarm.Erdos261Walk.C7

/-!
# Erdős #261: every `n` with `0 < n ≤ 10000` has the property

Chains the chunk runs `run0`, …, `run7` with `run_sound`. The last mask is
`2 ^ (10000 + 1) - 4`, so every `2 ≤ n ≤ 10000` is a good start.
-/

namespace ErdosSwarm.Erdos261Walk

theorem goodUpTo_10000 : GoodUpTo 10000 := by
  have h := inv_nil
  replace h := run_sound run0 h
  replace h := run_sound run1 h
  replace h := run_sound run2 h
  replace h := run_sound run3 h
  replace h := run_sound run4 h
  replace h := run_sound run5 h
  replace h := run_sound run6 h
  replace h := run_sound run7 h
  exact goodUpTo_of_inv h

theorem le_10000 {n : ℕ} (hn_pos : 0 < n) (hn : n ≤ 10000) : _root_.Erdos261.Erdos261Prop n :=
  prop_of_goodUpTo goodUpTo_10000 hn_pos hn

end ErdosSwarm.Erdos261Walk
