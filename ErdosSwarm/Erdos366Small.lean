import FormalConjectures.ErdosProblems.«366»
import ErdosSwarm.Erdos366Check

/-!
# Erdős Problem 366 for small `n`

FC `erdos_366` (research open) asks for an `n > 0` with `n` 2-full and `n + 1` 3-full.
`erdos_366_le_1000000` proves there is none with `n ≤ 1000000`. Since a 3-full number is
2-full, `erdos_366_weaker_le_1000000` gets the same bound for FC `erdos_366.variants.weaker`
(research open: two consecutive 3-full numbers).

By `Erdos366Check.mod_216`, such an `n` has `n % 216 ∈ rs` (39 residues), and `n ≤ 1000000`
gives `n / 216 < 4630`. The kernel block `block` runs `good` on `216 q + r` for every `q < 4630`
and `r ∈ rs`, and `good_sound` turns each success into a contradiction.
-/

namespace ErdosSwarm.Erdos366Small

open Nat ErdosSwarm.Erdos366Check

/-- `good216 q` for every `q < 4630`, by one `decide +kernel` (about 45 s). -/
theorem block : (List.range' 0 4630).all good216 = true := by decide +kernel

/-- FC `erdos_366` (research open) for `n ≤ 1000000`: no `0 < n ≤ 10⁶` has `n` 2-full and
`n + 1` 3-full. -/
theorem erdos_366_le_1000000 :
    ¬ ∃ n > 0, n ≤ 1000000 ∧ (2).Full n ∧ (3).Full (n + 1) := by
  rintro ⟨n, hn0, hn, h2, h3⟩
  have hg := of_block block (Nat.zero_le (n / 216)) (by omega : n / 216 < 0 + 4630)
  rw [good216, List.all_eq_true] at hg
  have hr := hg (n % 216) (mod_216 h2 h3)
  rw [Nat.div_add_mod, Bool.or_eq_true, Nat.beq_eq] at hr
  rcases hr with hr | hr
  · omega
  · exact good_sound hn hr ⟨h2, h3⟩

/-- FC `erdos_366.variants.weaker` (research open) for `n ≤ 1000000`: no `0 < n ≤ 10⁶` has `n`
and `n + 1` both 3-full. -/
theorem erdos_366_weaker_le_1000000 :
    ¬ ∃ n > 0, n ≤ 1000000 ∧ (3).Full n ∧ (3).Full (n + 1) := by
  rintro ⟨n, hn0, hn, h3, h3'⟩
  exact erdos_366_le_1000000 ⟨n, hn0, hn, Nat.full_of_le_full 2 n (by norm_num) h3, h3'⟩

end ErdosSwarm.Erdos366Small
