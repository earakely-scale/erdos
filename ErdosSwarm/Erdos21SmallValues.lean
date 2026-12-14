import ErdosSwarm.Erdos21Small
import ErdosSwarm.Erdos21FThree
import ErdosSwarm.Erdos21Lower
import ErdosSwarm.Erdos21FFourLower
import ErdosSwarm.Erdos21FFive

/-!
# `f 3 = 6`, and the small values of Erdős #21 reduce to `13 ≤ f 5`

The greedy bound `Lower.greedy` gives `4k ≤ |G| + b` with `b = (2n - 2 + a) / 3 + 1 + a` and
`a = n / 2 - 1`. An Erdős–Lovász family of order `n` satisfies its hypotheses for `k = n - 1`.

* `n = 3`, `k = 2`: `a = 0`, `b = 2`, so `8 ≤ |F| + 2` and `|F| ≥ 6` (`six_le_card`). With the
  six Fano lines of `f_three_le` this gives Tripathi's value `f 3 = 6` (`f_three`).
* `n = 5`, `k = 4`: `a = 1`, `b = 5`, so `16 ≤ |F| + 5` and `|F| ≥ 11` (`eleven_le_card`), hence
  `11 ≤ f 5 ≤ 13` (`eleven_le_f_five`, with `f_five_le`).

The other values in FC's `erdos_21.variants.small_values` are already proved: `f_one`, `f_two`
(`Erdos21Small`), `f_four` (`Erdos21FFourLower`) and `f_five_le` (`Erdos21FFive`). So the FC
statement holds exactly when `13 ≤ f 5`, the lower half of Barát–Wanless's `f 5 = 13`
(`small_values_iff`).
-/

namespace ErdosSwarm.Erdos21

/-- An Erdős–Lovász family of order three has at least six members: `Lower.greedy` at `n = 3`,
`k = 2` reads `8 ≤ |F| + 2`. -/
theorem six_le_card (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 3 F) :
    6 ≤ F.card := by
  have := (Lower.greedy 3 (by norm_num) 2 F hF.1 hF.2.1 hF.2.2).2.2
  omega

/-- `6 ≤ f 3`: no Erdős–Lovász family of order three has fewer than six members. -/
theorem six_le_f_three : 6 ≤ Erdos21.f 3 := by
  unfold Erdos21.f
  exact le_csInf ⟨_, _, isErdosLovaszFamily_powersetCard 3 (by norm_num), rfl⟩
    (by rintro m ⟨F, hF, rfl⟩; exact six_le_card F hF)

/-- Tripathi's value: `f 3 = 6`. -/
theorem f_three : Erdos21.f 3 = 6 := le_antisymm f_three_le six_le_f_three

/-- An Erdős–Lovász family of order five has at least eleven members: `Lower.greedy` at `n = 5`,
`k = 4` reads `16 ≤ |F| + 5`. -/
theorem eleven_le_card (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 5 F) :
    11 ≤ F.card := by
  have := (Lower.greedy 5 (by norm_num) 4 F hF.1 hF.2.1 hF.2.2).2.2
  omega

/-- `11 ≤ f 5`. With `f_five_le` this gives `11 ≤ f 5 ≤ 13`. -/
theorem eleven_le_f_five : 11 ≤ Erdos21.f 5 := by
  unfold Erdos21.f
  exact le_csInf ⟨_, _, isErdosLovaszFamily_powersetCard 5 (by norm_num), rfl⟩
    (by rintro m ⟨F, hF, rfl⟩; exact eleven_le_card F hF)

/-- FC's solved variant `erdos_21.variants.small_values` holds exactly when `13 ≤ f 5`. -/
theorem small_values_iff :
    type_of% @_root_.Erdos21.erdos_21.variants.small_values ↔ 13 ≤ Erdos21.f 5 := by
  constructor
  · rintro ⟨-, -, -, -, h5⟩
    omega
  · intro h
    exact ⟨f_one, f_two, f_three, f_four, le_antisymm f_five_le h⟩

end ErdosSwarm.Erdos21
