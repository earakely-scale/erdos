import FormalConjectures.ErdosProblems.«887»
import ErdosSwarm.Erdos886

/-!
# Erdős #887 `variants.rosenfeld_infinite`: for `C = 16`, infinitely many `n` have four divisors
in `Ioo ⌊√n⌋₊ ⌈√n + C n^(1/4)⌉₊`

FC `Erdos887.erdos_887.variants.rosenfeld_infinite` (Erdős–Rosenfeld 1997) asks for a constant
`C > 0` such that infinitely many `n` have at least four divisors `d` with
`⌊√n⌋₊ < d < ⌈√n + C n^(1/4)⌉₊`.

This is a corollary of the #886 export `ErdosSwarm.Erdos886.rosenfeld_infinite`, which gives
infinitely many `n` with four divisors `d` in the real window `√n < d < √n + 16 n^(1/2 - 1/4)`.
Take `C = 16`. For a natural number `d`, `√n < d` gives `⌊√n⌋₊ < d` (`Nat.floor_lt`), and
`d < √n + 16 n^(1/4) ≤ ⌈√n + 16 n^(1/4)⌉₊` (`Nat.le_ceil`). So the #886 divisor set is contained
in the #887 one (`subset_divisorsIoo`).
-/

namespace ErdosSwarm.Erdos887

open Finset Real

/-- Every divisor in the #886 window `(n^(1/2), n^(1/2) + 16 n^(1/2 - 1/4))` lies in the #887
window `Ioo ⌊√n⌋₊ ⌈√n + 16 n^(1/4)⌉₊`. -/
theorem subset_divisorsIoo (n : ℕ) :
    _root_.Erdos886.Erdos886Divisors n (1/4) 16 ⊆
      {d ∈ Ioo ⌊√n⌋₊ ⌈√n + 16 * n ^ ((1 : ℝ) / 4)⌉₊ | d ∣ n} := by
  intro d hd
  unfold _root_.Erdos886.Erdos886Divisors at hd
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdvd, -⟩, hlo, hhi⟩ := hd
  rw [← Real.sqrt_eq_rpow] at hlo hhi
  have he : (1/2 - 1/4 : ℝ) = (1 : ℝ) / 4 := by norm_num
  rw [he] at hhi
  rw [Finset.mem_filter, Finset.mem_Ioo]
  refine ⟨⟨(Nat.floor_lt (Real.sqrt_nonneg _)).2 hlo, ?_⟩, hdvd⟩
  exact_mod_cast lt_of_lt_of_le hhi (Nat.le_ceil _)

/-- FC `Erdos887.erdos_887.variants.rosenfeld_infinite`, with `C = 16`. -/
theorem rosenfeld_infinite : type_of% @_root_.Erdos887.erdos_887.variants.rosenfeld_infinite := by
  refine ⟨16, by norm_num, Set.infinite_coe_iff.2 ?_⟩
  exact ErdosSwarm.Erdos886.rosenfeld_infinite.mono fun n hn =>
    le_trans hn (Finset.card_le_card (subset_divisorsIoo n))

end ErdosSwarm.Erdos887
