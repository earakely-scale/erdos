import ErdosSwarm

/-!
Fixture for Erdős #1198, `variants.hindman` (Hindman's theorem for `2`-colourings of `ℕ`, with a
strictly increasing positive sequence).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos1198

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1198.erdos_1198.variants.hindman :=
  ErdosSwarm.Results.erdos_1198_variants_hindman

namespace Erdos1198

open Finset

-- the FC statement, token for token (FC 1198.lean, inside `namespace Erdos1198` with `open Finset`)
example :
    ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col :=
  ErdosSwarm.Results.erdos_1198_variants_hindman

end Erdos1198

-- an instance: the parity colouring has a strictly increasing positive sequence whose finite
-- sums all have one parity (here the sums must all be even)
example : ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
    ∀ T : Finset ℕ, T.Nonempty → (if (∑ i ∈ T, a i) % 2 = 0 then 0 else 1 : Fin 2) = col :=
  ErdosSwarm.Results.erdos_1198_variants_hindman fun n => if n % 2 = 0 then 0 else 1

-- the block construction on the all-ones stream: blocks `{0}`, `{1,2}`, `{3,4,5}`, `{6,…,9}`
example : (blk (fun _ => 1) 1, blk (fun _ => 1) 2, blk (fun _ => 1) 3, blk (fun _ => 1) 4) =
    ((1, 1), (3, 2), (6, 3), (10, 4)) := by decide
example : (List.range 4).map (blockSeq fun _ => 1) = [1, 2, 3, 4] := by decide

-- on the stream `i ↦ i + 1`: blocks `{0}`, `{1,2}`, `{3,…,8}`, so block sums `1`, `5`, `39`
example : (List.range 3).map (blockSeq fun i => i + 1) = [1, 5, 39] := by decide

-- each block is one longer than the previous block sum, so the block sums increase
example (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (j : ℕ) : blockSeq b j < blockSeq b (j + 1) :=
  blockSeq_strictMono b hb (Nat.lt_succ_self j)

-- a sum over `T = {0, 2}` of block sums is a sum of `b` over the union of blocks `0` and `2`
example : ∑ j ∈ ({0, 2} : Finset ℕ), blockSeq (fun i => i + 1) j =
    ∑ i ∈ ({0, 3, 4, 5, 6, 7, 8} : Finset ℕ), (i + 1) := by decide

-- the FS-set of the positive stream `n ↦ n + 1` has only positive elements
example (m : ℕ) (hm : m ∈ Hindman.FS (fun n => n + 1 : Stream' ℕ)) : 0 < m :=
  pos_of_mem_FS (fun i => Nat.succ_pos i) hm

/-- info: 'ErdosSwarm.Results.erdos_1198_variants_hindman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1198_variants_hindman
