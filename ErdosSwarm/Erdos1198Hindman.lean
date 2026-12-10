import Mathlib
import FormalConjectures.ErdosProblems.«1198»

/-!
# Erdős #1198: Hindman's theorem with a strictly increasing positive sequence

Formal Conjectures' solved variant `Erdos1198.erdos_1198.variants.hindman` (Hindman 1974): for
every `2`-colouring `c` of `ℕ` there is a strictly increasing `a : ℕ → ℕ` with `0 < a 0` and a
colour `col` such that every sum `∑ i ∈ T, a i` over a nonempty finite `T` has colour `col`.

Mathlib's `Hindman.FS_partition_regular` (the strong form, via idempotent ultrafilters) is applied
to the FS-set of the positive stream `n ↦ n + 1`, covered by the two sets
`{m | c m = i ∧ 0 < m}`. This gives a stream `b` whose FS-set lies in one of them, so every
`b i` is positive and every finite sum of distinct terms of `b` has the same colour.

Mathlib's `b` need not be increasing, so `a` is built from consecutive blocks of `b`: block `j`
is `Finset.Ico (start j) (start (j + 1))`, its length is one more than the previous block sum
(taken to be `0` before block `0`), and `a j` is its sum. So block `0` has length `1` and block
`j + 1` has length `a j + 1`. Each `b i ≥ 1`, so `a 0 ≥ 1` and, for every `j`,
`a (j + 1) ≥ (length of block j + 1) = a j + 1`. A sum of `a`
over a nonempty `T` is the sum of `b` over the disjoint union of the blocks in `T`, a nonempty
set of indices, so `Hindman.FS.finsetSum` puts it in the FS-set of `b`.

Status: Lean-checked, unconditional; a solved variant. The main `erdos_1198` is research solved
in Formal Conjectures (answer no, by Smith's 1995 counterexample) and is not proved here.
-/

namespace ErdosSwarm.Erdos1198

open Finset

/-- Block bookkeeping for a stream `b`: `blk b j = (start of block j, sum of block j - 1)`,
with a dummy previous sum `0` before block `0`. Block `j` has length `(blk b j).2 + 1`. -/
def blk (b : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 => ((blk b j).1 + (blk b j).2 + 1,
      ∑ i ∈ Finset.Ico (blk b j).1 ((blk b j).1 + (blk b j).2 + 1), b i)

/-- The block sums: `blockSeq b j` is the sum of `b` over block `j`. -/
def blockSeq (b : ℕ → ℕ) (j : ℕ) : ℕ := (blk b (j + 1)).2

theorem blk_succ_fst (b : ℕ → ℕ) (j : ℕ) :
    (blk b (j + 1)).1 = (blk b j).1 + (blk b j).2 + 1 := rfl

theorem blockSeq_eq (b : ℕ → ℕ) (j : ℕ) :
    blockSeq b j = ∑ i ∈ Finset.Ico (blk b j).1 (blk b (j + 1)).1, b i := rfl

theorem blk_fst_strictMono (b : ℕ → ℕ) : StrictMono fun j => (blk b j).1 :=
  strictMono_nat_of_lt_succ fun j => by rw [blk_succ_fst]; omega

/-- With positive terms, a block sum exceeds the previous one. -/
theorem lt_blockSeq (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (j : ℕ) :
    (blk b j).2 < blockSeq b j := by
  unfold blockSeq
  change (blk b j).2 < ∑ i ∈ Finset.Ico (blk b j).1 ((blk b j).1 + (blk b j).2 + 1), b i
  calc (blk b j).2 < ((blk b j).2 + 1) * 1 := by omega
    _ = ∑ _i ∈ Finset.Ico (blk b j).1 ((blk b j).1 + (blk b j).2 + 1), 1 := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
    _ ≤ _ := sum_le_sum fun i _ => hb i

theorem blockSeq_strictMono (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) : StrictMono (blockSeq b) :=
  strictMono_nat_of_lt_succ fun j => lt_blockSeq b hb (j + 1)

theorem blockSeq_pos (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) : 0 < blockSeq b 0 :=
  lt_of_le_of_lt (Nat.zero_le _) (lt_blockSeq b hb 0)

/-- A sum of block sums over `T` is the sum of `b` over the union of the blocks. -/
theorem sum_blockSeq (b : ℕ → ℕ) (T : Finset ℕ) :
    ∑ j ∈ T, blockSeq b j =
      ∑ i ∈ T.biUnion (fun j => Finset.Ico (blk b j).1 (blk b (j + 1)).1), b i := by
  rw [sum_biUnion]
  · rfl
  · intro j _ j' _ hjj'
    have hm := blk_fst_strictMono b
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_Ico] at hi hi'
    rcases lt_or_gt_of_ne hjj' with h | h
    · have := hm.monotone (show j + 1 ≤ j' from h); omega
    · have := hm.monotone (show j' + 1 ≤ j from h); omega

theorem biUnion_blocks_nonempty (b : ℕ → ℕ) {T : Finset ℕ} (hT : T.Nonempty) :
    (T.biUnion (fun j => Finset.Ico (blk b j).1 (blk b (j + 1)).1)).Nonempty := by
  obtain ⟨j, hj⟩ := hT
  exact ⟨(blk b j).1, mem_biUnion.2 ⟨j, hj, Finset.mem_Ico.2
    ⟨le_rfl, blk_fst_strictMono b (Nat.lt_succ_self j)⟩⟩⟩

/-- Every element of the FS-set of a positive stream is positive. -/
theorem pos_of_mem_FS {a : Stream' ℕ} (ha : ∀ i, 0 < a.get i) {m : ℕ} (hm : m ∈ Hindman.FS a) :
    0 < m := by
  induction hm with
  | head' b => exact ha 0
  | tail' b n _ ih => exact ih fun i => ha (i + 1)
  | cons' b n _ _ => exact Nat.add_pos_left (ha 0) n

/-- **Hindman's theorem** for `2`-colourings of `ℕ`, with a strictly increasing positive
sequence (FC `Erdos1198.erdos_1198.variants.hindman`). -/
theorem hindman : ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
    ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col := by
  intro c
  let part : Fin 2 → Set ℕ := fun i => {m | c m = i ∧ 0 < m}
  let s : Set (Set ℕ) := Set.range part
  have sfin : s.Finite := Set.finite_range part
  let a₀ : Stream' ℕ := fun n => n + 1
  have scov : Hindman.FS a₀ ⊆ ⋃₀ s := by
    intro m hm
    have hpos : 0 < m := pos_of_mem_FS (fun i => Nat.succ_pos i) hm
    exact Set.mem_sUnion.2 ⟨part (c m), ⟨c m, rfl⟩, rfl, hpos⟩
  obtain ⟨C, ⟨col, rfl⟩, b, hb⟩ := Hindman.FS_partition_regular a₀ s sfin scov
  have hbpos : ∀ i, 0 < b i := fun i => (hb (Hindman.FS.singleton b i)).2
  refine ⟨blockSeq b, blockSeq_strictMono b hbpos, blockSeq_pos b hbpos, col, ?_⟩
  intro T hT
  have key := hb (Hindman.FS.finsetSum b _ (biUnion_blocks_nonempty b hT))
  have e : ∑ i ∈ T, blockSeq b i =
      ∑ i ∈ T.biUnion (fun j => Finset.Ico (blk b j).1 (blk b (j + 1)).1), b i :=
    sum_blockSeq b T
  rw [e]
  exact key.1

end ErdosSwarm.Erdos1198
