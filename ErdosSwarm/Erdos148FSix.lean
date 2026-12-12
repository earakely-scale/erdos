import ErdosSwarm.Erdos148FFive

/-!
# Erdős #148: `F 6 = 2320`

FC `Erdos148.F_first_values` (category `test`) lists `F 1, …, F 8`. `ErdosSwarm.Erdos148.F_five`
proves `F 5 = 72` with the search `sols k p q m`. That proof checks that the lists are distinct by
an increasing chain of numeric keys, which the kernel cannot do for the `2320` lists at `k = 6`.

Here `sols_nodup` proves for every `k` that the search never lists a solution twice: lists coming
from different first entries `x` start differently. Then `F_eq_length_of_sound` reduces `F k` to
the length of `sols k 1 1 0` once the kernel has checked that each list is an increasing solution.
For `k = 6` the search takes `27678` steps and lists `2320` solutions. Its largest entry is
`3263442 = 1806 · 1807`, in the Sylvester list `[2, 3, 7, 43, 1807, 3263442]`.
-/

namespace ErdosSwarm.Erdos148

/-- The search never lists the same solution twice. -/
theorem sols_nodup (k : ℕ) : ∀ p q m : ℕ, (sols k p q m).Nodup := by
  induction k with
  | zero =>
    intro p q m
    unfold sols
    split <;> simp
  | succ k ih =>
    intro p q m
    unfold sols
    split
    · exact List.nodup_nil
    · dsimp only
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => (ih _ _ _).map List.cons_injective, ?_⟩
      refine (List.nodup_range' ..).imp fun {a b} hab => ?_
      intro l hla hlb
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hla
      obtain ⟨u, -, hu⟩ := List.mem_map.mp hlb
      exact hab (List.cons_eq_cons.mp hu).1.symm

/-- `F k` is the number of lists of `sols k 1 1 0`, once the kernel has checked that they are
increasing solutions. Unlike `F_eq_length`, no check that the lists are distinct is needed. -/
theorem F_eq_length_of_sound (k : ℕ)
    (h : ∀ l ∈ sols k 1 1 0, l.Pairwise (· < ·) ∧ l.length = k ∧ 0 ∉ l ∧
      (l.map fun n : ℕ => (1 : ℚ) / n).sum = 1) :
    Erdos148.F k = (sols k 1 1 0).length := by
  have hinj : ∀ a ∈ sols k 1 1 0, ∀ b ∈ sols k 1 1 0, a.toFinset = b.toFinset → a = b := by
    intro a ha b hb hab
    refine List.Pairwise.eq_of_mem_iff (h a ha).1 (h b hb).1 fun n => ?_
    rw [← List.mem_toFinset, hab, List.mem_toFinset]
  rw [Erdos148.F, set_eq_sols k h, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((sols_nodup k 1 1 0).map_on hinj), List.length_map]

/-- Every list of the search for `k = 6` is an increasing solution with six entries. -/
theorem sols_six_sound : ∀ l ∈ sols 6 1 1 0, l.Pairwise (· < ·) ∧ l.length = 6 ∧ 0 ∉ l ∧
    (l.map fun n : ℕ => (1 : ℚ) / n).sum = 1 := by
  decide +kernel

/-- The search for `k = 6` lists `2320` solutions. -/
theorem sols_six_length : (sols 6 1 1 0).length = 2320 := by
  decide +kernel

/-- `F 6 = 2320`: the number of `6`-element sets of positive integers whose reciprocals sum
to `1`. -/
theorem F_six : Erdos148.F 6 = 2320 :=
  (F_eq_length_of_sound 6 sols_six_sound).trans sols_six_length

end ErdosSwarm.Erdos148
