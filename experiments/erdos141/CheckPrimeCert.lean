import ErdosSwarm

/-! # Pratt certificates: a 13-digit prime and a 40-digit prime with nested certificates -/

open ErdosSwarm.PrimeCert

theorem prime_1107819732821 : Nat.Prime 1107819732821 :=
  prime_of_lucas 1107819732821 2 [(2, 2), (5, 1), (23, 1), (37, 1), (2837, 1), (22943, 1)]
    (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
    (by decide +kernel)
    (by decide +kernel)

theorem prime_126063871 : Nat.Prime 126063871 :=
  prime_of_lucas 126063871 3 [(2, 1), (3, 1), (5, 1), (29, 1), (47, 1), (3083, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_279318161 : Nat.Prime 279318161 :=
  prime_of_lucas 279318161 3 [(2, 4), (5, 1), (11, 1), (17, 1), (18671, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_16336883603 : Nat.Prime 16336883603 :=
  prime_of_lucas 16336883603 2 [(2, 1), (13, 1), (191, 1), (821, 1), (4007, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_65739506632585001653 : Nat.Prime 65739506632585001653 :=
  prime_of_lucas 65739506632585001653 5 [(2, 2), (3, 1), (107, 1), (379, 1), (8269, 1), (16336883603, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_16336883603⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_4629629629629629629629629629629629687 : Nat.Prime 4629629629629629629629629629629629687 :=
  prime_of_lucas 4629629629629629629629629629629629687 5 [(2, 1), (126063871, 1), (279318161, 1), (65739506632585001653, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_126063871, prime_279318161, prime_65739506632585001653⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_250000000000000000000000000000000003099 : Nat.Prime 250000000000000000000000000000000003099 :=
  prime_of_lucas 250000000000000000000000000000000003099 10 [(2, 1), (3, 3), (4629629629629629629629629629629629687, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_4629629629629629629629629629629629687⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_1000000000000000000000000000000000012397 : Nat.Prime 1000000000000000000000000000000000012397 :=
  prime_of_lucas 1000000000000000000000000000000000012397 2 [(2, 2), (250000000000000000000000000000000003099, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_250000000000000000000000000000000003099⟩)
    (by decide +kernel) (by decide +kernel)

/--
info: 'ErdosSwarm.PrimeCert.prime_of_lucas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prime_of_lucas

/-- info: 'prime_1107819732821' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prime_1107819732821

/--
info: 'prime_1000000000000000000000000000000000012397' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prime_1000000000000000000000000000000000012397
