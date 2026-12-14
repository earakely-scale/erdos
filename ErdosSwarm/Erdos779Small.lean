import FormalConjectures.ErdosProblems.«779»
import ErdosSwarm.PrimeCert

/-!
# Erdős Problem 779 for `1 ≤ n ≤ 40`

Deaconescu's conjecture (Erdős Problem 779): with `P = p₀ ⋯ pₙ` the product of the first `n + 1`
primes, some prime `p` with `pₙ < p < P` makes `P + p` prime. This file proves it for
`1 ≤ n ≤ 40` (`erdos_779_le_40`), stated as the Formal Conjectures `erdos_779` with the extra
hypothesis `n ≤ 40`.

For each `n` the witness `p` is the least prime above `pₙ` for which `P + p` is prime and
`P + p - 1` factors quickly (it is the least prime with `P + p` prime for most `n`). Primes up to `10⁷`
are checked by `norm_num`; larger ones, up to the 71-digit `P + p` at `n = 40`, by Pratt
certificates (`ErdosSwarm.PrimeCert.prime_of_lucas`) whose factorizations were found offline by
sympy. The values `nth Nat.Prime i` come from `Nat.nth_count` with `Nat.count` evaluated by
`decide +kernel`.
-/

namespace ErdosSwarm.Erdos779Small

open Finset Nat ErdosSwarm.PrimeCert

private theorem prime_223092907 : Nat.Prime 223092907 :=
  prime_of_lucas 223092907 2 [(2, 1), (3, 1), (37, 1), (263, 1), (3821, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6469693291 : Nat.Prime 6469693291 :=
  prime_of_lucas 6469693291 3 [(2, 1), (3, 3), (5, 1), (2677, 1), (8951, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_200560490197 : Nat.Prime 200560490197 :=
  prime_of_lucas 200560490197 2 [(2, 2), (3, 1), (11, 1), (311, 1), (4885523, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_319583899 : Nat.Prime 319583899 :=
  prime_of_lucas 319583899 2 [(2, 1), (3, 2), (31, 1), (463, 1), (1237, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_82452645943 : Nat.Prime 82452645943 :=
  prime_of_lucas 82452645943 3 [(2, 1), (3, 1), (43, 1), (319583899, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_319583899⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7420738134871 : Nat.Prime 7420738134871 :=
  prime_of_lucas 7420738134871 3 [(2, 1), (3, 2), (5, 1), (82452645943, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_82452645943⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_135826010503 : Nat.Prime 135826010503 :=
  prime_of_lucas 135826010503 5 [(2, 1), (3, 1), (7, 2), (13, 1), (727, 1), (48883, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_543304042013 : Nat.Prime 543304042013 :=
  prime_of_lucas 543304042013 2 [(2, 2), (135826010503, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_135826010503⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_304250263527281 : Nat.Prime 304250263527281 :=
  prime_of_lucas 304250263527281 6 [(2, 4), (5, 1), (7, 1), (543304042013, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_543304042013⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_13082761331670077 : Nat.Prime 13082761331670077 :=
  prime_of_lucas 13082761331670077 2 [(2, 2), (23, 2), (2297, 1), (34487, 1), (78049, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_28616051 : Nat.Prime 28616051 :=
  prime_of_lucas 28616051 2 [(2, 1), (5, 2), (572321, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_171696307 : Nat.Prime 171696307 :=
  prime_of_lucas 171696307 2 [(2, 1), (3, 1), (28616051, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_28616051⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1727218490417111 : Nat.Prime 1727218490417111 :=
  prime_of_lucas 1727218490417111 23 [(2, 1), (5, 1), (997, 1), (1009, 1), (171696307, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_171696307⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_614889782588491517 : Nat.Prime 614889782588491517 :=
  prime_of_lucas 614889782588491517 2 [(2, 2), (89, 1), (1727218490417111, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_1727218490417111⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6371318651 : Nat.Prime 6371318651 :=
  prime_of_lucas 6371318651 2 [(2, 1), (5, 2), (17, 1), (89, 1), (84221, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32589158477190044789 : Nat.Prime 32589158477190044789 :=
  prime_of_lucas 32589158477190044789 2 [(2, 2), (29, 1), (61, 1), (67, 1), (10789, 1), (6371318651, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_6371318651⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1265200439 : Nat.Prime 1265200439 :=
  prime_of_lucas 1265200439 29 [(2, 1), (43, 2), (342131, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16885865063 : Nat.Prime 16885865063 :=
  prime_of_lucas 16885865063 5 [(2, 1), (11, 1), (811, 1), (946411, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1922760350154212639131 : Nat.Prime 1922760350154212639131 :=
  prime_of_lucas 1922760350154212639131 2 [(2, 1), (3, 2), (5, 1), (1265200439, 1), (16885865063, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1265200439, prime_16885865063⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_33906754487 : Nat.Prime 33906754487 :=
  prime_of_lucas 33906754487 5 [(2, 1), (11, 1), (59, 1), (167, 1), (156421, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2644726849987 : Nat.Prime 2644726849987 :=
  prime_of_lucas 2644726849987 2 [(2, 1), (3, 1), (13, 1), (33906754487, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_33906754487⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_101504616502501061 : Nat.Prime 101504616502501061 :=
  prime_of_lucas 101504616502501061 2 [(2, 2), (5, 1), (19, 1), (101, 1), (2644726849987, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2644726849987⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_117288381359406970983379 : Nat.Prime 117288381359406970983379 :=
  prime_of_lucas 117288381359406970983379 2 [(2, 1), (3, 1), (192583, 1), (101504616502501061, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_101504616502501061⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15424873 : Nat.Prime 15424873 :=
  prime_of_lucas 15424873 10 [(2, 3), (3, 1), (683, 1), (941, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_339176441 : Nat.Prime 339176441 :=
  prime_of_lucas 339176441 3 [(2, 3), (5, 1), (47, 1), (180413, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1635036539 : Nat.Prime 1635036539 :=
  prime_of_lucas 1635036539 2 [(2, 1), (53, 1), (15424873, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_15424873⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7858321551080267055879179 : Nat.Prime 7858321551080267055879179 :=
  prime_of_lucas 7858321551080267055879179 2 [(2, 1), (11, 1), (644101, 1), (339176441, 1), (1635036539, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_339176441, prime_1635036539⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1160943613 : Nat.Prime 1160943613 :=
  prime_of_lucas 1160943613 2 [(2, 2), (3, 1), (3613, 1), (26777, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1483488961 : Nat.Prime 1483488961 :=
  prime_of_lucas 1483488961 7 [(2, 6), (3, 1), (5, 1), (23, 1), (67187, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_175051697399 : Nat.Prime 175051697399 :=
  prime_of_lucas 175051697399 13 [(2, 1), (59, 1), (1483488961, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_1483488961⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_350103394799 : Nat.Prime 350103394799 :=
  prime_of_lucas 350103394799 7 [(2, 1), (175051697399, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_175051697399⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_557940830126698960967415493 : Nat.Prime 557940830126698960967415493 :=
  prime_of_lucas 557940830126698960967415493 2 [(2, 2), (3, 2), (17, 1), (2243, 1), (1160943613, 1), (350103394799, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1160943613, prime_350103394799⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_368119597 : Nat.Prime 368119597 :=
  prime_of_lucas 368119597 2 [(2, 2), (3, 1), (13, 1), (109, 1), (21649, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_645245437 : Nat.Prime 645245437 :=
  prime_of_lucas 645245437 2 [(2, 2), (3, 1), (11, 1), (4888223, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_13457716227127 : Nat.Prime 13457716227127 :=
  prime_of_lucas 13457716227127 3 [(2, 1), (3, 3), (677, 1), (368119597, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_368119597⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40729680599249024150621323549 : Nat.Prime 40729680599249024150621323549 :=
  prime_of_lucas 40729680599249024150621323549 6 [(2, 2), (3, 1), (13, 1), (107, 1), (281, 1), (645245437, 1), (13457716227127, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_645245437, prime_13457716227127⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_69553163 : Nat.Prime 69553163 :=
  prime_of_lucas 69553163 2 [(2, 1), (7, 1), (71, 1), (167, 1), (419, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_139106327 : Nat.Prime 139106327 :=
  prime_of_lucas 139106327 5 [(2, 1), (69553163, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_69553163⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_834637963 : Nat.Prime 834637963 :=
  prime_of_lucas 834637963 2 [(2, 1), (3, 1), (139106327, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_139106327⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40616821831433 : Nat.Prime 40616821831433 :=
  prime_of_lucas 40616821831433 3 [(2, 3), (7, 1), (11, 1), (79, 1), (834637963, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_834637963⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_261397030391404055173 : Nat.Prime 261397030391404055173 :=
  prime_of_lucas 261397030391404055173 5 [(2, 2), (3, 2), (53, 1), (3373, 1), (40616821831433, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_40616821831433⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_26813706394505607565825704619 : Nat.Prime 26813706394505607565825704619 :=
  prime_of_lucas 26813706394505607565825704619 2 [(2, 1), (3, 1), (257, 1), (66523, 1), (261397030391404055173, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_261397030391404055173⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3217644767340672907899084554281 : Nat.Prime 3217644767340672907899084554281 :=
  prime_of_lucas 3217644767340672907899084554281 13 [(2, 3), (3, 1), (5, 1), (26813706394505607565825704619, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_26813706394505607565825704619⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_89823578197 : Nat.Prime 89823578197 :=
  prime_of_lucas 89823578197 2 [(2, 2), (3, 1), (11, 1), (661, 1), (1029473, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21448615567823 : Nat.Prime 21448615567823 :=
  prime_of_lucas 21448615567823 5 [(2, 1), (73, 1), (83, 1), (199, 1), (607, 1), (14653, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_59755842971954879 : Nat.Prime 59755842971954879 :=
  prime_of_lucas 59755842971954879 7 [(2, 1), (7, 1), (199, 1), (21448615567823, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_21448615567823⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_212372265922327639967 : Nat.Prime 212372265922327639967 :=
  prime_of_lucas 212372265922327639967 5 [(2, 1), (1777, 1), (59755842971954879, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_59755842971954879⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_267064515689275851355624017992987 : Nat.Prime 267064515689275851355624017992987 :=
  prime_of_lucas 267064515689275851355624017992987 2 [(2, 1), (7, 1), (89823578197, 1), (212372265922327639967, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_89823578197, prime_212372265922327639967⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_52408429 : Nat.Prime 52408429 :=
  prime_of_lucas 52408429 2 [(2, 2), (3, 1), (37, 1), (118037, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1623628723 : Nat.Prime 1623628723 :=
  prime_of_lucas 1623628723 2 [(2, 1), (3, 1), (4507, 1), (60041, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_64510503454231 : Nat.Prime 64510503454231 :=
  prime_of_lucas 64510503454231 7 [(2, 1), (3, 1), (5, 1), (23, 1), (185813, 1), (503159, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23768741896345550770650537601358411 : Nat.Prime 23768741896345550770650537601358411 :=
  prime_of_lucas 23768741896345550770650537601358411 2 [(2, 1), (5, 1), (433, 1), (52408429, 1), (1623628723, 1), (64510503454231, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_52408429, prime_1623628723, prime_64510503454231⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5310162397 : Nat.Prime 5310162397 :=
  prime_of_lucas 5310162397 5 [(2, 2), (3, 2), (7, 1), (11, 1), (41, 1), (46723, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_455856201132863 : Nat.Prime 455856201132863 :=
  prime_of_lucas 455856201132863 5 [(2, 1), (42923, 1), (5310162397, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_5310162397⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5731024160642353637 : Nat.Prime 5731024160642353637 :=
  prime_of_lucas 5731024160642353637 2 [(2, 2), (7, 1), (449, 1), (455856201132863, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_455856201132863⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2416635343963025112235613 : Nat.Prime 2416635343963025112235613 :=
  prime_of_lucas 2416635343963025112235613 2 [(2, 2), (271, 1), (389, 1), (5731024160642353637, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_5731024160642353637⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2305567963945518424753102147331756173 : Nat.Prime 2305567963945518424753102147331756173 :=
  prime_of_lucas 2305567963945518424753102147331756173 2 [(2, 2), (3, 2), (17, 1), (839, 1), (1858033, 1), (2416635343963025112235613, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2416635343963025112235613⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_29148487 : Nat.Prime 29148487 :=
  prime_of_lucas 29148487 5 [(2, 1), (3, 1), (4858081, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1569352383091963 : Nat.Prime 1569352383091963 :=
  prime_of_lucas 1569352383091963 2 [(2, 1), (3, 2), (7, 2), (61043, 1), (29148487, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_29148487⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_99682835956232008902942269 : Nat.Prime 99682835956232008902942269 :=
  prime_of_lucas 99682835956232008902942269 2 [(2, 2), (7, 2), (103, 1), (1747, 1), (1801, 1), (1569352383091963, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1569352383091963⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_232862364358497360900063316880507363303 : Nat.Prime 232862364358497360900063316880507363303 :=
  prime_of_lucas 232862364358497360900063316880507363303 5 [(2, 1), (29, 1), (30559, 1), (1317989, 1), (99682835956232008902942269, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_99682835956232008902942269⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14657431 : Nat.Prime 14657431 :=
  prime_of_lucas 14657431 3 [(2, 1), (3, 1), (5, 1), (311, 1), (1571, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_370274081 : Nat.Prime 370274081 :=
  prime_of_lucas 370274081 6 [(2, 5), (5, 1), (11, 1), (101, 1), (2083, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32433298565759529467 : Nat.Prime 32433298565759529467 :=
  prime_of_lucas 32433298565759529467 5 [(2, 1), (7, 1), (199, 1), (1987, 1), (15823, 1), (370274081, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_370274081⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3155631092239667886081817960727 : Nat.Prime 3155631092239667886081817960727 :=
  prime_of_lucas 3155631092239667886081817960727 5 [(2, 1), (3319, 1), (14657431, 1), (32433298565759529467, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_14657431, prime_32433298565759529467⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23984823528925228172706521638692258396433 : Nat.Prime 23984823528925228172706521638692258396433 :=
  prime_of_lucas 23984823528925228172706521638692258396433 5 [(2, 4), (3, 2), (37, 1), (1039, 1), (1373, 1), (3155631092239667886081817960727, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3155631092239667886081817960727⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_163960837 : Nat.Prime 163960837 :=
  prime_of_lucas 163960837 5 [(2, 2), (3, 1), (13, 1), (23, 1), (45697, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_501225523 : Nat.Prime 501225523 :=
  prime_of_lucas 501225523 2 [(2, 1), (3, 1), (7, 1), (23, 1), (518867, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2004902093 : Nat.Prime 2004902093 :=
  prime_of_lucas 2004902093 2 [(2, 2), (501225523, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_501225523⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_20069444389 : Nat.Prime 20069444389 :=
  prime_of_lucas 20069444389 2 [(2, 2), (3, 1), (7, 1), (139, 1), (1718863, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_382267147368358876866677063 : Nat.Prime 382267147368358876866677063 :=
  prime_of_lucas 382267147368358876866677063 5 [(2, 1), (97, 1), (281, 1), (2131, 1), (163960837, 1), (20069444389, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_163960837, prime_20069444389⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15238697562692258267413214439433 : Nat.Prime 15238697562692258267413214439433 :=
  prime_of_lucas 15238697562692258267413214439433 10 [(2, 3), (3, 1), (11, 1), (151, 1), (382267147368358876866677063, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_382267147368358876866677063⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2566376117594999414479597815340071648394597 : Nat.Prime 2566376117594999414479597815340071648394597 :=
  prime_of_lucas 2566376117594999414479597815340071648394597 5 [(2, 2), (3, 1), (7, 1), (2004902093, 1), (15238697562692258267413214439433, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2004902093, prime_15238697562692258267413214439433⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_33576929 : Nat.Prime 33576929 :=
  prime_of_lucas 33576929 15 [(2, 5), (7, 1), (11, 1), (13627, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_50094744649 : Nat.Prime 50094744649 :=
  prime_of_lucas 50094744649 7 [(2, 3), (3, 1), (13, 1), (23, 1), (307, 1), (22739, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_113225098050191 : Nat.Prime 113225098050191 :=
  prime_of_lucas 113225098050191 7 [(2, 1), (5, 1), (7, 1), (67, 1), (719, 1), (33576929, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_33576929⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_10416709020617573 : Nat.Prime 10416709020617573 :=
  prime_of_lucas 10416709020617573 2 [(2, 2), (23, 1), (113225098050191, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_113225098050191⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_711388911358374445901 : Nat.Prime 711388911358374445901 :=
  prime_of_lucas 711388911358374445901 3 [(2, 2), (5, 2), (11, 1), (191, 1), (257, 1), (263, 1), (50094744649, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_50094744649⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_279734996817854936178276161872067809674997453 : Nat.Prime 279734996817854936178276161872067809674997453 :=
  prime_of_lucas 279734996817854936178276161872067809674997453 2 [(2, 2), (3, 1), (37, 1), (85021, 1), (10416709020617573, 1), (711388911358374445901, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_10416709020617573, prime_711388911358374445901⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_10997489 : Nat.Prime 10997489 :=
  prime_of_lucas 10997489 3 [(2, 4), (687343, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_49139633 : Nat.Prime 49139633 :=
  prime_of_lucas 49139633 3 [(2, 4), (113, 1), (27179, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1218396583 : Nat.Prime 1218396583 :=
  prime_of_lucas 1218396583 3 [(2, 1), (3, 2), (13, 1), (5206823, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3893111107 : Nat.Prime 3893111107 :=
  prime_of_lucas 3893111107 3 [(2, 1), (3, 1), (59, 1), (10997489, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_10997489⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_37399471903 : Nat.Prime 37399471903 :=
  prime_of_lucas 37399471903 3 [(2, 1), (3, 3), (13, 1), (19, 1), (97, 1), (137, 1), (211, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_56707136483 : Nat.Prime 56707136483 :=
  prime_of_lucas 56707136483 2 [(2, 1), (577, 1), (49139633, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_49139633⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_31610054640417607788145206291543662493274687181 : Nat.Prime 31610054640417607788145206291543662493274687181 :=
  prime_of_lucas 31610054640417607788145206291543662493274687181 10 [(2, 2), (5, 1), (19, 1), (8269, 1), (1218396583, 1), (3893111107, 1), (37399471903, 1), (56707136483, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1218396583, prime_3893111107, prime_37399471903, prime_56707136483⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_305040313 : Nat.Prime 305040313 :=
  prime_of_lucas 305040313 5 [(2, 3), (3, 2), (131, 1), (32341, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1928464858787 : Nat.Prime 1928464858787 :=
  prime_of_lucas 1928464858787 2 [(2, 1), (29, 1), (109, 1), (305040313, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_305040313⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4551121665511 : Nat.Prime 4551121665511 :=
  prime_of_lucas 4551121665511 6 [(2, 1), (3, 1), (5, 1), (7, 2), (14479, 1), (213827, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8620318765627 : Nat.Prime 8620318765627 :=
  prime_of_lucas 8620318765627 2 [(2, 1), (3, 1), (1123, 1), (21323, 1), (59999, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4014476939333036189094441199026045136645885247893 : Nat.Prime 4014476939333036189094441199026045136645885247893 :=
  prime_of_lucas 4014476939333036189094441199026045136645885247893 2 [(2, 2), (3, 1), (4663, 1), (948263, 1), (1928464858787, 1), (4551121665511, 1), (8620318765627, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1928464858787, prime_4551121665511, prime_8620318765627⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16631179 : Nat.Prime 16631179 :=
  prime_of_lucas 16631179 2 [(2, 1), (3, 1), (2771863, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1061302159403 : Nat.Prime 1061302159403 :=
  prime_of_lucas 1061302159403 2 [(2, 1), (37, 1), (41, 1), (181, 1), (811, 1), (2383, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17455719592463 : Nat.Prime 17455719592463 :=
  prime_of_lucas 17455719592463 5 [(2, 1), (524789, 1), (16631179, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_16631179⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_44574690694927 : Nat.Prime 44574690694927 :=
  prime_of_lucas 44574690694927 5 [(2, 1), (3, 1), (7, 1), (1061302159403, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1061302159403⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6071322951849489220883 : Nat.Prime 6071322951849489220883 :=
  prime_of_lucas 6071322951849489220883 2 [(2, 1), (331, 1), (525397, 1), (17455719592463, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_17455719592463⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_174210674349474184392779661427 : Nat.Prime 174210674349474184392779661427 :=
  prime_of_lucas 174210674349474184392779661427 2 [(2, 1), (3, 1), (7, 1), (271, 1), (2521, 1), (6071322951849489220883, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_6071322951849489220883⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_131474119763156935192842949268102978225152741863253 : Nat.Prime 131474119763156935192842949268102978225152741863253 :=
  prime_of_lucas 131474119763156935192842949268102978225152741863253 5 [(2, 2), (3, 1), (7, 1), (201557, 1), (44574690694927, 1), (174210674349474184392779661427, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_44574690694927, prime_174210674349474184392779661427⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_525896479052627740771371797072411912900610967453013 : Nat.Prime 525896479052627740771371797072411912900610967453013 :=
  prime_of_lucas 525896479052627740771371797072411912900610967453013 2 [(2, 2), (131474119763156935192842949268102978225152741863253, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_131474119763156935192842949268102978225152741863253⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_10654799 : Nat.Prime 10654799 :=
  prime_of_lucas 10654799 7 [(2, 1), (7, 1), (11, 1), (43, 1), (1609, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1900470809 : Nat.Prime 1900470809 :=
  prime_of_lucas 1900470809 3 [(2, 3), (109, 1), (373, 1), (5843, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3187028321 : Nat.Prime 3187028321 :=
  prime_of_lucas 3187028321 15 [(2, 5), (5, 1), (7, 1), (2845561, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1178291901581 : Nat.Prime 1178291901581 :=
  prime_of_lucas 1178291901581 2 [(2, 2), (5, 1), (31, 1), (1900470809, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1900470809⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1204696705339 : Nat.Prime 1204696705339 :=
  prime_of_lucas 1204696705339 2 [(2, 1), (3, 3), (7, 1), (3187028321, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_3187028321⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2356583803163 : Nat.Prime 2356583803163 :=
  prime_of_lucas 2356583803163 2 [(2, 1), (1178291901581, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_1178291901581⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2416766740794710106159941153 : Nat.Prime 2416766740794710106159941153 :=
  prime_of_lucas 2416766740794710106159941153 3 [(2, 5), (3007853, 1), (10654799, 1), (2356583803163, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_10654799, prime_2356583803163⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23291767441666082171603904288009767326937 : Nat.Prime 23291767441666082171603904288009767326937 :=
  prime_of_lucas 23291767441666082171603904288009767326937 3 [(2, 3), (1204696705339, 1), (2416766740794710106159941153, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_1204696705339, prime_2416766740794710106159941153⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_72047817630210000485677936198920432067383702541010957 : Nat.Prime 72047817630210000485677936198920432067383702541010957 :=
  prime_of_lucas 72047817630210000485677936198920432067383702541010957 2 [(2, 2), (17, 2), (19, 1), (2671, 1), (52727, 1), (23291767441666082171603904288009767326937, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_23291767441666082171603904288009767326937⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16030717 : Nat.Prime 16030717 :=
  prime_of_lucas 16030717 2 [(2, 2), (3, 1), (13, 1), (102761, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_67579933 : Nat.Prime 67579933 :=
  prime_of_lucas 67579933 14 [(2, 2), (3, 1), (7, 1), (804523, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_96184303 : Nat.Prime 96184303 :=
  prime_of_lucas 96184303 6 [(2, 1), (3, 1), (16030717, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_16030717⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_675799331 : Nat.Prime 675799331 :=
  prime_of_lucas 675799331 2 [(2, 1), (5, 1), (67579933, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_67579933⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1154211637 : Nat.Prime 1154211637 :=
  prime_of_lucas 1154211637 6 [(2, 2), (3, 1), (96184303, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_96184303⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2019870364751 : Nat.Prime 2019870364751 :=
  prime_of_lucas 2019870364751 7 [(2, 1), (5, 3), (7, 1), (1154211637, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1154211637⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32003707274287421 : Nat.Prime 32003707274287421 :=
  prime_of_lucas 32003707274287421 2 [(2, 2), (5, 1), (7, 1), (338263, 1), (675799331, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_675799331⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2220546437755582554122932639 : Nat.Prime 2220546437755582554122932639 :=
  prime_of_lucas 2220546437755582554122932639 3 [(2, 1), (3, 2), (59, 1), (7901, 1), (8269, 1), (32003707274287421, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_32003707274287421⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_10014646650599190067509233131649940057366334653200433329 : Nat.Prime 10014646650599190067509233131649940057366334653200433329 :=
  prime_of_lucas 10014646650599190067509233131649940057366334653200433329 6 [(2, 4), (7, 1), (17, 1), (286541, 1), (4092593, 1), (2019870364751, 1), (2220546437755582554122932639, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2019870364751, prime_2220546437755582554122932639⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_53046491 : Nat.Prime 53046491 :=
  prime_of_lucas 53046491 2 [(2, 1), (5, 1), (7, 1), (757807, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_106092983 : Nat.Prime 106092983 :=
  prime_of_lucas 106092983 5 [(2, 1), (53046491, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_53046491⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_628030259 : Nat.Prime 628030259 :=
  prime_of_lucas 628030259 6 [(2, 1), (61, 1), (5147789, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6528104719 : Nat.Prime 6528104719 :=
  prime_of_lucas 6528104719 6 [(2, 1), (3, 1), (3907, 1), (278479, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_438365120783 : Nat.Prime 438365120783 :=
  prime_of_lucas 438365120783 5 [(2, 1), (349, 1), (628030259, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_628030259⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_11365742078963 : Nat.Prime 11365742078963 :=
  prime_of_lucas 11365742078963 2 [(2, 1), (53, 1), (509, 1), (7039, 1), (29927, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_184941860807139871 : Nat.Prime 184941860807139871 :=
  prime_of_lucas 184941860807139871 6 [(2, 1), (3, 1), (5, 1), (7, 3), (41, 1), (438365120783, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_438365120783⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_58064840109657003865303466169407 : Nat.Prime 58064840109657003865303466169407 :=
  prime_of_lucas 58064840109657003865303466169407 5 [(2, 1), (139, 1), (173, 1), (6528104719, 1), (184941860807139871, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_6528104719, prime_184941860807139871⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7919399958511046208058655332837990249546619293 : Nat.Prime 7919399958511046208058655332837990249546619293 :=
  prime_of_lucas 7919399958511046208058655332837990249546619293 2 [(2, 2), (3, 1), (11365742078963, 1), (58064840109657003865303466169407, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_11365742078963, prime_58064840109657003865303466169407⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1680385530337026261327562766459280482598630476719442039 : Nat.Prime 1680385530337026261327562766459280482598630476719442039 :=
  prime_of_lucas 1680385530337026261327562766459280482598630476719442039 7 [(2, 1), (106092983, 1), (7919399958511046208058655332837990249546619293, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_106092983, prime_7919399958511046208058655332837990249546619293⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1492182350939279320058875736615841068547583863326864530633 : Nat.Prime 1492182350939279320058875736615841068547583863326864530633 :=
  prime_of_lucas 1492182350939279320058875736615841068547583863326864530633 5 [(2, 3), (3, 1), (37, 1), (1680385530337026261327562766459280482598630476719442039, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1680385530337026261327562766459280482598630476719442039⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_29654671 : Nat.Prime 29654671 :=
  prime_of_lucas 29654671 3 [(2, 1), (3, 1), (5, 1), (988489, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_29878483 : Nat.Prime 29878483 :=
  prime_of_lucas 29878483 2 [(2, 1), (3, 1), (31, 1), (160637, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_501075101 : Nat.Prime 501075101 :=
  prime_of_lucas 501075101 2 [(2, 2), (5, 2), (5010751, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1002150203 : Nat.Prime 1002150203 :=
  prime_of_lucas 1002150203 2 [(2, 1), (501075101, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_501075101⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3321323153 : Nat.Prime 3321323153 :=
  prime_of_lucas 3321323153 3 [(2, 4), (7, 1), (29654671, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_29654671⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_57522776267469269 : Nat.Prime 57522776267469269 :=
  prime_of_lucas 57522776267469269 2 [(2, 2), (7, 1), (2049977, 1), (1002150203, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1002150203⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_44932887268283613889 : Nat.Prime 44932887268283613889 :=
  prime_of_lucas 44932887268283613889 7 [(2, 6), (3, 3), (7829057, 1), (3321323153, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_3321323153⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_87819171387271445732583829 : Nat.Prime 87819171387271445732583829 :=
  prime_of_lucas 87819171387271445732583829 2 [(2, 2), (3, 1), (271, 1), (601, 1), (44932887268283613889, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_44932887268283613889⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4131908259685003217918851644509365928227 : Nat.Prime 4131908259685003217918851644509365928227 :=
  prime_of_lucas 4131908259685003217918851644509365928227 2 [(2, 1), (3, 1), (23, 1), (11411, 1), (29878483, 1), (87819171387271445732583829, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_29878483, prime_87819171387271445732583829⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_24791449558110019307513109867056195569363 : Nat.Prime 24791449558110019307513109867056195569363 :=
  prime_of_lucas 24791449558110019307513109867056195569363 2 [(2, 1), (3, 1), (4131908259685003217918851644509365928227, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_4131908259685003217918851644509365928227⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_225319534991831177328890236228992001350685163362356544092227 : Nat.Prime 225319534991831177328890236228992001350685163362356544092227 :=
  prime_of_lucas 225319534991831177328890236228992001350685163362356544092227 2 [(2, 1), (79, 1), (57522776267469269, 1), (24791449558110019307513109867056195569363, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_57522776267469269, prime_24791449558110019307513109867056195569363⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17922623 : Nat.Prime 17922623 :=
  prime_of_lucas 17922623 5 [(2, 1), (8961311, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19308977 : Nat.Prime 19308977 :=
  prime_of_lucas 19308977 3 [(2, 4), (439, 1), (2749, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_213117859 : Nat.Prime 213117859 :=
  prime_of_lucas 213117859 3 [(2, 1), (3, 3), (139, 1), (28393, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_82400675353 : Nat.Prime 82400675353 :=
  prime_of_lucas 82400675353 5 [(2, 3), (3, 1), (8999, 1), (381527, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_28310204190137 : Nat.Prime 28310204190137 :=
  prime_of_lucas 28310204190137 5 [(2, 3), (11, 1), (16661, 1), (19308977, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_19308977⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6454726555351237 : Nat.Prime 6454726555351237 :=
  prime_of_lucas 6454726555351237 2 [(2, 2), (3, 1), (19, 1), (28310204190137, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_28310204190137⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_10003275339293693665476313 : Nat.Prime 10003275339293693665476313 :=
  prime_of_lucas 10003275339293693665476313 7 [(2, 3), (3, 1), (11, 2), (101, 1), (8929, 1), (17922623, 1), (213117859, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_17922623, prime_213117859⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_35375166993717494840635767087951744212057570647889977422430309 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430309 :=
  prime_of_lucas 35375166993717494840635767087951744212057570647889977422430309 2 [(2, 2), (3, 1), (73, 1), (7590031, 1), (82400675353, 1), (6454726555351237, 1), (10003275339293693665476313, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_82400675353, prime_6454726555351237, prime_10003275339293693665476313⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_132534341 : Nat.Prime 132534341 :=
  prime_of_lucas 132534341 2 [(2, 2), (5, 1), (1451, 1), (4567, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_616953397 : Nat.Prime 616953397 :=
  prime_of_lucas 616953397 2 [(2, 2), (3, 1), (47, 1), (1093889, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_335231477983 : Nat.Prime 335231477983 :=
  prime_of_lucas 335231477983 3 [(2, 1), (3, 4), (42433, 1), (48767, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3352314779831 : Nat.Prime 3352314779831 :=
  prime_of_lucas 3352314779831 23 [(2, 1), (5, 1), (335231477983, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_335231477983⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1047934829821909 : Nat.Prime 1047934829821909 :=
  prime_of_lucas 1047934829821909 2 [(2, 2), (3, 1), (7, 1), (73, 1), (277, 1), (616953397, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_616953397⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_392490428889702263 : Nat.Prime 392490428889702263 :=
  prime_of_lucas 392490428889702263 5 [(2, 1), (7, 1), (151, 1), (1400863, 1), (132534341, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_132534341⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21338841139789554694331401 : Nat.Prime 21338841139789554694331401 :=
  prime_of_lucas 21338841139789554694331401 7 [(2, 3), (3, 1), (5, 2), (31, 1), (37, 1), (79, 1), (392490428889702263, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_392490428889702263⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1696302711510442587417860514291869952380981171069 : Nat.Prime 1696302711510442587417860514291869952380981171069 :=
  prime_of_lucas 1696302711510442587417860514291869952380981171069 2 [(2, 2), (11, 1), (1724033, 1), (1047934829821909, 1), (21338841139789554694331401, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1047934829821909, prime_21338841139789554694331401⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5766152219975951659023630035336134306565384015606066319856069747 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069747 :=
  prime_of_lucas 5766152219975951659023630035336134306565384015606066319856069747 2 [(2, 1), (3, 1), (13, 2), (3352314779831, 1), (1696302711510442587417860514291869952380981171069, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_3352314779831, prime_1696302711510442587417860514291869952380981171069⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2206044557 : Nat.Prime 2206044557 :=
  prime_of_lucas 2206044557 2 [(2, 2), (2953, 1), (186763, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8995425071 : Nat.Prime 8995425071 :=
  prime_of_lucas 8995425071 29 [(2, 1), (5, 1), (14369, 1), (62603, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2770590921869 : Nat.Prime 2770590921869 :=
  prime_of_lucas 2770590921869 10 [(2, 2), (7, 1), (11, 1), (8995425071, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_8995425071⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2289516596559354317 : Nat.Prime 2289516596559354317 :=
  prime_of_lucas 2289516596559354317 3 [(2, 2), (7, 1), (11, 1), (2683, 1), (2770590921869, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2770590921869⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5751253478872218857 : Nat.Prime 5751253478872218857 :=
  prime_of_lucas 5751253478872218857 3 [(2, 3), (7, 1), (11, 1), (31, 1), (136523, 1), (2206044557, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2206044557⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_659136689366317157644685058226409017151036065990991 : Nat.Prime 659136689366317157644685058226409017151036065990991 :=
  prime_of_lucas 659136689366317157644685058226409017151036065990991 13 [(2, 1), (5, 1), (53, 1), (239, 1), (3079, 1), (128347, 1), (2289516596559354317, 1), (5751253478872218857, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2289516596559354317, prime_5751253478872218857⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_962947420735983927056946215901134429196419130606213075415963491731 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491731 :=
  prime_of_lucas 962947420735983927056946215901134429196419130606213075415963491731 2 [(2, 1), (5, 1), (23, 1), (439, 1), (110609, 1), (130811, 1), (659136689366317157644685058226409017151036065990991, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_659136689366317157644685058226409017151036065990991⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15494027 : Nat.Prime 15494027 :=
  prime_of_lucas 15494027 2 [(2, 1), (7747013, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19009673 : Nat.Prime 19009673 :=
  prime_of_lucas 19009673 5 [(2, 3), (11, 1), (17, 1), (97, 1), (131, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9612634319 : Nat.Prime 9612634319 :=
  prime_of_lucas 9612634319 7 [(2, 1), (7, 1), (19, 1), (31, 1), (67, 1), (127, 1), (137, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_76901074553 : Nat.Prime 76901074553 :=
  prime_of_lucas 76901074553 3 [(2, 3), (9612634319, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_9612634319⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_203755023803 : Nat.Prime 203755023803 :=
  prime_of_lucas 203755023803 2 [(2, 1), (11, 1), (19373, 1), (478067, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4075100476061 : Nat.Prime 4075100476061 :=
  prime_of_lucas 4075100476061 2 [(2, 2), (5, 1), (203755023803, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_203755023803⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9914609011189 : Nat.Prime 9914609011189 :=
  prime_of_lucas 9914609011189 6 [(2, 2), (3, 1), (7, 2), (887, 1), (19009673, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_19009673⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4462525502145346918453138055198947 : Nat.Prime 4462525502145346918453138055198947 :=
  prime_of_lucas 4462525502145346918453138055198947 2 [(2, 1), (3, 1), (11, 1), (1673489, 1), (4075100476061, 1), (9914609011189, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_4075100476061, prime_9914609011189⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_175571639717518273447429174366901260736609305497121664763431 : Nat.Prime 175571639717518273447429174366901260736609305497121664763431 :=
  prime_of_lucas 175571639717518273447429174366901260736609305497121664763431 11 [(2, 1), (5, 1), (3301999, 1), (15494027, 1), (76901074553, 1), (4462525502145346918453138055198947, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_15494027, prime_76901074553, prime_4462525502145346918453138055198947⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_166589903787325219380851695350896256250980509594874862046961683989901 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683989901 :=
  prime_of_lucas 166589903787325219380851695350896256250980509594874862046961683989901 10 [(2, 2), (5, 2), (19, 1), (499391, 1), (175571639717518273447429174366901260736609305497121664763431, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_175571639717518273447429174366901260736609305497121664763431⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_652900217 : Nat.Prime 652900217 :=
  prime_of_lucas 652900217 3 [(2, 3), (53, 1), (1539859, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1495919629 : Nat.Prime 1495919629 :=
  prime_of_lucas 1495919629 10 [(2, 2), (3, 2), (7, 2), (19, 1), (44633, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32910231839 : Nat.Prime 32910231839 :=
  prime_of_lucas 32910231839 7 [(2, 1), (11, 1), (1495919629, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_1495919629⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_269813103736185341 : Nat.Prime 269813103736185341 :=
  prime_of_lucas 269813103736185341 2 [(2, 2), (5, 1), (17, 1), (3089, 1), (304127, 1), (844717, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1557485598025404893321624431995317909 : Nat.Prime 1557485598025404893321624431995317909 :=
  prime_of_lucas 1557485598025404893321624431995317909 2 [(2, 2), (3083, 1), (3767, 1), (40111, 1), (3097907, 1), (269813103736185341, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_269813103736185341⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5628752951263813284464350697231078923127 : Nat.Prime 5628752951263813284464350697231078923127 :=
  prime_of_lucas 5628752951263813284464350697231078923127 5 [(2, 1), (13, 1), (139, 1), (1557485598025404893321624431995317909, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1557485598025404893321624431995317909⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_33772517707582879706786104183386473538763 : Nat.Prime 33772517707582879706786104183386473538763 :=
  prime_of_lucas 33772517707582879706786104183386473538763 2 [(2, 1), (3, 1), (5628752951263813284464350697231078923127, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_5628752951263813284464350697231078923127⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7256733811141321211407806911506570509524118949907610760090691 : Nat.Prime 7256733811141321211407806911506570509524118949907610760090691 :=
  prime_of_lucas 7256733811141321211407806911506570509524118949907610760090691 2 [(2, 1), (5, 1), (652900217, 1), (32910231839, 1), (33772517707582879706786104183386473538763, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_652900217, prime_32910231839, prime_33772517707582879706786104183386473538763⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_29819592777931214269172453467810429868925511217482600306406141434158421 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158421 :=
  prime_of_lucas 29819592777931214269172453467810429868925511217482600306406141434158421 6 [(2, 2), (3, 2), (5, 1), (11, 1), (433, 1), (4793, 1), (7256733811141321211407806911506570509524118949907610760090691, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_7256733811141321211407806911506570509524118949907610760090691⟩)
    (by decide +kernel) (by decide +kernel)

/-- The first 41 primes `p₀, …, p_40`. -/
def firstPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

/-- `primorials.getD n 0 = p₀ ⋯ pₙ` for `n ≤ 40`. -/
def primorials : List ℕ := [2, 6, 30, 210, 2310, 30030, 510510, 9699690, 223092870, 6469693230, 200560490130, 7420738134810, 304250263527210, 13082761331670030, 614889782588491410, 32589158477190044730, 1922760350154212639070, 117288381359406970983270, 7858321551080267055879090, 557940830126698960967415390, 40729680599249024150621323470, 3217644767340672907899084554130, 267064515689275851355624017992790, 23768741896345550770650537601358310, 2305567963945518424753102147331756070, 232862364358497360900063316880507363070, 23984823528925228172706521638692258396210, 2566376117594999414479597815340071648394470, 279734996817854936178276161872067809674997230, 31610054640417607788145206291543662493274686990, 4014476939333036189094441199026045136645885247730, 525896479052627740771371797072411912900610967452630, 72047817630210000485677936198920432067383702541010310, 10014646650599190067509233131649940057366334653200433090, 1492182350939279320058875736615841068547583863326864530410, 225319534991831177328890236228992001350685163362356544091910, 35375166993717494840635767087951744212057570647889977422429870, 5766152219975951659023630035336134306565384015606066319856068810, 962947420735983927056946215901134429196419130606213075415963491270, 166589903787325219380851695350896256250980509594874862046961683989710, 29819592777931214269172453467810429868925511217482600306406141434158090]

/-- The witnesses `p` for `n = 1, …, 40` (index `n - 1`). -/
def witnesses : List ℕ := [5, 7, 13, 23, 17, 19, 23, 37, 61, 67, 61, 71, 47, 107, 59, 61, 109, 89, 103, 79, 151, 197, 101, 103, 233, 223, 127, 223, 191, 163, 383, 647, 239, 223, 317, 439, 937, 461, 191, 331]

theorem nth_prime_of_count {v i : ℕ} (hv : v.Prime) (hc : Nat.count Nat.Prime v = i) :
    nth Nat.Prime i = v := hc ▸ Nat.nth_count hv

theorem nth_prime_eq (i : ℕ) (hi : i ≤ 40) : nth Nat.Prime i = firstPrimes.getD i 0 := by
  interval_cases i
  · exact nth_prime_of_count (v := 2) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 3) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 5) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 7) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 11) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 13) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 17) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 19) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 23) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 29) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 31) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 37) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 41) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 43) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 47) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 53) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 59) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 61) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 67) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 71) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 73) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 79) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 83) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 89) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 97) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 101) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 103) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 107) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 109) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 113) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 127) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 131) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 137) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 139) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 149) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 151) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 157) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 163) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 167) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 173) (by norm_num) (by decide +kernel)
  · exact nth_prime_of_count (v := 179) (by norm_num) (by decide +kernel)

theorem primorials_eq : ∀ n ≤ 40, ∏ i ∈ range (n + 1), firstPrimes.getD i 0 = primorials.getD n 0 := by
  decide +kernel

theorem prod_nth_prime_eq (n : ℕ) (hn : n ≤ 40) :
    ∏ i ∈ range (n + 1), nth Nat.Prime i = primorials.getD n 0 := by
  rw [← primorials_eq n hn]
  exact prod_congr rfl fun i hi => nth_prime_eq i (by simp at hi; omega)

theorem witnesses_ok : ∀ n, 1 ≤ n → n ≤ 40 →
    (witnesses.getD (n - 1) 0).Prime ∧ (primorials.getD n 0 + witnesses.getD (n - 1) 0).Prime ∧
      firstPrimes.getD n 0 < witnesses.getD (n - 1) 0 ∧ witnesses.getD (n - 1) 0 < primorials.getD n 0 := by
  intro n h1 hN
  interval_cases n
  · exact ⟨(by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 37), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 223), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 2333), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 30047), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 510529), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 9699713), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 37), (prime_223092907 : Nat.Prime 223092907), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 61), (prime_6469693291 : Nat.Prime 6469693291), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 67), (prime_200560490197 : Nat.Prime 200560490197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 61), (prime_7420738134871 : Nat.Prime 7420738134871), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), (prime_304250263527281 : Nat.Prime 304250263527281), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 47), (prime_13082761331670077 : Nat.Prime 13082761331670077), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), (prime_614889782588491517 : Nat.Prime 614889782588491517), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 59), (prime_32589158477190044789 : Nat.Prime 32589158477190044789), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 61), (prime_1922760350154212639131 : Nat.Prime 1922760350154212639131), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 109), (prime_117288381359406970983379 : Nat.Prime 117288381359406970983379), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), (prime_7858321551080267055879179 : Nat.Prime 7858321551080267055879179), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 103), (prime_557940830126698960967415493 : Nat.Prime 557940830126698960967415493), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 79), (prime_40729680599249024150621323549 : Nat.Prime 40729680599249024150621323549), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 151), (prime_3217644767340672907899084554281 : Nat.Prime 3217644767340672907899084554281), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), (prime_267064515689275851355624017992987 : Nat.Prime 267064515689275851355624017992987), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 101), (prime_23768741896345550770650537601358411 : Nat.Prime 23768741896345550770650537601358411), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 103), (prime_2305567963945518424753102147331756173 : Nat.Prime 2305567963945518424753102147331756173), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 233), (prime_232862364358497360900063316880507363303 : Nat.Prime 232862364358497360900063316880507363303), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 223), (prime_23984823528925228172706521638692258396433 : Nat.Prime 23984823528925228172706521638692258396433), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 127), (prime_2566376117594999414479597815340071648394597 : Nat.Prime 2566376117594999414479597815340071648394597), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 223), (prime_279734996817854936178276161872067809674997453 : Nat.Prime 279734996817854936178276161872067809674997453), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 191), (prime_31610054640417607788145206291543662493274687181 : Nat.Prime 31610054640417607788145206291543662493274687181), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 163), (prime_4014476939333036189094441199026045136645885247893 : Nat.Prime 4014476939333036189094441199026045136645885247893), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 383), (prime_525896479052627740771371797072411912900610967453013 : Nat.Prime 525896479052627740771371797072411912900610967453013), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 647), (prime_72047817630210000485677936198920432067383702541010957 : Nat.Prime 72047817630210000485677936198920432067383702541010957), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 239), (prime_10014646650599190067509233131649940057366334653200433329 : Nat.Prime 10014646650599190067509233131649940057366334653200433329), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 223), (prime_1492182350939279320058875736615841068547583863326864530633 : Nat.Prime 1492182350939279320058875736615841068547583863326864530633), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 317), (prime_225319534991831177328890236228992001350685163362356544092227 : Nat.Prime 225319534991831177328890236228992001350685163362356544092227), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 439), (prime_35375166993717494840635767087951744212057570647889977422430309 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430309), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 937), (prime_5766152219975951659023630035336134306565384015606066319856069747 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069747), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 461), (prime_962947420735983927056946215901134429196419130606213075415963491731 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491731), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 191), (prime_166589903787325219380851695350896256250980509594874862046961683989901 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683989901), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 331), (prime_29819592777931214269172453467810429868925511217482600306406141434158421 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158421), by decide, by decide⟩

/-- **Erdős Problem 779 for `1 ≤ n ≤ 40`**: the Formal Conjectures statement `erdos_779` with the
extra hypothesis `n ≤ 40`. -/
theorem erdos_779_le_40 (n : ℕ) (hn : n ≥ 1) (hN : n ≤ 40) :
    let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
    ∃ p, p.Prime ∧ (P + p).Prime ∧ nth Nat.Prime n < p ∧ p < P := by
  intro P
  have hP : P = primorials.getD n 0 := prod_nth_prime_eq n hN
  obtain ⟨h1, h2, h3, h4⟩ := witnesses_ok n hn hN
  refine ⟨_, h1, ?_, ?_, ?_⟩
  · rw [hP]; exact h2
  · rw [nth_prime_eq n (by omega)]; exact h3
  · rw [hP]; exact h4

end ErdosSwarm.Erdos779Small
