import FormalConjectures.ErdosProblems.«141»
import ErdosSwarm.PrimeCert
import ErdosSwarm.Erdos141Gaps

/-!
# Seven consecutive primes in arithmetic progression

The seven primes `8712504158095956944588460579895099454926532901296829581641081 + 210 * j` for `j < 7` give the length-seven case of Erdős
Problem 141. They were found by a covering construction: `P ≡ p₀ (mod 210 · ∏_{11 ≤ q ≤ 131} q)` makes
most of the 6 · 209 numbers between consecutive terms divisible by a prime `q ≤ 131`. Each term is
certified prime by a Pratt certificate (`ErdosSwarm.PrimeCert.prime_of_lucas`). Each number in a gap is
certified composite by a witness checked with `decide +kernel`: a proper divisor, or `0`, meaning
that `2 ^ (n - 1) % n ≠ 1` (a failed Fermat test). The shared lemma
`ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps` then shows that the terms are consecutive primes.
-/

namespace ErdosSwarm.Erdos141Seven

open Erdos141 ErdosSwarm.PrimeCert

/-- A compositeness witness for `n`: `w = 0` means `n ≥ 3` fails the base-2 Fermat test,
otherwise `w` is a proper divisor of `n`. -/
def compWit (n w : ℕ) : Bool :=
  if w = 0 then 3 ≤ n && powModAux n 1024 2 (n - 1) != 1
  else 1 < w && w < n && n % w == 0

theorem not_prime_of_compWit {n w : ℕ} (h : compWit n w = true) : ¬ n.Prime := by
  intro hp
  unfold compWit at h
  split_ifs at h with hw
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    apply h.2
    rw [powModAux_eq]
    have hcop : Nat.Coprime 2 n := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h1 := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h1
    exact (show 2 ^ (n - 1) % n = 1 % n from h1).trans (Nat.one_mod_eq_one.mpr (by omega))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2) h.1.1 h.1.2 hp

/-- `gapOK n ws` checks that `ws[k]` is a compositeness witness for `n + k`. -/
def gapOK : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: ws => compWit n w && gapOK (n + 1) ws

theorem gapOK_sound : ∀ (n : ℕ) (ws : List ℕ), gapOK n ws = true →
    ∀ k < ws.length, ¬ (n + k).Prime
  | _, [], _, k, hk => absurd hk (by simp)
  | n, w :: ws, h, k, hk => by
    simp only [gapOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using not_prime_of_compWit h.1
    | succ k =>
      have := gapOK_sound (n + 1) ws h.2 k (by simpa using hk)
      rwa [show n + 1 + k = n + (k + 1) by omega] at this

private theorem prime_266356099 : Nat.Prime 266356099 :=
  prime_of_lucas 266356099 7 [(2, 1), (3, 2), (19, 1), (778819, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9056107367 : Nat.Prime 9056107367 :=
  prime_of_lucas 9056107367 5 [(2, 1), (17, 1), (266356099, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_266356099⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_43984789 : Nat.Prime 43984789 :=
  prime_of_lucas 43984789 2 [(2, 2), (3, 1), (3665399, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1022558717 : Nat.Prime 1022558717 :=
  prime_of_lucas 1022558717 2 [(2, 2), (5953, 1), (42943, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23184827 : Nat.Prime 23184827 :=
  prime_of_lucas 23184827 2 [(2, 1), (7, 1), (19, 1), (43, 1), (2027, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9042082531 : Nat.Prime 9042082531 :=
  prime_of_lucas 9042082531 3 [(2, 1), (3, 1), (5, 1), (13, 1), (23184827, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_23184827⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12222541401658359578883186968563 : Nat.Prime 12222541401658359578883186968563 :=
  prime_of_lucas 12222541401658359578883186968563 2 [(2, 1), (3, 1), (5009, 1), (43984789, 1), (1022558717, 1), (9042082531, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_43984789, prime_1022558717, prime_9042082531⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1188081686731934128292598857576633232237774370067 : Nat.Prime 1188081686731934128292598857576633232237774370067 :=
  prime_of_lucas 1188081686731934128292598857576633232237774370067 2 [(2, 1), (5366773, 1), (9056107367, 1), (12222541401658359578883186968563, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_9056107367, prime_12222541401658359578883186968563⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581641081 : Nat.Prime 8712504158095956944588460579895099454926532901296829581641081 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581641081 31 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (317, 1), (577, 1), (4339, 1), (1188081686731934128292598857576633232237774370067, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1188081686731934128292598857576633232237774370067⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_666792667 : Nat.Prime 666792667 :=
  prime_of_lucas 666792667 5 [(2, 1), (3, 2), (17, 1), (47, 1), (71, 1), (653, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2667170669 : Nat.Prime 2667170669 :=
  prime_of_lucas 2667170669 2 [(2, 2), (666792667, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_666792667⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_22127013651811 : Nat.Prime 22127013651811 :=
  prime_of_lucas 22127013651811 3 [(2, 1), (3, 1), (5, 1), (142327, 1), (5182201, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4007494830848339 : Nat.Prime 4007494830848339 :=
  prime_of_lucas 4007494830848339 2 [(2, 1), (71, 1), (397, 1), (180491, 1), (393857, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_173220175653815537905189799579293417563915407 : Nat.Prime 173220175653815537905189799579293417563915407 :=
  prime_of_lucas 173220175653815537905189799579293417563915407 5 [(2, 1), (31, 1), (11813, 1), (2667170669, 1), (22127013651811, 1), (4007494830848339, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2667170669, prime_22127013651811, prime_4007494830848339⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581641291 : Nat.Prime 8712504158095956944588460579895099454926532901296829581641291 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581641291 7 [(2, 1), (3, 3), (5, 1), (7, 1), (4957, 1), (30197, 1), (177787, 1), (173220175653815537905189799579293417563915407, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_173220175653815537905189799579293417563915407⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_357169642789 : Nat.Prime 357169642789 :=
  prime_of_lucas 357169642789 10 [(2, 2), (3, 1), (7, 1), (19, 1), (509, 1), (439667, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40777057 : Nat.Prime 40777057 :=
  prime_of_lucas 40777057 7 [(2, 5), (3, 2), (141587, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1755407449087301 : Nat.Prime 1755407449087301 :=
  prime_of_lucas 1755407449087301 2 [(2, 2), (5, 2), (547, 1), (787, 1), (40777057, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_40777057⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_113124522707329722152257 : Nat.Prime 113124522707329722152257 :=
  prime_of_lucas 113124522707329722152257 5 [(2, 6), (3, 2), (7, 1), (11, 1), (1453, 1), (1755407449087301, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1755407449087301⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_80966806868307767577517180952829991783298219 : Nat.Prime 80966806868307767577517180952829991783298219 :=
  prime_of_lucas 80966806868307767577517180952829991783298219 2 [(2, 1), (31, 1), (37, 1), (873539, 1), (357169642789, 1), (113124522707329722152257, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_357169642789, prime_113124522707329722152257⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581641501 : Nat.Prime 8712504158095956944588460579895099454926532901296829581641501 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581641501 14 [(2, 2), (3, 1), (5, 3), (7, 2), (17, 1), (37691, 1), (2284873, 1), (80966806868307767577517180952829991783298219, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_80966806868307767577517180952829991783298219⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2587797673 : Nat.Prime 2587797673 :=
  prime_of_lucas 2587797673 5 [(2, 3), (3, 1), (743, 1), (145121, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_988538711087 : Nat.Prime 988538711087 :=
  prime_of_lucas 988538711087 5 [(2, 1), (191, 1), (2587797673, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_2587797673⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_409189782835086259 : Nat.Prime 409189782835086259 :=
  prime_of_lucas 409189782835086259 2 [(2, 1), (3, 1), (19, 1), (3631, 1), (988538711087, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_988538711087⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_277203601 : Nat.Prime 277203601 :=
  prime_of_lucas 277203601 35 [(2, 4), (3, 3), (5, 2), (25667, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_207348293549 : Nat.Prime 207348293549 :=
  prime_of_lucas 207348293549 2 [(2, 2), (11, 1), (17, 1), (277203601, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_277203601⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_55708453 : Nat.Prime 55708453 :=
  prime_of_lucas 55708453 6 [(2, 2), (3, 3), (379, 1), (1361, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_58803057564151 : Nat.Prime 58803057564151 :=
  prime_of_lucas 58803057564151 6 [(2, 1), (3, 1), (5, 2), (31, 1), (227, 1), (55708453, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_55708453⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2821656249575496497257 : Nat.Prime 2821656249575496497257 :=
  prime_of_lucas 2821656249575496497257 5 [(2, 3), (3, 1), (37, 1), (54037, 1), (58803057564151, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_58803057564151⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_46805248666508036348053256743607441 : Nat.Prime 46805248666508036348053256743607441 :=
  prime_of_lucas 46805248666508036348053256743607441 6 [(2, 4), (5, 1), (207348293549, 1), (2821656249575496497257, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_207348293549, prime_2821656249575496497257⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581641711 : Nat.Prime 8712504158095956944588460579895099454926532901296829581641711 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581641711 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (281, 1), (593, 1), (409189782835086259, 1), (46805248666508036348053256743607441, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_409189782835086259, prime_46805248666508036348053256743607441⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16368467441 : Nat.Prime 16368467441 :=
  prime_of_lucas 16368467441 3 [(2, 4), (5, 1), (13, 1), (337, 1), (46703, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_51162435286753232389 : Nat.Prime 51162435286753232389 :=
  prime_of_lucas 51162435286753232389 6 [(2, 2), (3, 1), (19, 1), (23, 1), (596047, 1), (16368467441, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_16368467441⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17933117 : Nat.Prime 17933117 :=
  prime_of_lucas 17933117 2 [(2, 2), (109, 1), (41131, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_45270839 : Nat.Prime 45270839 :=
  prime_of_lucas 45270839 11 [(2, 1), (353, 1), (64123, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_95337091 : Nat.Prime 95337091 :=
  prime_of_lucas 95337091 2 [(2, 1), (3, 2), (5, 1), (31, 1), (34171, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4957528733 : Nat.Prime 4957528733 :=
  prime_of_lucas 4957528733 2 [(2, 2), (13, 1), (95337091, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_95337091⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_935406351457373 : Nat.Prime 935406351457373 :=
  prime_of_lucas 935406351457373 2 [(2, 2), (43, 1), (1097, 1), (4957528733, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_4957528733⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9902668275975443791899625877458961 : Nat.Prime 9902668275975443791899625877458961 :=
  prime_of_lucas 9902668275975443791899625877458961 3 [(2, 4), (5, 1), (163, 1), (17933117, 1), (45270839, 1), (935406351457373, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_17933117, prime_45270839, prime_935406351457373⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581641921 : Nat.Prime 8712504158095956944588460579895099454926532901296829581641921 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581641921 19 [(2, 6), (3, 2), (5, 1), (7, 1), (853, 1), (51162435286753232389, 1), (9902668275975443791899625877458961, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_51162435286753232389, prime_9902668275975443791899625877458961⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_80004593 : Nat.Prime 80004593 :=
  prime_of_lucas 80004593 3 [(2, 4), (19, 1), (89, 1), (2957, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1478644887827 : Nat.Prime 1478644887827 :=
  prime_of_lucas 1478644887827 2 [(2, 1), (9241, 1), (80004593, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_80004593⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_45892081 : Nat.Prime 45892081 :=
  prime_of_lucas 45892081 17 [(2, 4), (3, 2), (5, 1), (13, 1), (4903, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1271630467442267869051 : Nat.Prime 1271630467442267869051 :=
  prime_of_lucas 1271630467442267869051 2 [(2, 1), (3, 3), (5, 2), (19, 1), (37, 1), (223, 1), (130927, 1), (45892081, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_45892081⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_139032463 : Nat.Prime 139032463 :=
  prime_of_lucas 139032463 3 [(2, 1), (3, 1), (19, 1), (53, 1), (23011, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_552793072889 : Nat.Prime 552793072889 :=
  prime_of_lucas 552793072889 3 [(2, 3), (7, 1), (71, 1), (139032463, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_139032463⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4889152223644341806753 : Nat.Prime 4889152223644341806753 :=
  prime_of_lucas 4889152223644341806753 3 [(2, 5), (31, 1), (37, 1), (240967, 1), (552793072889, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_552793072889⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581642131 : Nat.Prime 8712504158095956944588460579895099454926532901296829581642131 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581642131 2 [(2, 1), (3, 1), (5, 1), (7, 1), (4513, 1), (1478644887827, 1), (1271630467442267869051, 1), (4889152223644341806753, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1478644887827, prime_1271630467442267869051, prime_4889152223644341806753⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4396875479 : Nat.Prime 4396875479 :=
  prime_of_lucas 4396875479 19 [(2, 1), (17, 2), (269, 1), (28279, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_105525011497 : Nat.Prime 105525011497 :=
  prime_of_lucas 105525011497 10 [(2, 3), (3, 1), (4396875479, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_4396875479⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19469022509109226727 : Nat.Prime 19469022509109226727 :=
  prime_of_lucas 19469022509109226727 5 [(2, 1), (79, 1), (1167701, 1), (105525011497, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_105525011497⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8949668294639 : Nat.Prime 8949668294639 :=
  prime_of_lucas 8949668294639 7 [(2, 1), (19, 1), (47, 1), (419, 1), (977, 1), (12241, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17899336589279 : Nat.Prime 17899336589279 :=
  prime_of_lucas 17899336589279 13 [(2, 1), (8949668294639, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_8949668294639⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1661105983 : Nat.Prime 1661105983 :=
  prime_of_lucas 1661105983 5 [(2, 1), (3, 1), (79, 1), (3504443, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_112838929425191 : Nat.Prime 112838929425191 :=
  prime_of_lucas 112838929425191 13 [(2, 1), (5, 1), (6793, 1), (1661105983, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1661105983⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_36355355606797057186616291203 : Nat.Prime 36355355606797057186616291203 :=
  prime_of_lucas 36355355606797057186616291203 5 [(2, 1), (3, 2), (17899336589279, 1), (112838929425191, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_17899336589279, prime_112838929425191⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3271982004611735146795466208271 : Nat.Prime 3271982004611735146795466208271 :=
  prime_of_lucas 3271982004611735146795466208271 3 [(2, 1), (3, 2), (5, 1), (36355355606797057186616291203, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_36355355606797057186616291203⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8712504158095956944588460579895099454926532901296829581642341 : Nat.Prime 8712504158095956944588460579895099454926532901296829581642341 :=
  prime_of_lucas 8712504158095956944588460579895099454926532901296829581642341 6 [(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (433, 1), (25933, 1), (19469022509109226727, 1), (3271982004611735146795466208271, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19469022509109226727, prime_3271982004611735146795466208271⟩)
    (by decide +kernel) (by decide +kernel)

private def wits_0 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 23, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2, 43, 2, 0, 2, 3, 2, 37, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, 53, 2, 59, 2, 3, 2, 5, 2, 107, 2, 3, 2, 13, 2, 47, 2, 3, 2, 7, 2, 41, 2, 3, 2, 71, 2, 5, 2, 3, 2, 131, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 83, 2, 109, 2, 3, 2, 19, 2, 23, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2, 17, 2, 7, 2, 3, 2, 0, 2, 89, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 67, 2, 3, 2, 7, 2, 0, 2, 3, 2, 47, 2, 269, 2, 3, 2, 103, 2, 5, 2, 3, 2, 59, 2, 127, 2, 3, 2, 5, 2, 11, 2, 3, 2, 79, 2, 0, 2, 3, 2, 97, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2]

private theorem gap_0 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 0 + 1) wits_0 = true := by
  decide +kernel

private theorem len_0 : wits_0.length = 209 := by
  decide +kernel

private def wits_1 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 31, 2, 3, 2, 13, 2, 0, 2, 3, 2, 17, 2, 5, 2, 3, 2, 61, 2, 181, 2, 3, 2, 5, 2, 23, 2, 3, 2, 389, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 191, 2, 5, 2, 3, 2, 37, 2, 53, 2, 3, 2, 5, 2, 113, 2, 3, 2, 107, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 227, 2, 3, 2, 89, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 31, 2, 79, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 71, 2, 3, 2, 7, 2, 19, 2, 3, 2, 53, 2, 103, 2, 3, 2, 13, 2, 5, 2, 3, 2, 199, 2, 97, 2, 3, 2, 5, 2, 977, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2]

private theorem gap_1 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 1 + 1) wits_1 = true := by
  decide +kernel

private theorem len_1 : wits_1.length = 209 := by
  decide +kernel

private def wits_2 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 83, 2, 3, 2, 17, 2, 0, 2, 3, 2, 163, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 101, 2, 3, 2, 13, 2, 173, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 641, 2, 3, 2, 5, 2, 13, 2, 3, 2, 37, 2, 0, 2, 3, 2, 7, 2, 353, 2, 3, 2, 113, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 743, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 401, 2, 3, 2, 5, 2, 0, 2, 3, 2, 73, 2, 7, 2, 3, 2, 43, 2, 67, 2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 577, 2, 3, 2, 7, 2, 11, 2, 3, 2, 251, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2, 83, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 131, 2, 3, 2, 13, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 677, 2]

private theorem gap_2 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 2 + 1) wits_2 = true := by
  decide +kernel

private theorem len_2 : wits_2.length = 209 := by
  decide +kernel

private def wits_3 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 101, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 89, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 127, 2, 0, 2, 3, 2, 5, 2, 73, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 37, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2, 47, 2, 157, 2, 3, 2, 11, 2, 0, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 239, 2, 3, 2, 5, 2, 109, 2, 3, 2, 0, 2, 7, 2, 3, 2, 29, 2, 59, 2, 3, 2, 13, 2, 5, 2, 3, 2, 97, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 71, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 173, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 0, 2, 79, 2, 3, 2, 67, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2]

private theorem gap_3 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 3 + 1) wits_3 = true := by
  decide +kernel

private theorem len_3 : wits_3.length = 209 := by
  decide +kernel

private def wits_4 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 223, 2, 257, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 449, 2, 29, 2, 3, 2, 59, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 41, 2, 43, 2, 3, 2, 5, 2, 53, 2, 3, 2, 281, 2, 11, 2, 3, 2, 7, 2, 47, 2, 3, 2, 107, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 19, 2, 3, 2, 17, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 31, 2, 3, 2, 61, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2, 73, 2, 739, 2, 3, 2, 5, 2, 103, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 37, 2, 3, 2, 47, 2, 5, 2, 3, 2, 19, 2, 0, 2, 3, 2, 5, 2, 191, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 983, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2]

private theorem gap_4 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 4 + 1) wits_4 = true := by
  decide +kernel

private theorem len_4 : wits_4.length = 209 := by
  decide +kernel

private def wits_5 : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 41, 2, 3, 2, 11, 2, 0, 2, 3, 2, 43, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 31, 2, 61, 2, 3, 2, 83, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 487, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 59, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 643, 2, 3, 2, 17, 2, 31, 2, 3, 2, 37, 2, 43, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 113, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 109, 2, 5, 2, 3, 2, 11, 2, 47, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7, 2, 23, 2, 3, 2, 0, 2, 17, 2, 3, 2, 593, 2, 5, 2, 3, 2, 67, 2, 29, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2]

private theorem gap_5 : gapOK (8712504158095956944588460579895099454926532901296829581641081 + 210 * 5 + 1) wits_5 = true := by
  decide +kernel

private theorem len_5 : wits_5.length = 209 := by
  decide +kernel

private theorem term_prime (j : ℕ) (hj : j < 7) : (8712504158095956944588460579895099454926532901296829581641081 + 210 * j).Prime := by
  interval_cases j
  exacts [prime_8712504158095956944588460579895099454926532901296829581641081, prime_8712504158095956944588460579895099454926532901296829581641291, prime_8712504158095956944588460579895099454926532901296829581641501, prime_8712504158095956944588460579895099454926532901296829581641711, prime_8712504158095956944588460579895099454926532901296829581641921, prime_8712504158095956944588460579895099454926532901296829581642131, prime_8712504158095956944588460579895099454926532901296829581642341]

private theorem gap_composite (j k : ℕ) (hj : j < 6) (hk : k < 209) :
    ¬ (8712504158095956944588460579895099454926532901296829581641081 + 210 * j + 1 + k).Prime := by
  interval_cases j
  exacts [gapOK_sound _ _ gap_0 k (by rw [len_0]; exact hk), gapOK_sound _ _ gap_1 k (by rw [len_1]; exact hk), gapOK_sound _ _ gap_2 k (by rw [len_2]; exact hk), gapOK_sound _ _ gap_3 k (by rw [len_3]; exact hk), gapOK_sound _ _ gap_4 k (by rw [len_4]; exact hk), gapOK_sound _ _ gap_5 k (by rw [len_5]; exact hk)]

/-- The progression from 8712504158095956944588460579895099454926532901296829581641081 to 8712504158095956944588460579895099454926532901296829581642341 has common difference 210 and consists
of consecutive primes. -/
theorem seven_consecutive :
    ({8712504158095956944588460579895099454926532901296829581641081, 8712504158095956944588460579895099454926532901296829581641291, 8712504158095956944588460579895099454926532901296829581641501, 8712504158095956944588460579895099454926532901296829581641711, 8712504158095956944588460579895099454926532901296829581641921, 8712504158095956944588460579895099454926532901296829581642131, 8712504158095956944588460579895099454926532901296829581642341} : Set ℕ).IsAPAndPrimeProgressionOfLength 7 := by
  have hap : ({8712504158095956944588460579895099454926532901296829581641081, 8712504158095956944588460579895099454926532901296829581641291, 8712504158095956944588460579895099454926532901296829581641501, 8712504158095956944588460579895099454926532901296829581641711, 8712504158095956944588460579895099454926532901296829581641921, 8712504158095956944588460579895099454926532901296829581642131, 8712504158095956944588460579895099454926532901296829581642341} : Set ℕ).IsAPOfLengthWith
      7 8712504158095956944588460579895099454926532901296829581641081 210 := by
    constructor
    · norm_num [Set.encard_insert_of_notMem]
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop,
        nsmul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩,
          ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩, ⟨6, by decide, rfl⟩]
      · rintro ⟨j, hj, rfl⟩
        have : j < 7 := ENat.natCast_lt_natCast.mp hj
        interval_cases j <;> decide
  refine ⟨⟨8712504158095956944588460579895099454926532901296829581641081, 210, hap⟩, Nat.count Nat.Prime 8712504158095956944588460579895099454926532901296829581641081, hap.card, hap.eq.trans ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' : j < 7 := ENat.natCast_lt_natCast.mp hj
  rw [Erdos141Gaps.nth_prime_of_gaps (by norm_num) term_prime
    (fun j k hj hk => gap_composite j k (by omega) (by omega)) j hj']
  simp [Nat.mul_comm]

/-- There exists a length-seven arithmetic progression of consecutive primes. -/
theorem exists_seven : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 7 :=
  ⟨_, seven_consecutive⟩

end ErdosSwarm.Erdos141Seven

