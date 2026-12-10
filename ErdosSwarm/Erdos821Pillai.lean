import Mathlib
import FormalConjectures.ErdosProblems.«821»

/-!
# Erdős #821: Pillai's theorem `limsup g(n) = ∞`

FC's `Erdos821.g n` is the number of `m` with `φ m = n`. This file proves FC's
`erdos_821.variants.pillai`, `limsup g(n) = ⊤`, as `pillai`.

Proof.
* Fibres are finite: if `φ m = n ≥ 1`, then every prime `p ∣ m` has `p - 1 = φ p ∣ n`, so
  `p ≤ n + 1`, and `m ≤ m ∏ (p - 1) = n ∏ p ≤ n (n + 1)^(n + 2)`
  (`Nat.totient_mul_prod_primeFactors`).
* Many primes in some window `(Y, 2Y]`: otherwise `π(2^k) ≤ k (r + 1)`, while
  `2^n ≤ (n + 1) lcm(1..n) ≤ (n + 1) n^π(n)` (`Chebyshev.two_pow_le_mul_lcmUpto`), and
  `n = 2^k` with `k = r + 10` gives `2^k ≤ k + 1 + k² (r + 1) ≤ k³`, contradicting `k³ < 2^k`.
* A common value: let `F = Y!`, `P = ∏_{q ∣ F} q` and `Q = ∏_{q ∣ F} (q - 1)`. Every prime
  `p ∈ (Y, 2Y]` has `p - 1 ∣ F²`, and `m_p = p · P · (F^(K+2) / (p - 1))` has
  `φ(m_p) = F^(K+2) Q`. Distinct `p` give distinct `m_p`. So `F^(K+2) Q` has at least as many
  preimages as `(Y, 2Y]` has primes, for every `K`.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos821

open Nat Finset Filter

/-- `lcm(1, …, n) ≤ n ^ π(n)`. -/
theorem lcmUpto_le_pow_primeCounting (n : ℕ) : n.lcmUpto ≤ n ^ n.primeCounting := by
  rw [lcmUpto_eq_prod_pow_log, ← primesLE_card_eq_primeCounting]
  calc ∏ p ∈ n.primesLE, p ^ Nat.log p n ≤ ∏ _p ∈ n.primesLE, n := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hp' : p < n + 1 ∧ p.Prime := by simpa [Nat.primesLE, Nat.mem_primesBelow] using hp
        exact Nat.pow_log_le_self p (by have := hp'.2.two_le; omega)
    _ = n ^ n.primesLE.card := Finset.prod_const n

/-- `π(2Y) ≤ π(Y) + #{primes in (Y, 2Y]}`. -/
theorem primeCounting_two_mul_le (Y : ℕ) :
    (2 * Y).primeCounting ≤ Y.primeCounting + ((Finset.Ioc Y (2 * Y)).filter Nat.Prime).card := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  have hp' : p < 2 * Y + 1 ∧ p.Prime := by simpa [Nat.primesLE, Nat.mem_primesBelow] using hp
  rcases Nat.lt_or_ge Y p with h | h
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h, by omega⟩, hp'.2⟩)
  · exact Finset.mem_union_left _
      (by simpa [Nat.primesLE, Nat.mem_primesBelow] using And.intro (by omega : p < Y + 1) hp'.2)

theorem cube_lt_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h10 : 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk
    have : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [h10]
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := this
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- For every `r` some window `(Y, 2Y]` with `Y ≥ 2` contains at least `r` primes. -/
theorem exists_window (r : ℕ) :
    ∃ Y, 2 ≤ Y ∧ r ≤ ((Finset.Ioc Y (2 * Y)).filter Nat.Prime).card := by
  by_contra hne
  push Not at hne
  have hw : ∀ k, (2 ^ k).primeCounting ≤ k * (r + 1) := by
    intro k
    induction k with
    | zero => simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    | succ k ih =>
      rw [pow_succ, mul_comm]
      refine le_trans (primeCounting_two_mul_le _) ?_
      rcases Nat.lt_or_ge (2 ^ k) 2 with h | h
      · have : ((Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime).card ≤ r + 1 := by
          have h1 : 2 ^ k = 1 := by have := Nat.one_le_two_pow (n := k); omega
          rw [h1]
          exact le_trans (by decide : ((Finset.Ioc 1 (2 * 1)).filter Nat.Prime).card ≤ 1)
            (by omega)
        nlinarith
      · have := hne (2 ^ k) h
        nlinarith
  set k := r + 10 with hk
  set n := 2 ^ k with hn
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto n
  have h2 := lcmUpto_le_pow_primeCounting n
  have h3 : n ^ n.primeCounting ≤ n ^ (k * (r + 1)) :=
    Nat.pow_le_pow_right (Nat.two_pow_pos k) (hw k)
  have h4 : n + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have h5 : n ^ (k * (r + 1)) = 2 ^ (k * (k * (r + 1))) := by rw [hn, ← pow_mul]
  have h6 : 2 ^ n ≤ 2 ^ (k + 1 + k * (k * (r + 1))) := by
    rw [pow_add]
    calc 2 ^ n ≤ (n + 1) * n.lcmUpto := h1
      _ ≤ 2 ^ (k + 1) * n ^ (k * (r + 1)) := Nat.mul_le_mul h4 (h2.trans h3)
      _ = _ := by rw [h5]
  have h7 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h6
  have h8 := cube_lt_two_pow (show 10 ≤ k by omega)
  have h9 : k + 1 + k * (k * (r + 1)) ≤ k ^ 3 := by rw [hk]; ring_nf; nlinarith
  omega

/-- Fibres of `φ` are finite: `φ m = n ≥ 1` forces `m ≤ n (n + 1)^(n + 2)`. -/
theorem le_of_totient_eq {m n : ℕ} (hn : 1 ≤ n) (h : φ m = n) : m ≤ n * (n + 1) ^ (n + 2) := by
  have hm : m ≠ 0 := by rintro rfl; simp at h; omega
  have hsub : m.primeFactors ⊆ Finset.range (n + 2) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd : φ p ∣ φ m := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hpp, h] at hd
    have := Nat.le_of_dvd (by omega) hd
    simp only [Finset.mem_range]; omega
  have hkey := Nat.totient_mul_prod_primeFactors m
  have hone : 1 ≤ ∏ p ∈ m.primeFactors, (p - 1) :=
    Finset.one_le_prod' fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hP : ∏ p ∈ m.primeFactors, p ≤ (n + 1) ^ (n + 2) := by
    calc ∏ p ∈ m.primeFactors, p ≤ (n + 1) ^ m.primeFactors.card := by
          apply Finset.prod_le_pow_card
          intro p hp
          have := Finset.mem_range.1 (hsub hp); omega
      _ ≤ (n + 1) ^ (n + 2) := by
          apply Nat.pow_le_pow_right (by omega)
          simpa using Finset.card_le_card hsub
  calc m ≤ m * ∏ p ∈ m.primeFactors, (p - 1) := Nat.le_mul_of_pos_right m hone
    _ = n * ∏ p ∈ m.primeFactors, p := by rw [← hkey, h]
    _ ≤ n * (n + 1) ^ (n + 2) := Nat.mul_le_mul_left n hP

theorem setOf_totient_eq_finite {n : ℕ} (hn : 1 ≤ n) : {m | φ m = n}.Finite :=
  (Set.finite_Iic (n * (n + 1) ^ (n + 2))).subset fun _ hm => le_of_totient_eq hn hm

/-- A prime `p ∈ (Y, 2Y]` has `p - 1 ∣ (Y!)²`. -/
theorem sub_one_dvd_factorial_sq {Y p : ℕ} (hY : 2 ≤ Y) (hp : p.Prime) (h1 : Y < p)
    (h2 : p ≤ 2 * Y) : p - 1 ∣ Y ! ^ 2 := by
  have hodd : p ≠ 2 := by omega
  obtain ⟨j, hj⟩ := (hp.odd_of_ne_two hodd)
  have hj1 : 1 ≤ j := by omega
  have hjY : j ≤ Y := by omega
  rw [show p - 1 = 2 * j by omega, sq]
  exact Nat.mul_dvd_mul (Nat.dvd_factorial (by norm_num) hY) (Nat.dvd_factorial hj1 hjY)

/-- The core construction: for `Y ≥ 2`, every prime `p ∈ (Y, 2Y]` gives a preimage
`p · P · F^(K+2) / (p - 1)` of `F^(K+2) · Q` under `φ`, where `F = Y!`. -/
theorem totient_witness {Y p : ℕ} (K : ℕ) (hY : 2 ≤ Y) (hp : p.Prime) (h1 : Y < p)
    (h2 : p ≤ 2 * Y) :
    φ (p * ((∏ q ∈ (Y !).primeFactors, q) * (Y ! ^ (K + 2) / (p - 1)))) =
      Y ! ^ (K + 2) * ∏ q ∈ (Y !).primeFactors, (q - 1) := by
  set F := Y ! with hF
  set P := ∏ q ∈ F.primeFactors, q with hPdef
  have hF0 : F ≠ 0 := Nat.factorial_ne_zero Y
  have hdvd : p - 1 ∣ F ^ (K + 2) := by
    rw [pow_add]
    exact Dvd.dvd.mul_left (sub_one_dvd_factorial_sq hY hp h1 h2) _
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  set D := F ^ (K + 2) / (p - 1) with hD
  have hDmul : D * (p - 1) = F ^ (K + 2) := Nat.div_mul_cancel hdvd
  have hD0 : D ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hDmul; exact pow_ne_zero _ hF0 hDmul.symm
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hPpf : P.primeFactors = F.primeFactors :=
    Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors hq
  have hDpf : D.primeFactors ⊆ F.primeFactors := by
    have := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) (pow_ne_zero _ hF0)
    rwa [Nat.primeFactors_pow _ (by omega)] at this
  have hBpf : (P * D).primeFactors = F.primeFactors := by
    rw [Nat.primeFactors_mul hP0 hD0, hPpf]
    exact Finset.union_eq_left.2 hDpf
  have hcop : Nat.Coprime p (P * D) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpd
    have : p ∈ F.primeFactors := by
      rw [← hBpf]; exact Nat.mem_primeFactors.2 ⟨hp, hpd, mul_ne_zero hP0 hD0⟩
    have := (Nat.Prime.dvd_factorial hp).1 (Nat.dvd_of_mem_primeFactors this)
    omega
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_eq_div_primeFactors_mul (P * D),
    hBpf, ← hPdef, Nat.mul_div_cancel_left D (Nat.pos_of_ne_zero hP0), ← hDmul]
  ring

/-- For every `r` and `N` some `n ≥ N` has at least `r` preimages under `φ`. -/
theorem exists_large_fibre (r N : ℕ) : ∃ n, N ≤ n ∧ r ≤ Erdos821.g n := by
  obtain ⟨Y, hY, hr⟩ := exists_window r
  set F := Y ! with hF
  set W := (Finset.Ioc Y (2 * Y)).filter Nat.Prime with hW
  set n := F ^ (N + 2) * ∏ q ∈ F.primeFactors, (q - 1) with hn
  have hQ : 1 ≤ ∏ q ∈ F.primeFactors, (q - 1) :=
    Finset.one_le_prod' fun q hq => by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  have hF2 : 2 ≤ F := by
    have := Nat.self_le_factorial Y; omega
  have hNn : N ≤ n := by
    have h1 : N < 2 ^ (N + 2) := by
      have := Nat.lt_two_pow_self (n := N); rw [pow_add]; omega
    have h2 : 2 ^ (N + 2) ≤ F ^ (N + 2) := Nat.pow_le_pow_left hF2 _
    have h3 : F ^ (N + 2) ≤ n := Nat.le_mul_of_pos_right _ hQ
    omega
  refine ⟨n, hNn, ?_⟩
  set w : ℕ → ℕ := fun p => p * ((∏ q ∈ F.primeFactors, q) * (F ^ (N + 2) / (p - 1))) with hwdef
  have hmem : ∀ p ∈ W, w p ∈ {m | φ m = n} := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hpI
    exact totient_witness N hY hpp h1 h2
  have hinj : Set.InjOn w W := by
    intro p hp p' hp' heq
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpI', hpp'⟩ := Finset.mem_filter.1 hp'
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hpI
    obtain ⟨h1', h2'⟩ := Finset.mem_Ioc.1 hpI'
    by_contra hne
    have hdvd : p ∣ w p' := by rw [← heq]; exact Dvd.intro _ rfl
    have hn0 : n ≠ 0 := by
      have : 0 < F ^ (N + 2) := pow_pos (by omega) _
      positivity
    have hw0 : w p' ≠ 0 := by
      intro h0
      have := hmem p' hp'
      change φ (w p') = n at this
      rw [h0, Nat.totient_zero] at this
      exact hn0 this.symm
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hpp hpp').1 h)
    · have hB0 : (∏ q ∈ F.primeFactors, q) * (F ^ (N + 2) / (p' - 1)) ≠ 0 := by
        intro h0; apply hw0; simp only [hwdef, h0, mul_zero]
      have hpf : p ∈ ((∏ q ∈ F.primeFactors, q) * (F ^ (N + 2) / (p' - 1))).primeFactors :=
        Nat.mem_primeFactors.2 ⟨hpp, h, hB0⟩
      have hsub : ((∏ q ∈ F.primeFactors, q) * (F ^ (N + 2) / (p' - 1))).primeFactors ⊆
          F.primeFactors := by
        have hF0 : F ≠ 0 := Nat.factorial_ne_zero Y
        refine Nat.primeFactors_mono ?_ (pow_ne_zero (N + 3) hF0) |>.trans
          (Nat.primeFactors_pow _ (by omega)).le
        rw [show F ^ (N + 3) = F * F ^ (N + 2) by ring]
        exact Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd F) (Nat.div_dvd_of_dvd
          ((sub_one_dvd_factorial_sq hY hpp' h1' h2').trans (pow_dvd_pow F (by omega))))
      have := (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors (hsub hpf))
      omega
  have hfin := setOf_totient_eq_finite (n := n) (by
    have : 0 < F ^ (N + 2) := pow_pos (by omega) _
    nlinarith)
  calc r ≤ W.card := hr
    _ = (W.image w).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((W.image w : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {m | φ m = n}.ncard := Set.ncard_le_ncard (by
        intro m hm
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
        exact hmem p hp) hfin
    _ = Erdos821.g n := rfl

/-- FC's `Erdos821.erdos_821.variants.pillai`: `limsup g(n) = ∞` (Pillai). -/
theorem pillai : atTop.limsup (fun n : ℕ ↦ (Erdos821.g n : EReal)) = ⊤ := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.2 fun N => eq_top_iff.2 (le_of_forall_lt fun c hc => ?_)
  have hc' : c ≠ ⊤ := hc.ne
  obtain ⟨r, hr⟩ := exists_nat_gt c.toReal
  obtain ⟨n, hNn, hrn⟩ := exists_large_fibre r N
  calc c ≤ (c.toReal : EReal) := EReal.le_coe_toReal hc'
    _ < ((r : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hr
    _ = (r : EReal) := rfl
    _ ≤ (Erdos821.g n : EReal) := by exact_mod_cast hrn
    _ ≤ ⨆ i, ⨆ (_ : i ≥ N), (Erdos821.g i : EReal) := le_iSup₂_of_le n hNn le_rfl

end ErdosSwarm.Erdos821
