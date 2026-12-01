import ErdosSwarm.Erdos5
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Erdős Problem 5: the residue assignment behind a long run of composites

Given a count inequality for the candidates left by the medium primes, a Chinese-remainder
construction yields `m` with `m + 1, …, m + u·x` all composite (Erdős–Rankin sieve).
-/

open Real Filter

namespace ErdosSwarm.Erdos5

theorem dvd_of_modEq_sub {p a i : ℕ} (hp : 0 < p) (h : a ≡ (p - i % p) % p [MOD p]) : p ∣ a + i := by
  have h1 : (p - i % p) % p ≡ p - i % p [MOD p] := Nat.mod_modEq _ _
  have h2 : a + i ≡ (p - i % p) + i % p [MOD p] :=
    (h.trans h1).add (Nat.mod_modEq i p).symm
  have h3 : (p - i % p) + i % p = p := by
    have := Nat.mod_lt i hp
    omega
  rw [h3] at h2
  exact (Nat.modEq_zero_iff_dvd.1 (h2.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))

open Classical in
theorem exists_run_of_count (x z u : ℕ) (hzx : z ≤ x / 4) (hx : 1 ≤ x)
    (hcount : ((primorial z).totient : ℝ) *
        ((Finset.Icc 1 (u * x)).filter
          (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z ∨ x / 4 < p)).card
      ≤ (primorial z : ℝ) * ((Finset.Ioc (x / 4) x).filter Nat.Prime).card) :
    ∃ m : ℕ, x < m ∧ m < (x + 2) * primorial x ∧ ∀ i ∈ Finset.Icc 1 (u * x), ¬ (m + i).Prime := by
  set C := (Finset.Icc 1 (u * x)).filter
          (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z ∨ x / 4 < p) with hC
  set S := (Finset.Ioc (x / 4) x).filter Nat.Prime with hS
  have hP : 0 < primorial z := primorial_pos z
  obtain ⟨m₀, hm₀, hB⟩ := exists_shift_few_coprime hP C
  set B := C.filter fun n => Nat.Coprime (m₀ + n) (primorial z) with hBdef
  have hBS : B.card ≤ S.card := by
    have h1 : (B.card : ℝ) * primorial z ≤ (primorial z : ℝ) * S.card := hB.trans hcount
    have h2 : (B.card : ℝ) ≤ S.card := by
      have hPr : (0 : ℝ) < primorial z := by exact_mod_cast hP
      nlinarith
    exact_mod_cast h2
  -- injective assignment of large primes
  obtain ⟨q, hqS, hqinj⟩ : ∃ q : ℕ → ℕ, (∀ n ∈ B, q n ∈ S) ∧ Set.InjOn q B := by
    have : Nonempty (B ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using hBS)
    obtain ⟨e⟩ := this
    refine ⟨fun n => if h : n ∈ B then (e ⟨n, h⟩ : ℕ) else 0, ?_, ?_⟩
    · intro n hn
      simp only [hn, dite_true]
      exact (e ⟨n, hn⟩).2
    · intro a ha b hb hab
      have ha' : a ∈ B := ha
      have hb' : b ∈ B := hb
      simp only [dif_pos ha', dif_pos hb'] at hab
      have := e.injective (Subtype.ext hab)
      simpa using this
  let r : ℕ → ℕ := fun p =>
    if p ≤ z then m₀ % p
    else if p ≤ x / 4 then 0
    else if h : ∃ n ∈ B, q n = p then (p - h.choose % p) % p else 0
  let T : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ i ∈ T, id i ≠ 0 := by
    intro i hi
    simp only [T, Finset.mem_filter] at hi
    exact hi.2.ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact (Nat.coprime_primes ha.2 hb.2).2 hab
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset r id T hs pp
  have hdvdP : ∀ p ∈ T, p ∣ primorial x := by
    intro p hp
    simp only [T, Finset.mem_filter, Finset.mem_range] at hp
    exact (hp.2.dvd_primorial_iff).2 (by omega)
  set m' := m % primorial x + (x + 1) * primorial x with hm'
  have hPx : 0 < primorial x := primorial_pos x
  have hmm' : ∀ p ∈ T, m' ≡ r p [MOD p] := by
    intro p hp
    have h1 : m' ≡ m [MOD p] := by
      have hd := hdvdP p hp
      have a1 : m % primorial x ≡ m [MOD p] := by
        have : m % primorial x ≡ m [MOD primorial x] := Nat.mod_modEq _ _
        exact this.of_dvd hd
      have a2 : (x + 1) * primorial x ≡ 0 [MOD p] := by
        exact (Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_left hd _)
      simpa [hm'] using a1.add a2
    exact h1.trans (hm p hp)
  refine ⟨m', ?_, ?_, ?_⟩
  · have : 0 < (x + 1) * primorial x := Nat.mul_pos (by omega) hPx
    have : x + 1 ≤ (x + 1) * primorial x := Nat.le_mul_of_pos_right _ hPx
    omega
  · have h1 : m % primorial x < primorial x := Nat.mod_lt _ hPx
    calc m' < primorial x + (x + 1) * primorial x := by omega
      _ = (x + 2) * primorial x := by ring
  · intro i hi hprime
    rw [Finset.mem_Icc] at hi
    have hbig : x < m' + i := by
      have : 0 < (x + 1) * primorial x := Nat.mul_pos (by omega) hPx
      have : x + 1 ≤ (x + 1) * primorial x := Nat.le_mul_of_pos_right _ hPx
      omega
    -- find a prime `p ≤ x` dividing `m' + i`
    have hmemT : ∀ p, p.Prime → p ≤ x → p ∈ T := by
      intro p hp hpx
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp⟩
    have key : ∃ p ∈ T, p ∣ m' + i := by
      by_cases hiC : i ∈ C
      · by_cases hiB : i ∈ B
        · have hqi := hqS i hiB
          simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hqi
          have hmem : q i ∈ T := hmemT _ hqi.2 hqi.1.2
          refine ⟨q i, hmem, ?_⟩
          have hr := hmm' (q i) hmem
          have hex : ∃ n ∈ B, q n = q i := ⟨i, hiB, rfl⟩
          have hrv : r (q i) = (q i - hex.choose % q i) % q i := by
            simp only [r]
            rw [if_neg (by omega), if_neg (by omega), dif_pos hex]
          have hch : hex.choose = i :=
            hqinj hex.choose_spec.1 hiB hex.choose_spec.2
          rw [hrv, hch] at hr
          exact dvd_of_modEq_sub hqi.2.pos hr
        · have hnc : ¬ Nat.Coprime (m₀ + i) (primorial z) := by
            intro hc
            exact hiB (by simp only [hBdef, Finset.mem_filter]; exact ⟨hiC, hc⟩)
          obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
          have hpz : p ≤ z := (hp.dvd_primorial_iff).1 hp2
          have hmem : p ∈ T := hmemT p hp (by omega)
          refine ⟨p, hmem, ?_⟩
          have hr := hmm' p hmem
          have hrv : r p = m₀ % p := by simp only [r]; rw [if_pos hpz]
          rw [hrv] at hr
          have h3 : m' + i ≡ m₀ + i [MOD p] := (hr.trans (Nat.mod_modEq _ _)).add_right i
          exact (Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 hp1)))
      · simp only [hC, Finset.mem_filter, Finset.mem_Icc, not_and, not_forall] at hiC
        obtain ⟨p, hp, hpi, hpn⟩ := hiC hi
        rw [not_or, not_le, not_lt] at hpn
        have hmem : p ∈ T := hmemT p hp (by omega)
        refine ⟨p, hmem, ?_⟩
        have hr := hmm' p hmem
        have hrv : r p = 0 := by
          simp only [r]; rw [if_neg (by omega), if_pos hpn.2]
        rw [hrv] at hr
        exact dvd_add (Nat.modEq_zero_iff_dvd.1 hr) hpi
    obtain ⟨p, hpT, hpd⟩ := key
    simp only [T, Finset.mem_filter, Finset.mem_range] at hpT
    rcases (Nat.Prime.eq_one_or_self_of_dvd hprime p hpd) with h | h
    · exact hpT.2.one_lt.ne' h
    · omega

end ErdosSwarm.Erdos5
