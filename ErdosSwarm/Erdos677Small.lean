import FormalConjectures.ErdosProblems.«677»
import ErdosSwarm.Erdos373Suranyi

/-!
# Erdős Problem 677 for `m ≤ 1000`

Formal Conjectures states (`Erdos677.erdos_677`, research open): for all `m n k` with `k > 0` and
`m ≥ n + k`, `M(m, k) ≠ M(n, k)`, where `M(n, k) = lcm(n + 1, …, n + k)` is
`Finset.lcmInterval n k`. This file proves it for `m ≤ 1000` (`erdos_677_le_1000`), and proves FC
equivalent to the statement restricted to `m > 1000` (`erdos_677_iff_gt_1000`). It does not cover
`m > 1000`.

Method:
* `lcmL n k` computes `M(n, k)` by a fold of `Nat.lcm` (`lcmL_eq`).
* If `m + j` is prime for some `1 ≤ j ≤ k`, that prime divides `M(m, k)` but not `M(n, k)`, since
  every element of `(n, n + k]` is at most `m` (`ne_of_prime`). So for each `m` only the `k` below
  the first prime after `m` need checking (`kLoop`, primality by the trial division `isPrimeTD` of
  `Erdos373Suranyi`).
* For those `k`, `nLoop` checks every `n ≤ m - k`: either `n + 1 ∤ M(m, k)` (while `n + 1` divides
  `M(n, k)`) or `lcmL n k ≠ M(m, k)`.
* `checkRange lo len` runs `kLoop` for `lo ≤ m < lo + len`; the chunks cover `1 ≤ m ≤ 1000` and are
  checked by `decide +kernel`.

No `native_decide`.
-/

namespace ErdosSwarm.Erdos677Small

open Finset ErdosSwarm.Erdos373Suranyi

/-- `lcm(n + 1, …, n + k)` as a fold. -/
def lcmL (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (lcmL n k) (n + k + 1)

theorem lcmL_eq (n k : ℕ) : lcmL n k = lcmInterval n k := by
  induction k with
  | zero => simp [lcmL, lcmInterval]
  | succ k ih =>
    have hs : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [lcmL, ih, lcmInterval, lcmInterval, hs, Finset.lcm_insert, id, lcm_eq_nat_lcm,
      Nat.lcm_comm]

theorem succ_dvd_lcmInterval (n k : ℕ) (hk : 0 < k) : n + 1 ∣ lcmInterval n k :=
  Finset.dvd_lcm (s := Ioc n (n + k)) (f := id) (by simp only [mem_Ioc]; omega)

/-- A prime in `(m, m + k]` separates `M(m, k)` from `M(n, k)` when `n + k ≤ m`. -/
theorem ne_of_prime {m n k p : ℕ} (hp : p.Prime) (hmp : m < p) (hpk : p ≤ m + k)
    (hnk : n + k ≤ m) : lcmInterval m k ≠ lcmInterval n k := by
  intro h
  have h1 : p ∣ lcmInterval n k := by
    rw [← h]; exact Finset.dvd_lcm (s := Ioc m (m + k)) (f := id) (by simp only [mem_Ioc]; omega)
  have h2 : p ∣ ∏ x ∈ Ioc n (n + k), x := h1.trans (Finset.lcm_dvd_prod _ _)
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h2
  rw [mem_Ioc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

/-- `nLoop k L c` checks `n = c - 1, …, 0`: `n + 1 ∤ L` or `lcmL n k ≠ L`. -/
def nLoop (k L : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => (L % (c + 1) != 0 || lcmL c k != L) && nLoop k L c

theorem nLoop_sound (k L : ℕ) (hk : 0 < k) :
    ∀ c, nLoop k L c = true → ∀ n < c, lcmInterval n k ≠ L
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | c + 1, h, n, hn => by
    rw [nLoop, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
    · exact nLoop_sound k L hk c h.2 n hlt
    · intro heq
      have hd := succ_dvd_lcmInterval n k hk
      rw [heq] at hd
      rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne, lcmL_eq, heq] at h
      rcases h.1 with h1 | h1
      · exact h1 (Nat.mod_eq_zero_of_dvd hd)
      · exact h1 rfl

/-- For fixed `m`, walk `k = j, j + 1, …` until `m < k` or `m + k` is prime, running `nLoop` on
`n ≤ m - k` for each `k` passed (with fuel). -/
def kLoop (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, j =>
    if m < j then true
    else if isPrimeTD (m + j) then true
    else nLoop j (lcmL m j) (m - j + 1) && kLoop m f (j + 1)

theorem kLoop_sound (m : ℕ) : ∀ f j, 0 < j → kLoop m f j = true →
    ∀ k n, j ≤ k → n + k ≤ m → lcmInterval m k ≠ lcmInterval n k
  | 0, _, _, h => by simp [kLoop] at h
  | f + 1, j, hj, h => by
    intro k n hjk hnk
    simp only [kLoop] at h
    split_ifs at h with h1 h2
    · omega
    · exact ne_of_prime (prime_of_isPrimeTD h2) (by omega) (by omega) hnk
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · have := nLoop_sound j (lcmL m j) hj (m - j + 1) h.1 n (by omega)
        rw [lcmL_eq] at this
        exact fun e => this e.symm
      · exact kLoop_sound m f (j + 1) (by omega) h.2 k n hlt hnk

/-- `kLoop m (m + 1) 1` for every `lo ≤ m < lo + len`. -/
def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => kLoop (lo + len) (lo + len + 1) 1 && checkRange lo len

theorem checkRange_sound (lo : ℕ) : ∀ len, checkRange lo len = true →
    ∀ m, lo ≤ m → m < lo + len → ∀ k n, 0 < k → n + k ≤ m →
      lcmInterval m k ≠ lcmInterval n k
  | 0, _, m, h1, h2 => by omega
  | len + 1, h, m, h1, h2 => by
    rw [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < lo + len + 1 by omega) with hlt | rfl
    · exact checkRange_sound lo len h.2 m h1 hlt
    · intro k n hk hnk
      exact kLoop_sound (lo + len) _ 1 one_pos h.1 k n hk hnk

-- The kernel work grows like `m²`, so the chunks shrink as `m` grows (about a minute each).

theorem chunk_0 : checkRange 1 629 = true := by decide +kernel
theorem chunk_1 : checkRange 630 164 = true := by decide +kernel
theorem chunk_2 : checkRange 794 115 = true := by decide +kernel
theorem chunk_3 : checkRange 909 92 = true := by decide +kernel

theorem ne_le_1000 {m n k : ℕ} (hm : m ≤ 1000) (hk : 0 < k) (hnk : n + k ≤ m) :
    lcmInterval m k ≠ lcmInterval n k := by
  rcases Nat.lt_or_ge m 630 with h1 | h1
  · exact checkRange_sound 1 629 chunk_0 m (by omega) (by omega) k n hk hnk
  rcases Nat.lt_or_ge m 794 with h2 | h2
  · exact checkRange_sound 630 164 chunk_1 m h1 (by omega) k n hk hnk
  rcases Nat.lt_or_ge m 909 with h3 | h3
  · exact checkRange_sound 794 115 chunk_2 m h2 (by omega) k n hk hnk
  · exact checkRange_sound 909 92 chunk_3 m h3 (by omega) k n hk hnk

/-- FC `Erdos677.erdos_677` holds for every `m ≤ 1000`. -/
theorem erdos_677_le_1000 :
    ∀ (m n k : ℕ), m ≤ 1000 → k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k :=
  fun _ _ _ hm hk hnk => ne_le_1000 hm hk hnk

/-- So FC `Erdos677.erdos_677` is equivalent to its restriction to `m > 1000`. -/
theorem erdos_677_iff_gt_1000 :
    type_of% @Erdos677.erdos_677 ↔
      ∀ (m n k : ℕ), 1000 < m → k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k := by
  constructor
  · exact fun h m n k _ => h m n k
  · intro h m n k hk hnk
    rcases Nat.lt_or_ge 1000 m with hm | hm
    · exact h m n k hm hk hnk
    · exact ne_le_1000 hm hk hnk

end ErdosSwarm.Erdos677Small
