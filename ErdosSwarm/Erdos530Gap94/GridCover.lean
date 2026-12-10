import ErdosSwarm.Erdos530Gap94.GridSound

/-!
# Coverage of the G1a records (brief G1c of the 0.94 plan, Erdős #530)

The replay modules `GridReplay/B` and `GridReplay/D00`, …, `GridReplay/D18` hold the 40,690
records of `experiments/erdos530/grid-certificate-94/rows.json` that `BaseRows` needs, as 36-bit
codes in the format of `GridCheck.replay`. This file states what each module proves about its
codes and how those facts combine.

* `Good sh p code`: the record passes `GridCheck.check` (the conclusion of
  `GridSound.check_of_replay`). `good_of_slices` collects it from the `replay` theorems over
  slices of 128 records.
* `scan`: the direct blocks, sorted by length `n` and lower center, chain without gaps. Each
  length `n ≡ 0 (mod 4)` from 320 to 3716 starts at center `n - 1859` (truncated) and
  continues past `n / 2`. `inv_scan` turns a passing scan into the coverage invariant `Inv`.
* `bndOK`: record `a` of the boundary module is the singleton block at `(a + 1860, a)` with the
  right cut, and also the left cut when `a = 1860`.
-/

namespace ErdosSwarm.Erdos530Gap94.GridCover

open ErdosSwarm.Erdos530Gap94.GridCheck ErdosSwarm.Erdos530Gap94.GridSound
open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq)

/-- Record `k` of a packed list of 36-bit codes. -/
def rec (codes k : ℕ) : ℕ := (codes >>> (36 * k)) &&& (2 ^ 36 - 1)

/-- Slice `t` of 128 records. -/
def slice (codes t : ℕ) : ℕ := (codes >>> (4608 * t)) &&& (2 ^ 4608 - 1)

theorem rec_slice (codes t k : ℕ) (hk : k < 128) : rec (slice codes t) k = rec codes (128 * t + k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [rec, slice, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 36
  · have h1 : 36 * k + j < 4608 := by omega
    have h2 : 4608 * t + (36 * k + j) = 36 * (128 * t + k) + j := by ring
    simp [hj, h1, h2]
  · simp [hj]

/-- The record passes the checker, with the fields as `replay` decodes them. -/
def Good (sh : Shapes) (p : Profiles) (code : ℕ) : Prop :=
  check sh p (code &&& 4095) ((code >>> 12) &&& 2047)
    (((code >>> 12) &&& 2047) + ((code >>> 23) &&& 31)) ((code >>> 28) &&& 63)
    (if code >>> 34 == 0 then 0 else ((code >>> 12) &&& 2047) +
      ((code &&& 4095) - ((code >>> 12) &&& 2047)) / 2)
    (if code >>> 34 == 2 then ((code >>> 12) &&& 2047) / 2 else 0) = true

theorem good_of_replay {sh : Shapes} {p : Profiles} {count codes : ℕ}
    (h : replay sh p count codes = true) {k : ℕ} (hk : k < count) : Good sh p (rec codes k) :=
  check_of_replay h hk

/-- The `replay` theorems over the slices of a module give `Good` for each of its records. -/
theorem good_of_slices {sh : Shapes} {p : Profiles} {count codes : ℕ} (T : ℕ) (hT : count ≤ 128 * T)
    (h : ∀ t < T, replay sh p (min 128 (count - 128 * t)) (slice codes t) = true) :
    ∀ k < count, Good sh p (rec codes k) := by
  intro k hk
  have ht : k / 128 < T := by omega
  have hr : k % 128 < min 128 (count - 128 * (k / 128)) := by
    rw [lt_min_iff]; omega
  have := good_of_replay (h _ ht) hr
  rwa [rec_slice _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod] at this

/-! ## Direct blocks -/

/-- A pair `(n, i)` of `BaseRows` with `4 ∣ n` and right arm `n - i < 1860`. -/
def Direct (m i : ℕ) : Prop := 4 ∣ m ∧ 320 ≤ m ∧ m - 1859 ≤ i ∧ 2 * i ≤ m

/-- One step of the chain: the next block continues the current length at the next center, or
the current length is complete and the block starts the next length at its first center. -/
def advance (st : ℕ × ℕ) (code : ℕ) : Option (ℕ × ℕ) :=
  if (code &&& 4095) = st.1 ∧ ((code >>> 12) &&& 2047) = st.2 then
    some (st.1, ((code >>> 12) &&& 2047) + ((code >>> 23) &&& 31) + 1)
  else if st.1 / 2 < st.2 ∧ (code &&& 4095) = st.1 + 4 ∧
      ((code >>> 12) &&& 2047) = (st.1 + 4) - 1859 then
    some (st.1 + 4, ((code >>> 12) &&& 2047) + ((code >>> 23) &&& 31) + 1)
  else none

/-- Run `advance` over `count` records. -/
def scan (count : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (fun _ st => some st)
    (fun _ next rest st => forceN (rest &&& (2 ^ 36 - 1)) fun code =>
      Option.elim (advance st code) none fun st' => forceN (rest >>> 36) fun r => next r st') count

theorem scan_succ (k rest : ℕ) (st : ℕ × ℕ) : scan (k + 1) rest st =
    Option.elim (advance st (rest &&& (2 ^ 36 - 1))) none fun st' => scan k (rest >>> 36) st' := rfl

/-- Every direct pair before state `(n, next)` in the scan order is in some `G` block. -/
def Inv (G : ℕ → Prop) (st : ℕ × ℕ) : Prop :=
  4 ∣ st.1 ∧ ∀ m i, Direct m i → (m < st.1 ∨ m = st.1 ∧ i < st.2) →
    ∃ code, G code ∧ (code &&& 4095) = m ∧ ((code >>> 12) &&& 2047) ≤ i ∧
      i ≤ ((code >>> 12) &&& 2047) + ((code >>> 23) &&& 31)

theorem inv_start (G : ℕ → Prop) : Inv G (320, 0) := by
  refine ⟨by norm_num, fun m i hD h => ?_⟩
  exfalso; obtain ⟨-, h320, -⟩ := hD; dsimp only at h; omega

theorem inv_advance {G : ℕ → Prop} {st st' : ℕ × ℕ} {code : ℕ} (hG : G code)
    (h : advance st code = some st') (hinv : Inv G st) : Inv G st' := by
  obtain ⟨n, next⟩ := st
  obtain ⟨h4, hcov⟩ := hinv
  dsimp only at h4 hcov
  unfold advance at h
  dsimp only at h
  split_ifs at h with h1 h2
  · cases h
    refine ⟨h4, fun m i hD hm => ?_⟩
    dsimp only at hm
    by_cases hold : m < n ∨ m = n ∧ i < next
    · exact hcov m i hD hold
    · exact ⟨code, hG, by omega, by omega, by omega⟩
  · cases h
    refine ⟨Nat.dvd_add h4 (dvd_refl 4), fun m i hD hm => ?_⟩
    dsimp only at hm
    obtain ⟨hm4, h320, hlo, h2i⟩ := hD
    by_cases hold : m < n ∨ m = n ∧ i < next
    · exact hcov m i ⟨hm4, h320, hlo, h2i⟩ hold
    · have hmn : m = n + 4 := by omega
      exact ⟨code, hG, by omega, by omega, by omega⟩

theorem inv_scan {G : ℕ → Prop} {count codes : ℕ} {st st' : ℕ × ℕ}
    (hG : ∀ k < count, G (rec codes k)) (h : scan count codes st = some st') (hinv : Inv G st) :
    Inv G st' := by
  induction count generalizing codes st with
  | zero => cases h; exact hinv
  | succ m ih =>
    rw [scan_succ] at h
    cases hadv : advance st (codes &&& (2 ^ 36 - 1)) with
    | none => rw [hadv] at h; cases h
    | some st₁ =>
      rw [hadv] at h
      have h0 : G (codes &&& (2 ^ 36 - 1)) := by
        simpa [rec] using hG 0 (Nat.succ_pos _)
      refine ih (codes := codes >>> 36) (st := st₁) (fun k hk => ?_) h (inv_advance h0 hadv hinv)
      have := hG (k + 1) (by omega)
      rwa [rec, show 36 * (k + 1) = 36 + 36 * k by ring, Nat.shiftRight_add] at this

/-- The direct blocks of the last length leave every direct pair covered. -/
theorem direct_of_inv {G : ℕ → Prop} (h : Inv G (3716, 1859)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 1860) (h320 : 320 ≤ a + b) (h4 : 4 ∣ a + b) :
    ∃ code, G code ∧ (code &&& 4095) = a + b ∧ ((code >>> 12) &&& 2047) ≤ a ∧
      a ≤ ((code >>> 12) &&& 2047) + ((code >>> 23) &&& 31) :=
  h.2 (a + b) a ⟨h4, h320, by omega, by omega⟩ (by omega)

/-! ## Boundary records -/

/-- Record `a` is the singleton at `(a + 1860, a)` with the right cut, plus the left cut at
`a = 1860`. -/
def bndRec (a code : ℕ) : Bool :=
  (code &&& 4095) == a + 1860 && ((code >>> 12) &&& 2047) == a && ((code >>> 23) &&& 31) == 0 &&
    (code >>> 34) == (if a == 1860 then 2 else 1)

def bndOK (codes : ℕ) : Bool := (List.range 1861).all fun a => bndRec a (rec codes a)

theorem bnd_fields {codes a : ℕ} (h : bndOK codes = true) (ha : a < 1861) :
    (rec codes a &&& 4095) = a + 1860 ∧ ((rec codes a >>> 12) &&& 2047) = a ∧
      ((rec codes a >>> 23) &&& 31) = 0 ∧
      (rec codes a >>> 34) = (if a = 1860 then 2 else 1) := by
  unfold bndOK at h
  rw [List.all_eq_true] at h
  have := h a (List.mem_range.mpr ha)
  simp only [bndRec, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, h3, ?_⟩
  simpa using h4

end ErdosSwarm.Erdos530Gap94.GridCover
