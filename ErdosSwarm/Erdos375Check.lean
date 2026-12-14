import FormalConjectures.ErdosProblems.«375»

/-!
# Erdős Problem 375 (Grimm's conjecture) for small `n`

FC `Erdos375.erdos_375` (research open) asks: if `n ≥ 1` and `n + 1, …, n + k` are all
non-prime, are there distinct primes `p i ∣ n + i + 1`? This module has the checker and
its soundness (`scan_sound`); `Erdos375ScanLo` and `Erdos375ScanHi` run it in the kernel, and
`Erdos375Small` puts the result together for every `n ≤ 100000`.

* The scan walks over windows `(q, q')`, where `q'` is the next number after `q` that passes
  trial division by the primes below `1024` (`isP`), so `q'` is prime. A run of non-primes that
  starts after `q` ends before `q'`.
* Inside a window of length `L = q' - q`, the cofactor `cof` of `m` is `m` with every prime
  below `L` divided out (`rem`). If it is `> 1`, `m` gets `minFac` of it, a prime `≥ L`; two
  numbers of a window are less than `L` apart, so such a prime divides at most one of them.
* If the cofactor is `1` (`m` is `L`-smooth), `m` gets `wit m L`: an entry of the exception
  list `exc` if there is one, else the largest prime below `L` dividing `m`. The checker tests
  that it is a listed prime below `L` dividing `m`, and that no later `L`-smooth `m'` of the
  window gets the same prime.

The prime lists are not trusted: `isP` tests `sp`, and `pd_complete` checks that every
`p < 1024` is in `pd` or has a divisor in `pd`.
-/

namespace ErdosSwarm.Erdos375Check

open Nat

/-- The statement of `Erdos375Prop` for one `n`. -/
def Good (n : ℕ) : Prop := ∀ k, (∀ i < k, ¬ (n + i + 1).Prime) →
    ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n + i + 1

/- ### Kernel-friendly list and range tests -/

/-- `memB a l`: `a ∈ l`. -/
noncomputable def memB (a : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => Nat.beq a b || ih) l

theorem mem_of_memB {a : ℕ} {l : List ℕ} (h : memB a l = true) : a ∈ l := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons b t ih =>
    change (Nat.beq a b || memB a t) = true at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [Nat.beq_eq] at h
      exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- `allR f a c`: `f j` for every `a ≤ j < a + c`. -/
noncomputable def allR (f : ℕ → Bool) (a c : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih a => f a && ih (a + 1)) c a

theorem allR_sound (f : ℕ → Bool) : ∀ c a, allR f a c = true → ∀ j, a ≤ j → j < a + c →
    f j = true := by
  intro c
  induction c with
  | zero => intro a _ j h1 h2; omega
  | succ c ih =>
    intro a h j h1 h2
    change (f a && allR f (a + 1) c) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (a + 1) h.2 j hlt (by omega)

/- ### Primality by trial division -/

/-- The primes below `1024` (not trusted: see `pd_complete`). -/
def pd : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

/-- `anyDiv p l`: some `d ∈ l` with `2 ≤ d < p` divides `p`. -/
noncomputable def anyDiv (p : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun d _ ih => (Nat.ble 2 d && Nat.blt d p && Nat.beq (p % d) 0) || ih) l

theorem anyDiv_sound {p : ℕ} {l : List ℕ} (h : anyDiv p l = true) :
    ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ p := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons d t ih =>
    change ((Nat.ble 2 d && Nat.blt d p && Nat.beq (p % d) 0) || anyDiv p t) = true at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
      exact ⟨d, h.1.1, h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
    · exact ih h

theorem pd_check :
    allR (fun p => memB p pd || Nat.blt p 2 || anyDiv p pd) 0 1024 = true := by
  decide +kernel

theorem pd_complete {p : ℕ} (hp : p.Prime) (h : p < 1024) : p ∈ pd := by
  have := allR_sound _ 1024 0 pd_check p (Nat.zero_le _) (by omega)
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
    · exact mem_of_memB h2
    · rw [Nat.blt_eq] at h2
      exact absurd hp.two_le (by omega)
  · obtain ⟨d, hd2, hdp, hdvd⟩ := anyDiv_sound h1
    rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3 <;> omega

/-- `nd n l`: no `d ∈ l` with `d * d ≤ n` divides `n`; stops at the first `d` with
`n < d * d` (sound since `l` is increasing). -/
noncomputable def nd (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun d _ ih => Nat.blt n (d * d) || (!Nat.beq (n % d) 0 && ih)) l

theorem nd_sound {n : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → nd n l = true →
    ∀ d ∈ l, d * d ≤ n → ¬ d ∣ n := by
  intro l
  induction l with
  | nil => intro _ _ d hd; exact absurd hd List.not_mem_nil
  | cons e t ih =>
    intro hs h d hd hdn hdvd
    rw [List.pairwise_cons] at hs
    change (Nat.blt n (e * e) || (!Nat.beq (n % e) 0 && nd n t)) = true at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [Nat.blt_eq] at h
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · have := hs.1 d hd
        have : e * e < d * d := Nat.mul_self_lt_mul_self this
        omega
    · rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.ne_of_beq_eq_false h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih hs.2 h.2 d hd hdn hdvd

theorem pd_sorted : pd.Pairwise (· < ·) := by
  decide +kernel

/-- `isP n`: `2 ≤ n < 1024²` and no prime `d ∈ pd` with `d² ≤ n` divides `n`. -/
noncomputable def isP (n : ℕ) : Bool := Nat.ble 2 n && Nat.blt n 1048576 && nd n pd

theorem prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  by_contra hnp
  have hmp : (minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq : minFac n * minFac n ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [pow_two] at this
  have hlt' : minFac n < 1024 := by
    by_contra hge
    have : 1024 * 1024 ≤ minFac n * minFac n := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact nd_sound pd_sorted hnd _ (pd_complete hmp hlt') hsq (Nat.minFac_dvd n)

/- ### Dividing out the small primes -/

/-- The primes below `128`. -/
def sp : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127]

theorem sp_check :
    (sp.all fun p => isP p) = true ∧ (pd.all fun p => Nat.ble 128 p || memB p sp) = true := by
  decide +kernel

theorem sp_prime {p : ℕ} (h : p ∈ sp) : p.Prime :=
  prime_of_isP (List.all_eq_true.1 sp_check.1 p h)

theorem sp_complete {p : ℕ} (hp : p.Prime) (h : p < 128) : p ∈ sp := by
  have := List.all_eq_true.1 sp_check.2 p (pd_complete hp (by omega))
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · rw [Nat.ble_eq] at h1; omega
  · exact mem_of_memB h1

/-- `rem p k m`: divide `p` out of `m` while it divides (fuel `k`). -/
noncomputable def rem (p : ℕ) : ℕ → ℕ → ℕ := fun k =>
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => m)
    (fun _ ih m => Bool.rec m (ih (m / p)) (Nat.beq (m % p) 0)) k

theorem rem_succ (p k m : ℕ) :
    rem p (k + 1) m = if m % p = 0 then rem p k (m / p) else m := by
  show Bool.rec (motive := fun _ => ℕ) m (rem p k (m / p)) (Nat.beq (m % p) 0) = _
  cases h : Nat.beq (m % p) 0
  · have h' := Nat.ne_of_beq_eq_false h; simp [h']
  · rw [Nat.beq_eq] at h; simp [h]

theorem rem_dvd (p : ℕ) : ∀ k m, rem p k m ∣ m := by
  intro k
  induction k with
  | zero => intro m; exact dvd_refl m
  | succ k ih =>
    intro m
    rw [rem_succ]
    split_ifs with h
    · exact (ih _).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl m

theorem rem_not_dvd {p : ℕ} (hp : 2 ≤ p) : ∀ k m, m ≠ 0 → m ≤ k → ¬ p ∣ rem p k m := by
  intro k
  induction k with
  | zero => intro m hm hk; omega
  | succ k ih =>
    intro m hm hk
    rw [rem_succ]
    split_ifs with h
    · have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero h
      have h1 : m / p ≠ 0 := by
        intro h0
        rw [Nat.div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · omega
        · exact hm (Nat.eq_zero_of_dvd_of_lt hpm h0)
      have h2 : m / p < m := Nat.div_lt_self (by omega) (by omega)
      exact ih _ h1 (by omega)
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

/-- `cof l m`: `m` with every `p ∈ l` divided out. -/
noncomputable def cof (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun m => m) (fun p _ ih m => ih (rem p m m)) l

theorem cof_dvd : ∀ (l : List ℕ) m, cof l m ∣ m := by
  intro l
  induction l with
  | nil => intro m; exact dvd_refl m
  | cons p t ih => intro m; exact (ih _).trans (rem_dvd p m m)

theorem cof_ne_zero (l : List ℕ) {m : ℕ} (hm : m ≠ 0) : cof l m ≠ 0 := by
  intro h
  have := cof_dvd l m
  rw [h, zero_dvd_iff] at this
  exact hm this

theorem cof_not_dvd : ∀ (l : List ℕ), (∀ p ∈ l, 2 ≤ p) → ∀ m, m ≠ 0 → ∀ p ∈ l,
    ¬ p ∣ cof l m := by
  intro l
  induction l with
  | nil => intro _ m _ p hp; exact absurd hp List.not_mem_nil
  | cons e t ih =>
    intro h2 m hm p hp hdvd
    have hrem : rem e m m ≠ 0 := by
      intro h0
      have := rem_dvd e m m
      rw [h0, zero_dvd_iff] at this
      exact hm this
    rcases List.mem_cons.1 hp with rfl | hp
    · exact rem_not_dvd (h2 p List.mem_cons_self) m m hm le_rfl
        (hdvd.trans (cof_dvd t _))
    · exact ih (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) _ hrem p hp hdvd

/-- The primes below `L` (for `L ≤ 128`). -/
noncomputable def fl (L : ℕ) : List ℕ := sp.filter fun p => Nat.blt p L

theorem two_le_of_mem_fl {L p : ℕ} (h : p ∈ fl L) : 2 ≤ p :=
  (sp_prime (List.mem_filter.1 h).1).two_le

/-- If the cofactor is not `1`, its least prime factor is a prime `≥ L` dividing `m`. -/
theorem big {L m : ℕ} (hL : L ≤ 128) (hm : m ≠ 0) (h : cof (fl L) m ≠ 1) :
    (minFac (cof (fl L) m)).Prime ∧ minFac (cof (fl L) m) ∣ m ∧ L ≤ minFac (cof (fl L) m) := by
  have hp := Nat.minFac_prime h
  refine ⟨hp, (Nat.minFac_dvd _).trans (cof_dvd _ m), ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : minFac (cof (fl L) m) ∈ fl L :=
    List.mem_filter.2 ⟨sp_complete hp (by omega), by simpa using hlt⟩
  exact cof_not_dvd (fl L) (fun _ => two_le_of_mem_fl) m hm _ hmem (Nat.minFac_dvd _)

/- ### The witness for `L`-smooth numbers -/

/-- Exceptions to the default witness, found by a matching (see the experiment folder). -/
def exc : List (ℕ × ℕ) :=
  [(24, 2), (120, 2), (144, 2), (147, 3), (525, 3), (539, 7), (2184, 2), (2992, 2), (3159, 3),
   (3249, 3), (3744, 2), (3757, 13), (4199, 13), (4851, 3), (5733, 3), (6517, 7), (11774, 2),
   (15717, 3), (16800, 2), (19652, 2), (20475, 3), (25289, 11), (28899, 3), (30625, 5),
   (31213, 7), (31465, 5), (33275, 5), (34122, 2), (41327, 11), (43384, 2), (44616, 2),
   (50255, 5), (60858, 2), (61250, 2), (61750, 2), (62271, 3), (79800, 2), (86528, 2), (93366, 2)]

/-- The value listed for `m` in `l`, or `d`. -/
noncomputable def look (m d : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) d (fun e _ ih => Bool.rec ih e.2 (Nat.beq e.1 m)) l

/-- The last (largest) `p ∈ l` dividing `m`, or `0`. -/
noncomputable def dflt (m : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ ih => Bool.rec ih (Bool.rec 0 p (Nat.beq (m % p) 0)) (Nat.beq ih 0)) l

/-- The witness of an `L`-smooth `m`. -/
noncomputable def wit (m L : ℕ) : ℕ := look m (dflt m (fl L)) exc

/-- `smooth L m`: the cofactor is `1`. -/
noncomputable def smooth (L m : ℕ) : Bool := Nat.beq (cof (fl L) m) 1

/-- The test for one `m` of the window `(q, q + L)`. -/
noncomputable def okm (q L m : ℕ) : Bool :=
  !smooth L m ||
    (Nat.blt (wit m L) L && memB (wit m L) sp && Nat.beq (m % wit m L) 0 &&
      allR (fun m' => !smooth L m' || !Nat.beq (wit m' L) (wit m L)) (m + 1) (q + L - (m + 1)))

/-- The window test. -/
noncomputable def wchk (q L : ℕ) : Bool := Nat.ble L 128 && allR (okm q L) (q + 1) (L - 1)

/-- The prime assigned to `m` in a window of length `L`. -/
noncomputable def F (L m : ℕ) : ℕ :=
  if cof (fl L) m = 1 then wit m L else minFac (cof (fl L) m)

theorem okm_small {q L m : ℕ} (h : okm q L m = true) (hs : cof (fl L) m = 1) :
    (F L m).Prime ∧ F L m ∣ m ∧ F L m < L ∧
      ∀ m', m < m' → m' < q + L → cof (fl L) m' = 1 → wit m' L ≠ wit m L := by
  have hs' : smooth L m = true := by simp [smooth, hs]
  simp only [okm, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨hlt, hmem⟩, hdvd⟩, hall⟩ := h
  simp only [F, hs, if_true]
  refine ⟨sp_prime (mem_of_memB hmem), Nat.dvd_of_mod_eq_zero hdvd, hlt, ?_⟩
  intro m' h1 h2 hs2 heq
  have := allR_sound _ _ _ hall m' (by omega) (by omega)
  simp [smooth, hs2, heq] at this

theorem window {q L : ℕ} (hw : wchk q L = true) (hp : (q + L).Prime) :
    ∀ n, q ≤ n → n < q + L → Good n := by
  intro n hqn hnL k hk
  simp only [wchk, Bool.and_eq_true, Nat.ble_eq] at hw
  obtain ⟨hL, hall⟩ := hw
  have hkb : n + k < q + L := by
    by_contra hge
    exact hk (q + L - n - 1) (by omega) (by rwa [show n + (q + L - n - 1) + 1 = q + L by omega])
  have hok : ∀ i : Fin k, okm q L (n + i + 1) = true := fun i =>
    allR_sound _ _ _ hall _ (by omega) (by omega)
  have hm0 : ∀ i : Fin k, n + i + 1 ≠ 0 := fun i => by omega
  have hP : ∀ i : Fin k, (F L (n + i + 1)).Prime ∧ F L (n + i + 1) ∣ n + i + 1 := by
    intro i
    by_cases hs : cof (fl L) (n + i + 1) = 1
    · obtain ⟨a, b, -, -⟩ := okm_small (hok i) hs
      exact ⟨a, b⟩
    · obtain ⟨a, b, -⟩ := big hL (hm0 i) hs
      simp only [F, hs, if_false]
      exact ⟨a, b⟩
  refine ⟨fun i => F L (n + i + 1), ?_, hP⟩
  -- injectivity
  have key : ∀ i j : Fin k, (i : ℕ) < j → F L (n + i + 1) ≠ F L (n + j + 1) := by
    intro i j hij heq
    by_cases hi : cof (fl L) (n + i + 1) = 1 <;> by_cases hj : cof (fl L) (n + j + 1) = 1
    · obtain ⟨-, -, -, h⟩ := okm_small (hok i) hi
      simp only [F, hi, hj, if_true] at heq
      exact h (n + j + 1) (by omega) (by omega) hj heq.symm
    · obtain ⟨-, -, h1, -⟩ := okm_small (hok i) hi
      obtain ⟨-, -, h2⟩ := big hL (hm0 j) hj
      simp only [F, hi, hj, if_true, if_false] at heq h1
      omega
    · obtain ⟨-, -, h1, -⟩ := okm_small (hok j) hj
      obtain ⟨-, -, h2⟩ := big hL (hm0 i) hi
      simp only [F, hi, hj, if_true, if_false] at heq h1
      omega
    · obtain ⟨-, d1, h1⟩ := big hL (hm0 i) hi
      obtain ⟨-, d2, -⟩ := big hL (hm0 j) hj
      simp only [F, hi, hj, if_false] at heq d1 d2 h1
      rw [heq] at d1 h1
      have hd := Nat.dvd_sub d2 d1
      have := Nat.le_of_dvd (by omega) hd
      omega
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

/- ### The scan -/

/-- The first `m' ≥ m` passing `isP` (fuel `k`). -/
noncomputable def np (m k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun m => m)
    (fun _ ih m => Bool.rec (ih (m + 1)) m (isP m)) k m

/-- One step: the window `(q, q')` passes and the scan goes on from `q'`. -/
noncomputable def step (q q' : ℕ) (rest : ℕ → Bool) : Bool :=
  isP q' && Nat.blt q q' && wchk q (q' - q) && rest q'

/-- `scan T k q`: every `n` with `q ≤ n < T` is covered (fuel `k`). -/
noncomputable def scan (T : ℕ) : ℕ → ℕ → Bool := fun k =>
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => Bool.rec (step q (np (q + 1) 128) ih) true (Nat.ble T q)) k

theorem scan_sound (T : ℕ) : ∀ k q, scan T k q = true → ∀ n, q ≤ n → n < T →
    Good n := by
  intro k
  induction k with
  | zero => intro q h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro q h n hqn hnT
    change Bool.rec (motive := fun _ => Bool) (step q (np (q + 1) 128) (scan T k))
      true (Nat.ble T q) = true at h
    cases hb : Nat.ble T q
    · rw [hb] at h
      simp only [step, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨hp, hlt⟩, hw⟩, hrest⟩ := h
      set q' := np (q + 1) 128
      by_cases hn : n < q'
      · have hp' := prime_of_isP hp
        rw [show q' = q + (q' - q) by omega] at hp'
        exact window hw hp' n hqn (by omega)
      · exact ih q' hrest n (by omega) hnT
    · rw [Nat.ble_eq] at hb
      omega

end ErdosSwarm.Erdos375Check
