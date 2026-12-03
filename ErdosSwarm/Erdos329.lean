import FormalConjectures.ErdosProblems.«329»

/-!
# Erdős Problem 329: a Sidon set with positive `√N`-density

Blocks of the Erdős–Turán Sidon set `{2pk + (k² mod p) : k < p}` (for an odd prime `p`), shifted far
apart, give an infinite Sidon set `A` with `|A ∩ [1, N]| ≥ √N / 2` for infinitely many `N`.
A Sidon set also has `|A ∩ [1, N]|² ≤ 4N`, so the `limsup` is of a bounded sequence.
-/

open Filter

namespace ErdosSwarm.Erdos329

/-- Erdős–Turán: `k ↦ 2pk + (k² mod p)` is Sidon on `[0, p)` for an odd prime `p`. -/
theorem et_sidon {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {i j k l : ℕ}
    (hi : i < p) (_hj : j < p) (hk : k < p) (hl : l < p)
    (h : 2 * p * i + i ^ 2 % p + (2 * p * j + j ^ 2 % p) =
      2 * p * k + k ^ 2 % p + (2 * p * l + l ^ 2 % p)) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  have r1 := Nat.mod_lt (i ^ 2) hp0
  have r2 := Nat.mod_lt (j ^ 2) hp0
  have r3 := Nat.mod_lt (k ^ 2) hp0
  have r4 := Nat.mod_lt (l ^ 2) hp0
  have hs : i + j = k + l := by
    have e1 : (2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p)) / (2 * p) = i + j := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega)]; simp
    have e2 : (2 * p * (k + l) + (k ^ 2 % p + l ^ 2 % p)) / (2 * p) = k + l := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega)]; simp
    rw [← e1, ← e2]; congr 1; rw [Nat.mul_add, Nat.mul_add]; omega
  have hq : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    rw [Nat.mul_comm] at h; nlinarith
  have hsZ : ((i : ZMod p) + j) = k + l := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have hqZ : ((i : ZMod p) ^ 2 + j ^ 2) = k ^ 2 + l ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hq
    push_cast [ZMod.natCast_mod] at this
    exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have key : (2 : ZMod p) * (((i : ZMod p) - k) * ((i : ZMod p) - l)) = 0 := by
    linear_combination hqZ - (j + k + l - i) * hsZ
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 h2
  rcases mul_eq_zero.mp h0 with h0 | h0
  · have : (i : ZMod p) = k := sub_eq_zero.mp h0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at this
    left; omega
  · have : (i : ZMod p) = l := sub_eq_zero.mp h0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl] at this
    right; omega


/-- Gluing a Sidon set `B` living in `[L, U)`, with gaps `≥ t`, above a Sidon set `S ⊆ [0, t)`. -/
theorem sidon_union {S B : Set ℕ} {t L U : ℕ} (hS : IsSidon S) (hB : IsSidon B)
    (hSt : ∀ s ∈ S, s < t) (hBL : ∀ b ∈ B, L ≤ b) (hBU : ∀ b ∈ B, b < U)
    (hL : 2 * t ≤ L) (hLU : U + t ≤ 2 * L)
    (hgap : ∀ x ∈ B, ∀ y ∈ B, x = y ∨ x + t ≤ y ∨ y + t ≤ x) : IsSidon (S ∪ B) := by
  intro a ha b hb c hc d hd h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases hd with hd | hd
  all_goals first
    | (have := hS a ha b hb c hc d hd h; omega)
    | (have := hB a ha b hb c hc d hd h; omega)
    | skip
  all_goals
    try have := hSt a ha
    try have := hSt b hb
    try have := hSt c hc
    try have := hSt d hd
    try have := hBL a ha
    try have := hBL b hb
    try have := hBL c hc
    try have := hBL d hd
    try have := hBU a ha
    try have := hBU b hb
    try have := hBU c hc
    try have := hBU d hd
    try have := hgap a ha b hb
    try have := hgap a ha d hd
    try have := hgap c hc b hb
    try have := hgap c hc d hd
    omega

/- ### The construction -/

/-- A prime `≥ m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := Classical.choose (Nat.exists_infinite_primes m)

theorem nextPrime_spec (m : ℕ) : m ≤ nextPrime m ∧ (nextPrime m).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes m)

/-- The prime used for the block placed above `[0, t)`. -/
noncomputable def P (t : ℕ) : ℕ := nextPrime (t + 3)

theorem P_ge (t : ℕ) : t + 3 ≤ P t := (nextPrime_spec _).1

theorem P_prime (t : ℕ) : (P t).Prime := (nextPrime_spec _).2

/-- The Erdős–Turán element `2pk + (k² mod p)`. -/
def et (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

theorem et_add_le {p k k' : ℕ} (hp : 0 < p) (hk : k < k') : et p k + p ≤ et p k' := by
  unfold et
  have := Nat.mod_lt (k ^ 2) hp
  have : 2 * p * (k + 1) ≤ 2 * p * k' := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add] at this
  omega

theorem et_lt {p k : ℕ} (hp : 0 < p) (hk : k < p) : et p k < 2 * p * p := by
  unfold et
  have := Nat.mod_lt (k ^ 2) hp
  have : 2 * p * (k + 1) ≤ 2 * p * p := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add] at this
  omega

theorem et_strictMono {p : ℕ} (hp : 0 < p) : StrictMono (et p) :=
  fun _ _ h => by have := et_add_le hp h; omega

/-- The shift of the block placed above `[0, t)`. -/
noncomputable def shift (t : ℕ) : ℕ := 2 * P t * P t + 2 * t

/-- The block placed above `[0, t)`: a shifted Erdős–Turán set. -/
noncomputable def block (t : ℕ) : Finset ℕ :=
  (Finset.range (P t)).image (fun k => shift t + et (P t) k)

theorem card_block (t : ℕ) : (block t).card = P t := by
  rw [block, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  exact (et_strictMono (P_prime t).pos).injective (by simpa using h)

theorem block_bounds {t x : ℕ} (hx : x ∈ block t) :
    shift t ≤ x ∧ x < 4 * P t * P t + 2 * t := by
  simp only [block, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have := et_lt (P_prime t).pos hk
  unfold shift
  constructor
  · omega
  · have : 4 * P t * P t = 2 * P t * P t + 2 * P t * P t := by ring
    omega

theorem block_gap {t x y : ℕ} (hx : x ∈ block t) (hy : y ∈ block t) :
    x = y ∨ x + t ≤ y ∨ y + t ≤ x := by
  simp only [block, Finset.mem_image, Finset.mem_range] at hx hy
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', rfl⟩ := hy
  have hp := P_ge t
  have hp0 := (P_prime t).pos
  rcases lt_trichotomy k k' with h | rfl | h
  · have := et_add_le hp0 h; omega
  · omega
  · have := et_add_le hp0 h; omega

theorem block_sidon (t : ℕ) : IsSidon (block t : Set ℕ) := by
  have hp := P_ge t
  intro a ha b hb c hc d hd h
  simp only [block, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at ha hb hc hd
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨l, hl, rfl⟩ := hd
  have := et_sidon (P_prime t) (by omega) hi hk hj hl (by unfold et at h; omega)
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simp
  · right; simp

/-- Upper ends of the stages. -/
noncomputable def T : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * P (T n) * P (T n) + 2 * T n

/-- The first `n` blocks. -/
noncomputable def stage : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => stage n ∪ (block (T n) : Set ℕ)

theorem T_succ (n : ℕ) : T (n + 1) = 4 * P (T n) * P (T n) + 2 * T n := rfl

theorem T_le_succ (n : ℕ) : T n + 1 ≤ T (n + 1) := by
  rw [T_succ]; have := P_ge (T n); nlinarith

theorem le_T (n : ℕ) : n ≤ T n := by
  induction n with
  | zero => simp [T]
  | succ n ih => have := T_le_succ n; omega

theorem stage_lt : ∀ n, ∀ x ∈ stage n, x < T n
  | 0, x, hx => by simp [stage] at hx
  | n + 1, x, hx => by
    rcases hx with hx | hx
    · have := stage_lt n x hx; have := T_le_succ n; omega
    · rw [T_succ]; exact (block_bounds hx).2

theorem stage_sidon : ∀ n, IsSidon (stage n)
  | 0 => by intro a ha; simp [stage] at ha
  | n + 1 => by
    have hp := P_ge (T n)
    refine sidon_union (t := T n) (L := shift (T n)) (U := T (n + 1)) (stage_sidon n)
      (block_sidon _) (stage_lt n) (fun b hb => (block_bounds hb).1)
      (fun b hb => by rw [T_succ]; exact (block_bounds hb).2) ?_ ?_ (fun x hx y hy => block_gap hx hy)
    · unfold shift; omega
    · rw [T_succ]; unfold shift
      have : 4 * P (T n) * P (T n) = 2 * (2 * P (T n) * P (T n)) := by ring
      omega

theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage m ⊆ stage n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem block_subset_stage {m n : ℕ} (h : m < n) : (block (T m) : Set ℕ) ⊆ stage n :=
  (Set.subset_union_right (s := stage m)).trans (stage_mono h)

/-- The Sidon set: all the blocks. -/
def A : Set ℕ := {x | ∃ n, x ∈ block (T n)}

theorem A_sidon : IsSidon A := by
  intro a ⟨m1, h1⟩ b ⟨m2, h2⟩ c ⟨m3, h3⟩ d ⟨m4, h4⟩ h
  have s := stage_sidon (m1 + m2 + m3 + m4 + 1)
  exact s a (block_subset_stage (by omega) h1) b (block_subset_stage (by omega) h2)
    c (block_subset_stage (by omega) h3) d (block_subset_stage (by omega) h4) h

/- ### Densities -/

/-- A finite Sidon set in `[1, N]` has at most `2√N` elements: `(a, b) ↦ a + b` is at most
two-to-one on `F × F` and lands in `[2, 2N]`. -/
theorem sidon_card_sq {F : Finset ℕ} {N : ℕ} (hF : IsSidon (F : Set ℕ))
    (hFN : ∀ x ∈ F, x ∈ Finset.Icc 1 N) : F.card * F.card ≤ 2 * (2 * N) := by
  classical
  have h1 : (F ×ˢ F).card ≤ 2 * ((F ×ˢ F).image (fun x => x.1 + x.2)).card := by
    apply Finset.card_le_mul_card_image
    intro c hc
    obtain ⟨⟨a0, b0⟩, h0, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at h0
    calc _ ≤ ({(a0, b0), (b0, a0)} : Finset (ℕ × ℕ)).card := by
          apply Finset.card_le_card
          intro ⟨a, b⟩ hx
          simp only [Finset.mem_filter, Finset.mem_product] at hx
          obtain ⟨⟨ha, hb⟩, he⟩ := hx
          rcases hF a ha a0 h0.1 b hb b0 h0.2 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      _ ≤ 2 := Finset.card_le_two
  have h2 : ((F ×ˢ F).image (fun x => x.1 + x.2)) ⊆ Finset.Icc 2 (2 * N) := by
    intro c hc
    obtain ⟨⟨a, b⟩, h0, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at h0
    have := hFN a h0.1; have := hFN b h0.2
    simp only [Finset.mem_Icc] at *; omega
  have h3 := Finset.card_le_card h2
  rw [Nat.card_Icc] at h3
  rw [Finset.card_product] at h1
  omega

theorem sidon_density_le {B : Set ℕ} (hB : IsSidon B) (N : ℕ) :
    _root_.Erdos329.sqrtPartialDensity B N ≤ 2 := by
  classical
  unfold _root_.Erdos329.sqrtPartialDensity
  set F := (Finset.Icc 1 N).filter (· ∈ B)
  have hF : B ∩ Set.Icc 1 N = (F : Set ℕ) := by
    ext x
    simp only [F, Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hF, Set.ncard_coe_finset]
  have hsq := sidon_card_sq (F := F) (N := N) (Set.IsSidon.subset hB (by intro x; simp [F]))
    (fun x hx => (Finset.mem_filter.mp hx).1)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [div_le_iff₀ hs]
  have hk : (F.card : ℝ) * F.card ≤ 4 * N := by exact_mod_cast (by omega : F.card * F.card ≤ 4 * N)
  have h4 : (2 * Real.sqrt N) * (2 * Real.sqrt N) = 4 * N := by
    rw [show (2 * Real.sqrt N) * (2 * Real.sqrt N) = 4 * (Real.sqrt N * Real.sqrt N) by ring,
      Real.mul_self_sqrt (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) F.card]

private theorem block_subset_A_inter_Icc (n : ℕ) :
    (block (T n) : Set ℕ) ⊆ A ∩ Set.Icc 1 (T (n + 1)) := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := block_bounds hx
  have hp := (P_prime (T n)).pos
  have hshift : 0 < shift (T n) := by unfold shift; positivity
  exact ⟨⟨n, hx⟩, hshift.trans_le hlo, (T_succ n).symm ▸ hhi.le⟩

theorem A_density_ge (n : ℕ) : 1 / 3 ≤ _root_.Erdos329.sqrtPartialDensity A (T (n + 1)) := by
  unfold _root_.Erdos329.sqrtPartialDensity
  set p := P (T n)
  have hp := P_ge (T n)
  have hc : (p : ℝ) ≤ (A ∩ Set.Icc 1 (T (n + 1))).ncard := by
    have := Set.ncard_le_ncard (block_subset_A_inter_Icc n)
      ((Set.finite_Icc _ _).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset, card_block] at this
    exact_mod_cast this
  have hN : (T (n + 1) : ℝ) ≤ (3 * p) * (3 * p) := by
    rw [T_succ]; push_cast
    have : (T n : ℝ) + 3 ≤ p := by exact_mod_cast hp
    nlinarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hs : Real.sqrt (T (n + 1)) ≤ 3 * p := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 < Real.sqrt (T (n + 1)) := Real.sqrt_pos.mpr (by
    have := T_le_succ n; exact_mod_cast (by omega : 0 < T (n + 1)))
  rw [le_div_iff₀ hs0]
  nlinarith

/-- At each block endpoint after the first, one earlier point and the entire
new block give Erdős' one-half lower bound for the square-root density. -/
theorem half_le_A_density (n : ℕ) (hn : 1 ≤ n) :
    1 / 2 ≤ _root_.Erdos329.sqrtPartialDensity A (T (n + 1)) := by
  obtain ⟨x, hx⟩ : (block (T 0)).Nonempty := by
    rw [← Finset.card_pos, card_block]
    exact (P_prime _).pos
  have hxold := stage_lt n x (block_subset_stage hn hx)
  have hxout : x ∉ block (T n) := by
    intro h
    have hlo := (block_bounds h).1
    unfold shift at hlo
    omega
  have hsub : (↑(insert x (block (T n))) : Set ℕ) ⊆ A ∩ Set.Icc 1 (T (n + 1)) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have hxfirst := block_subset_A_inter_Icc 0 hx
      exact ⟨hxfirst.1, hxfirst.2.1, hxold.le.trans (by have := T_le_succ n; omega)⟩
    · exact block_subset_A_inter_Icc n hy
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hxout, card_block] at hcard
  have hc : (P (T n) : ℝ) + 1 ≤ (A ∩ Set.Icc 1 (T (n + 1))).ncard := by
    exact_mod_cast hcard
  have hsqrt : Real.sqrt (T (n + 1)) ≤ 2 * ((P (T n) : ℝ) + 1) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [T_succ]
    push_cast
    have hp : (T n : ℝ) + 3 ≤ P (T n) := by exact_mod_cast P_ge (T n)
    nlinarith
  have hpos : (0 : ℝ) < T (n + 1) := by
    exact_mod_cast (Nat.zero_lt_of_lt (T_le_succ n))
  rw [_root_.Erdos329.sqrtPartialDensity, le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  linarith

/-- The Erdős–Turán block construction attains upper square-root density at least one half. -/
theorem half_le_A_sidonUpperDensity : 1 / 2 ≤ _root_.Erdos329.sidonUpperDensity A := by
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (a := 2)
    (Eventually.of_forall (sidon_density_le A_sidon)))
  rw [frequently_atTop]
  intro m
  exact ⟨T (m + 1 + 1), (le_T _).trans' (by omega), half_le_A_density (m + 1) (by omega)⟩

theorem exists_sidon_pos_density :
    ∃ (A : Set ℕ), IsSidon A ∧ 0 < _root_.Erdos329.sidonUpperDensity A :=
  ⟨A, A_sidon, lt_of_lt_of_le (by norm_num) half_le_A_sidonUpperDensity⟩

end ErdosSwarm.Erdos329
