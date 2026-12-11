import FormalConjectures.ErdosProblems.«947»

/-!
# Erdős Problem 947: no exact covering system with distinct moduli (Mirsky–Newman)

A finite family of congruence classes `aᵢ (mod nᵢ)` with distinct moduli `nᵢ ≥ 2` cannot cover
every integer exactly once.

Proof (Mirsky–Newman, with roots of unity). Let `N = ∏ nᵢ`, let `m = n_k` be the largest
modulus and `ζ` a primitive `m`-th root of unity. Exactness makes `(i, j) ↦ aᵢ + nᵢ j`
(`0 ≤ aᵢ < nᵢ`, `j < N / nᵢ`) a bijection onto `[0, N)`, so
`0 = ∑_{x < N} ζ^x = ∑ᵢ ζ^{aᵢ} ∑_{j < N/nᵢ} (ζ^{nᵢ})^j`.
For `i ≠ k` we have `0 < nᵢ < m`, so `ζ^{nᵢ} ≠ 1` while `(ζ^{nᵢ})^{N/nᵢ} = ζ^N = 1`, and the
inner geometric sum vanishes. The term `i = k` is `ζ^{a_k} · N/m ≠ 0`: a contradiction.

* `geom_sum_eq_zero_of_pow_eq_one`: `∑_{j < L} q^j = 0` when `q ≠ 1` and `q^L = 1`.
* `sum_range_eq_sum_sigma`: the bijection `(i, j) ↦ aᵢ + nᵢ j` onto `[0, N)` as a sum identity.
* `no_exact_cover`: the statement for residues `aᵢ < nᵢ` of natural numbers.
* `mem_coset_iff`: membership in a coset of an FC covering system of `ℤ` as a divisibility.
* `erdos_947`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos947

open Finset

/-- A geometric sum of a root of unity `q ≠ 1` over a full period `L` (`q ^ L = 1`) vanishes. -/
theorem geom_sum_eq_zero_of_pow_eq_one {q : ℂ} (hq : q ≠ 1) {L : ℕ} (hL : q ^ L = 1) :
    ∑ j ∈ range L, q ^ j = 0 := by
  rw [geom_sum_eq hq, hL, sub_self, zero_div]

/-- If every `x : ℕ` lies in exactly one class `x % nᵢ = aᵢ` (with `aᵢ < nᵢ`) and every `nᵢ`
divides `N`, then `(i, j) ↦ aᵢ + nᵢ j` is a bijection from `{(i, j) | j < N / nᵢ}` onto
`[0, N)`. Stated as a sum identity, for any `f`. -/
theorem sum_range_eq_sum_sigma {ι : Type*} [Fintype ι] (n a : ι → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < n i) (ha : ∀ i, a i < n i) (hdvd : ∀ i, n i ∣ N)
    (hcov : ∀ x : ℕ, ∃ i, x % n i = a i)
    (hdisj : ∀ x : ℕ, ∀ i i', x % n i = a i → x % n i' = a i' → i = i')
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ p ∈ univ.sigma (fun i => range (N / n i)), f (a p.1 + n p.1 * p.2) =
      ∑ x ∈ range N, f x := by
  have hmod : ∀ i j, (a i + n i * j) % n i = a i := fun i j => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i)]
  refine Finset.sum_bij (fun p _ => a p.1 + n p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_univ, mem_range, true_and] at hp ⊢
    have h1 : j + 1 ≤ N / n i := hp
    have h2 : n i * (j + 1) ≤ n i * (N / n i) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_div_cancel' (hdvd i)] at h2
    have := ha i
    nlinarith
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only at h
    have hii : i = i' := hdisj _ i i' (hmod i j) (h ▸ hmod i' j')
    subst hii
    have : n i * j = n i * j' := by omega
    have hjj : j = j' := Nat.eq_of_mul_eq_mul_left (hpos i) this
    subst hjj
    rfl
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨⟨i, x / n i⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, mem_range, true_and]
      exact Nat.div_lt_div_of_lt_of_dvd (hdvd i) (mem_range.mp hx)
    · simp only
      rw [← hi]
      exact Nat.mod_add_div x (n i)
  · intro p _
    rfl

/-- **Mirsky–Newman, in residues.** There are no finitely many classes `x % nᵢ = aᵢ`
(`aᵢ < nᵢ`) with distinct moduli `nᵢ ≥ 2` such that every natural number lies in exactly one
of them. -/
theorem no_exact_cover {ι : Type*} [Fintype ι] (n a : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hinj : Function.Injective n) (ha : ∀ i, a i < n i)
    (hcov : ∀ x : ℕ, ∃ i, x % n i = a i)
    (hdisj : ∀ x : ℕ, ∀ i i', x % n i = a i → x % n i' = a i' → i = i') : False := by
  have hpos : ∀ i, 0 < n i := fun i => by have := hn i; omega
  have : Nonempty ι := ⟨(hcov 0).choose⟩
  obtain ⟨k, hk⟩ := Finite.exists_max n
  set m := n k with hm
  set N := ∏ i, n i with hN
  have hdvd : ∀ i, n i ∣ N := fun i => Finset.dvd_prod_of_mem n (mem_univ i)
  have hNpos : 0 < N := Finset.prod_pos fun i _ => hpos i
  have hm2 : 2 ≤ m := hn k
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m) with hζdef
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one_iff_dvd N |>.mpr (hdvd k)
  -- The left side `∑_{x < N} ζ^x` vanishes.
  have hleft : ∑ x ∈ range N, ζ ^ x = 0 :=
    geom_sum_eq_zero_of_pow_eq_one (hζ.ne_one (by omega)) hζN
  -- The right side is `ζ^{a_k} · N/m`.
  have hinner : ∀ i, i ≠ k → ∑ j ∈ range (N / n i), (ζ ^ n i) ^ j = 0 := by
    intro i hik
    apply geom_sum_eq_zero_of_pow_eq_one
    · intro h1
      have hd : m ∣ n i := (hζ.pow_eq_one_iff_dvd (n i)).mp h1
      have hlt : n i < m := lt_of_le_of_ne (hk i) (fun h => hik (hinj h))
      exact absurd (Nat.le_of_dvd (hpos i) hd) (by omega)
    · rw [← pow_mul, Nat.mul_div_cancel' (hdvd i), hζN]
  have hright : ∑ p ∈ univ.sigma (fun i => range (N / n i)), ζ ^ (a p.1 + n p.1 * p.2) =
      ζ ^ a k * ((N / m : ℕ) : ℂ) := by
    rw [Finset.sum_sigma]
    have hexp : ∀ i, ∑ j ∈ range (N / n i), ζ ^ (a i + n i * j) =
        ζ ^ a i * ∑ j ∈ range (N / n i), (ζ ^ n i) ^ j := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_mul]
    simp_rw [hexp]
    rw [Finset.sum_eq_single k (fun i _ hik => by rw [hinner i hik, mul_zero])
      (fun h => absurd (mem_univ k) h)]
    have hζm : ζ ^ m = 1 := hζ.pow_eq_one
    rw [← hm, hζm]
    simp
  have hsum := sum_range_eq_sum_sigma n a N hpos ha hdvd hcov hdisj (fun x => ζ ^ x)
  rw [hright, hleft] at hsum
  have hζ0 : ζ ^ a k ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  have hNm : ((N / m : ℕ) : ℂ) ≠ 0 := by
    have : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hNpos (hdvd k)) (by omega)
    exact_mod_cast this.ne'
  exact mul_ne_zero hζ0 hNm hsum

/-- Membership in a coset `{r} + I` of an ideal of `ℤ`, with `I = (n)`, is `n ∣ x - r`. -/
theorem mem_coset_iff (c : CoveringSystem ℤ) (i : c.ι) (x : ℤ) :
    x ∈ c.coset i ↔ ((Ideal.absNorm (c.moduli i) : ℕ) : ℤ) ∣ x - c.residue i := by
  rw [← Ideal.mem_span_singleton, Int.ideal_span_absNorm_eq_self]
  simp only [CoveringSystem.coset, Set.singleton_add, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - c.residue i, h, by ring⟩

/-- **Erdős #947** (Mirsky–Newman, Davenport–Rado). There is no exact covering system of `ℤ`
with distinct moduli, i.e. no strict covering system whose cosets are pairwise disjoint. -/
theorem erdos_947 : type_of% @_root_.Erdos947.erdos_947 := by
  rintro ⟨c, hdisj⟩
  set n : c.ι → ℕ := fun i => Ideal.absNorm (c.moduli i) with hn
  have hspan : ∀ i, c.moduli i = Ideal.span {(n i : ℤ)} := fun i =>
    (Int.ideal_span_absNorm_eq_self _).symm
  have hn0 : ∀ i, n i ≠ 0 := fun i h => c.ne_bot i (by rw [hspan i, h]; simp)
  have hn1 : ∀ i, n i ≠ 1 := fun i h => c.ne_top i (by rw [hspan i, h]; simp)
  have hn2 : ∀ i, 2 ≤ n i := fun i => by have := hn0 i; have := hn1 i; omega
  have hinj : Function.Injective n := fun i j h =>
    c.injective_moduli (by rw [hspan i, hspan j, h])
  set a : c.ι → ℕ := fun i => (c.residue i % (n i : ℤ)).toNat with ha
  have hnz : ∀ i, (0 : ℤ) < n i := fun i => by have := hn2 i; omega
  have ha_eq : ∀ i, ((a i : ℕ) : ℤ) = c.residue i % (n i : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (hnz i).ne')
  have ha_lt : ∀ i, a i < n i := fun i => by
    have h1 := ha_eq i
    have h2 := Int.emod_lt_of_pos (c.residue i) (hnz i)
    omega
  -- For `x : ℕ`, `(x : ℤ)` lies in coset `i` iff `x % nᵢ = aᵢ`.
  have hiff : ∀ (x : ℕ) i, (x : ℤ) ∈ c.coset i ↔ x % n i = a i := by
    intro x i
    rw [mem_coset_iff]
    change (n i : ℤ) ∣ (x : ℤ) - c.residue i ↔ _
    rw [← Int.modEq_iff_dvd]
    constructor
    · intro h
      have h' : c.residue i % (n i : ℤ) = (x : ℤ) % (n i : ℤ) := h
      have : ((x % n i : ℕ) : ℤ) = ((a i : ℕ) : ℤ) := by
        rw [Int.natCast_mod, ha_eq, h']
      exact_mod_cast this
    · intro h
      show c.residue i % (n i : ℤ) = (x : ℤ) % (n i : ℤ)
      rw [← ha_eq, ← h, Int.natCast_mod]
  apply @no_exact_cover c.ι c.fintypeIndex n a hn2 hinj ha_lt
  · intro x
    have hx : (x : ℤ) ∈ ⋃ i, c.coset i := by
      rw [c.toCoveringSystem.iUnion_cosets]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, (hiff x i).mp hi⟩
  · intro x i i' hi hi'
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) ((hiff x i).mpr hi) ((hiff x i').mpr hi')

end ErdosSwarm.Erdos947
