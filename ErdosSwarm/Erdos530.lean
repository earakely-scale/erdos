import ErdosSwarm.Erdos530Extract
import ErdosSwarm.Erdos530Grid
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A finite Sidon subset bound for Erdős Problem 530

The affine grid gives an explicit rounding error in the phased-map argument from
`experiments/erdos530/NOTES.md`. The October 2026 sidon-palomar report proves the
asymptotic lower coefficient `2/(3√3)` using circle phases and Singer sets.
Dohyun Park independently proved it using a prime field and Ruzsa sets.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) ·
[Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338).
Here Ruzsa's cyclic Sidon sets give the bound
`(7/32) * sqrt n - 7/32` for every finite set of `n` integers.
-/

namespace ErdosSwarm.Erdos530

open Finset

private theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    (∑ x ∈ s, ((t.filter (p x)).card : ℝ)) =
      ∑ y ∈ t, ((s.filter fun x => p x y).card : ℝ) := by
  simp_rw [Finset.natCast_card_filter]
  exact sum_comm

private theorem twice_card_increasingPairs (A : Finset ℤ) :
    2 * ((A ×ˢ A).filter fun p => p.1 < p.2).card = A.card * (A.card - 1) := by
  let L := (A ×ˢ A).filter fun p => p.1 < p.2
  let R := L.map (Equiv.prodComm ℤ ℤ).toEmbedding
  have hdisjoint : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyL, hxy⟩ := mem_map.mp (show x ∈ L.map _ from hy)
    change y.swap = x at hxy
    subst x
    have hlt : y.1 < y.2 := (mem_filter.mp hyL).2
    have hgt : y.2 < y.1 := (mem_filter.mp hx).2
    exact hlt.not_gt hgt
  have h : L ∪ R = A.offDiag := by
    ext ⟨a, b⟩
    simp only [mem_union, L, R, mem_map, mem_filter, mem_product, mem_offDiag,
      Equiv.toEmbedding_apply, Equiv.prodComm_apply]
    constructor
    · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hlt⟩, heq⟩)
      · exact ⟨ha, hb, hab.ne⟩
      · cases heq
        exact ⟨hy, hx, hlt.ne'⟩
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl⟩
  have hc := congrArg Finset.card h
  rw [card_union_of_disjoint hdisjoint, show R.card = L.card from card_map _,
    offDiag_card] at hc
  simpa [L, two_mul, Nat.mul_sub_left_distrib] using hc

/-- The finite-grid Sidon subset bound. For fixed `A` and `m`, the error tends to
zero as the prime grid size `P` increases. The grid consists of all affine maps over
`ZMod P`, and the hypothesis ensures that distinct members of `A` stay distinct there. -/
theorem exists_sidon_subset_grid {m P : ℕ} [NeZero m] [Fact P.Prime]
    (A : Finset ℤ) (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m)))
    (hA : Set.InjOn (fun a : ℤ => (a : ZMod P)) (A : Set ℤ)) :
    ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧
      (S.card : ℝ) / m * ((A.card : ℝ) / 2 - (A.card : ℝ) * (A.card - 1) / (8 * m)) -
        (S.card : ℝ) / m * ((A.card : ℝ) * m / P +
          (A.card : ℝ) * (A.card - 1) / 2 * (1 / (P : ℝ) + m / (P : ℝ)^2)) ≤ T.card := by
  classical
  let G := ZMod P × ZMod P
  let f (q : G) (a : ℤ) := q.1 * (a : ZMod P) + q.2
  let B (q : G) := A.filter fun a => gridRetained m (f q a)
  let label (q : G) (a : ℤ) := gridLabel m (f q a)
  let L := (A ×ˢ A).filter fun p => p.1 < p.2
  let D (q : G) := labelCollisions (B q) (label q)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hP : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hL : (L.card : ℝ) = (A.card : ℝ) * (A.card - 1) / 2 := by
    by_cases h : A.card = 0
    · have he := card_eq_zero.mp h
      simp [he, L]
    · have hOne : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr h
      have hc := congrArg (fun n : ℕ => (n : ℝ)) (twice_card_increasingPairs A)
      push_cast [Nat.cast_sub hOne] at hc
      linarith [show (2 : ℝ) * L.card = _ from hc]
  have hB : (A.card : ℝ) * ((P : ℝ)^2 * (1 / 2 - (m : ℝ) / P)) ≤
      ∑ q : G, ((B q).card : ℝ) := by
    rw [show (∑ q : G, ((B q).card : ℝ)) =
      ∑ a ∈ A, ((gridRetaining m (a : ZMod P)).card : ℝ) by
        unfold B
        rw [sum_card_filter_swap]
        simp only [gridRetaining, f]
        rfl]
    simpa [nsmul_eq_mul] using
      (sum_le_sum fun a (_ : a ∈ A) => gridRetaining_card_lower hm (a : ZMod P))
  have hD : (∑ q : G, ((D q).card : ℝ)) ≤
      (L.card : ℝ) * ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by
    have hfilter (q : G) : D q = L.filter (fun p : ℤ × ℤ =>
        q ∈ gridColliding m (p.1 : ZMod P) (p.2 : ZMod P)) := by
      ext p
      have hq' := @mem_gridColliding P _ m (p.1 : ZMod P) (p.2 : ZMod P) q
      simp only [D, labelCollisions, L, B, label, f, mem_filter, mem_product, hq']
      tauto
    let colliding (p : ℤ × ℤ) := gridColliding m (p.1 : ZMod P) (p.2 : ZMod P)
    calc
      _ = ∑ q : G, ((L.filter fun p => q ∈ colliding p).card : ℝ) := by
        simp_rw [hfilter]
        rfl
      _ = ∑ p ∈ L, ((colliding p).card : ℝ) := by
        rw [sum_card_filter_swap]
        simp only [filter_mem_eq_inter, univ_inter]
      _ ≤ ∑ _p ∈ L, ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by
        apply sum_le_sum
        intro p hp
        have hp' : (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 < p.2 := by
          simpa only [L, mem_filter, mem_product] using hp
        exact gridColliding_card_upper hm (fun he => hp'.2.ne (hA hp'.1.1 hp'.1.2 he))
      _ = _ := by simp [nsmul_eq_mul]
  let score (q : G) : ℝ := (B q).card - (D q).card
  obtain ⟨q, _, hq⟩ := exists_max_image univ score univ_nonempty
  have hmax : (∑ q : G, score q) ≤ (P : ℝ)^2 * score q := by
    simpa [G, ZMod.card, nsmul_eq_mul, pow_two] using sum_le_card_nsmul univ score (score q) hq
  have hscore : (A.card : ℝ) * (1 / 2 - (m : ℝ) / P) -
      (L.card : ℝ) * (m * (1 / (2 * m) + 1 / P)^2) ≤ score q := by
    apply le_of_mul_le_mul_left _ (pow_pos hP 2)
    calc
      _ = (A.card : ℝ) * ((P : ℝ)^2 * (1 / 2 - (m : ℝ) / P)) -
          (L.card : ℝ) * ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by ring
      _ ≤ (∑ q : G, ((B q).card : ℝ)) - (∑ q : G, ((D q).card : ℝ)) := sub_le_sub hB hD
      _ = ∑ q : G, score q := (sum_sub_distrib ..).symm
      _ ≤ _ := hmax
  obtain ⟨T, hTB, hTS, hT⟩ := exists_sidon_subset_of_freiman (B q) S (label q) hS
    (fun a ha b hb c hc d hd => gridLabel_freiman q.1 q.2 (mem_filter.mp ha).2
      (mem_filter.mp hb).2 (mem_filter.mp hc).2 (mem_filter.mp hd).2)
  refine ⟨T, hTB.trans (filter_subset _ _), hTS, ?_⟩
  have hsq : (m : ℝ) * (1 / (2 * m) + 1 / (P : ℝ))^2 =
      1 / (4 * m) + (1 / (P : ℝ) + m / (P : ℝ)^2) := by
    field_simp
    ring
  rw [hL, hsq] at hscore
  calc
    _ = (S.card : ℝ) / m * ((A.card : ℝ) * (1 / 2 - (m : ℝ) / P) -
          ((A.card : ℝ) * (A.card - 1) / 2) *
            (1 / (4 * m) + (1 / (P : ℝ) + m / (P : ℝ)^2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscore (by positivity)).trans hT

/-- Ruzsa's Sidon set in the cyclic group of order `p * (p - 1)`. The
representative for index `i` is `p*i + (p-1)*(g^i).val`. -/
theorem ruzsa_sidon {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) :
    let S := (Icc 1 (p - 1)).image (fun i : ℕ =>
      ((p * i + (p - 1) * (g ^ i).val : ℕ) : ZMod (p * (p - 1))))
    S.card = p - 1 ∧ IsSidon (S : Set (ZMod (p * (p - 1)))) := by
  classical
  let f (i : ℕ) : ZMod (p * (p - 1)) := (p * i + (p - 1) * (g ^ i).val : ℕ)
  let r := ZMod.castHom (dvd_mul_left (p - 1) p) (ZMod (p - 1))
  let s := ZMod.castHom (dvd_mul_right p (p - 1)) (ZMod p)
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hk : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hg0 : g ≠ 0 := by
    intro h
    simpa [h, zero_pow hk] using hg.pow_eq_one
  have hr (i : ℕ) : r (f i) = (i : ZMod (p - 1)) := by
    have h : (p : ZMod (p - 1)) = 1 := by
      calc
        (p : ZMod (p - 1)) = (((p - 1) + 1 : ℕ) : ZMod (p - 1)) :=
          congrArg (fun n : ℕ => (n : ZMod (p - 1))) (Nat.sub_add_cancel hp).symm
        _ = 1 := by simp
    simp only [f, map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, h, ZMod.natCast_self,
      one_mul, zero_mul, add_zero]
  have hs (i : ℕ) : s (f i) = -(g ^ i) := by
    have h : ((p - 1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub hp]; simp
    simp only [f, map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, h, ZMod.natCast_zmod_val, neg_one_mul]
  have hinj : Set.InjOn (fun i : ℕ => g ^ i) (Icc 1 (p - 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := mem_Icc.mp (mem_coe.mp ha)
    have hb' := mem_Icc.mp (mem_coe.mp hb)
    have hab' : g ^ (a - 1) * g = g ^ (b - 1) * g := by
      rwa [← pow_succ, ← pow_succ, Nat.sub_add_cancel ha'.1, Nat.sub_add_cancel hb'.1]
    have := hg.pow_inj (show a - 1 < p - 1 by omega) (show b - 1 < p - 1 by omega)
      (mul_right_cancel₀ hg0 hab')
    omega
  change ((Icc 1 (p - 1)).image f).card = p - 1 ∧
    IsSidon (((Icc 1 (p - 1)).image f) : Set (ZMod (p * (p - 1))))
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injOn (f := f) (s := Icc 1 (p - 1)), Nat.card_Icc, Nat.add_sub_cancel]
    intro a ha b hb hab
    apply hinj ha hb
    simpa only [hs, neg_inj] using congrArg s hab
  · intro a ha b hb c hc d hd habcd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    obtain ⟨k, hk', rfl⟩ := mem_image.mp (mem_coe.mp hc)
    obtain ⟨l, hl, rfl⟩ := mem_image.mp (mem_coe.mp hd)
    -- The two projections give the sum and the product of the field elements.
    have hadd : g ^ i + g ^ k = g ^ j + g ^ l := by
      simpa only [map_add, hs, ← neg_add, neg_inj] using congrArg s habcd
    have hproduct : g ^ i * g ^ k = g ^ j * g ^ l := by
      rw [← pow_add, ← pow_add]
      apply pow_eq_pow_of_modEq _ hg.pow_eq_one
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [map_add, hr, Nat.cast_add] using congrArg r habcd
    have hzero : (g ^ i - g ^ j) * (g ^ i - g ^ l) = 0 := by
      calc
        _ = g ^ i * ((g ^ i + g ^ k) - (g ^ j + g ^ l)) -
            (g ^ i * g ^ k - g ^ j * g ^ l) := by ring
        _ = 0 := by rw [hadd, hproduct]; simp
    rcases mul_eq_zero.mp hzero with h | h
    · have hij := sub_eq_zero.mp h
      have hkl : g ^ k = g ^ l := add_left_cancel (by rwa [← hij] at hadd)
      exact Or.inl ⟨congrArg f (hinj hi hj hij), congrArg f (hinj hk' hl hkl)⟩
    · have hil := sub_eq_zero.mp h
      have hkj : g ^ k = g ^ j := by rw [hil, add_comm] at hadd; exact add_right_cancel hadd
      exact Or.inr ⟨congrArg f (hinj hi hl hil), congrArg f (hinj hk' hj hkj)⟩

/-- Ruzsa's construction gives a Sidon set of size `p - 1` modulo `p * (p - 1)` for every
prime `p` (Ruzsa, *Solving a linear equation in a set of integers I*, Theorem 4.4). -/
theorem exists_ruzsa_sidon {p : ℕ} [Fact p.Prime] :
    ∃ S : Finset (ZMod (p * (p - 1))), S.card = p - 1 ∧ IsSidon (S : Set (ZMod (p * (p - 1)))) := by
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  have hprim : IsPrimitiveRoot u (p - 1) := hu ▸ IsPrimitiveRoot.orderOf u
  exact ⟨_, ruzsa_sidon (hprim.map_of_injective (f := Units.coeHom (ZMod p)) Units.val_injective)⟩

open Filter

/-- A largest Sidon subset of `A` meets the grid bound with zero rounding error,
since the finite-grid estimates hold for arbitrarily large primes. -/
theorem exists_sidon_subset_of_cyclic {m : ℕ} [NeZero m]
    (A : Finset ℤ) (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) :
    ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧
      (S.card : ℝ) / m * ((A.card : ℝ) / 2 - (A.card : ℝ) * (A.card - 1) / (8 * m))
        ≤ T.card := by
  classical
  let candidates := A.powerset.filter fun T : Finset ℤ => IsSidon (T : Set ℤ)
  have hnonempty : candidates.Nonempty := ⟨∅, by simp [candidates, IsSidon]⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates Finset.card hnonempty
  obtain ⟨hTA, hTS⟩ := mem_filter.mp hT
  refine ⟨T, mem_powerset.mp hTA, hTS, ?_⟩
  -- This bound on differences ensures that all sufficiently large primes work.
  let M := 2 * ∑ a ∈ A, a.natAbs
  choose P hP hprime using fun n => Nat.exists_infinite_primes (M + n + 1)
  have htop : Tendsto (fun n : ℕ => (P n : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => show n ≤ P n by have := hP n; omega) tendsto_id
  have hinv : Tendsto (fun n => 1 / (P n : ℝ)) atTop (nhds 0) := htop.const_div_atTop 1
  have hsq : Tendsto (fun n => (m : ℝ) / (P n : ℝ)^2) atTop (nhds 0) := by
    simpa only [div_pow, one_pow, ← mul_div_assoc, mul_one, zero_pow two_ne_zero, mul_zero]
      using (hinv.pow 2).const_mul (m : ℝ)
  have herr := (htop.const_div_atTop ((A.card : ℝ) * m)).add
    ((hinv.add hsq).const_mul ((A.card : ℝ) * (A.card - 1) / 2))
  let B := (S.card : ℝ) / m * ((A.card : ℝ) / 2 - (A.card : ℝ) * (A.card - 1) / (8 * m))
  have hlim := (tendsto_const_nhds (x := B)).sub (herr.const_mul ((S.card : ℝ) / m))
  apply le_of_tendsto' (by simpa only [add_zero, mul_zero, sub_zero] using hlim)
  intro n
  let : Fact (P n).Prime := ⟨hprime n⟩
  have hinj : Set.InjOn (fun a : ℤ => (a : ZMod (P n))) (A : Set ℤ) := by
    intro a ha b hb heq
    by_contra hne
    have hdvd : P n ∣ (b - a).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp heq)
    have hsmall := Int.natAbs_sub_le b a
    have ha' : a.natAbs ≤ ∑ x ∈ A, x.natAbs :=
      single_le_sum (fun x _ => Nat.zero_le x.natAbs) ha
    have hb' : b.natAbs ≤ ∑ x ∈ A, x.natAbs :=
      single_le_sum (fun x _ => Nat.zero_le x.natAbs) hb
    have hlarge := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hdvd
    have := hP n
    dsimp [M] at this
    omega
  obtain ⟨U, hUA, hUS, hU⟩ := exists_sidon_subset_grid A S hS hinj
  exact hU.trans (by exact_mod_cast hmax U (mem_filter.mpr ⟨mem_powerset.mpr hUA, hUS⟩))

/-- Every `n`-element set of integers has a Sidon subset of size at least
`(7/32) * sqrt n - 7/32`. -/
theorem exists_sidon_subset_sqrt (A : Finset ℤ) :
    ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧
      (7 / 32 : ℝ) * Real.sqrt A.card - 7 / 32 ≤ T.card := by
  let n := A.card
  let r := n.sqrt + 1
  obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r (by simp [r])
  let : Fact p.Prime := ⟨hp⟩
  let m := p * (p - 1)
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hm : 0 < m := Nat.mul_pos hp.pos hpos
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨S, hcard, hS⟩ := exists_ruzsa_sidon (p := p)
  obtain ⟨T, hTA, hTS, hbound⟩ := exists_sidon_subset_of_cyclic (m := m) A S hS
  refine ⟨T, hTA, hTS, ?_⟩
  change ((S.card : ℝ) / m) * ((n : ℝ) / 2 - (n : ℝ) * (n - 1) / (8 * m)) ≤
    T.card at hbound
  have hkR : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdensity : (S.card : ℝ) / m = 1 / (p : ℝ) := by
    rw [hcard, show (m : ℝ) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) by simp [m]]
    field_simp
  rw [hdensity] at hbound
  have hnr : (n : ℝ) ≤ (r : ℝ)^2 := by
    exact_mod_cast (show n ≤ r ^ 2 by simpa [pow_two] using (Nat.lt_succ_sqrt n).le)
  have hrR : 0 < (r : ℝ) := by dsimp [r]; positivity
  have hrpR : (r : ℝ) ≤ p := by exact_mod_cast hrp.le
  have hp2rR : (p : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hp2r
  have hrm : (p : ℝ) * r ≤ m := by
    exact_mod_cast (show p * r ≤ m from Nat.mul_le_mul_left p (by omega))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcollision : (n : ℝ) * (n - 1) / (8 * m) ≤ n * r / (8 * (p : ℝ)) := by
    calc
      _ ≤ (n : ℝ) * (r : ℝ)^2 / (8 * m) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hn) (by positivity)
      _ ≤ (n : ℝ) * (r : ℝ)^2 / (8 * ((p : ℝ) * r)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp
  -- The score per element is bounded below using the two Bertrand inequalities.
  have hdifference :
      7 / (32 * (r : ℝ)) ≤ 1 / (2 * (p : ℝ)) - r / (8 * (p : ℝ)^2) := by
    have hid :
        1 / (2 * (p : ℝ)) - r / (8 * (p : ℝ)^2) - 7 / (32 * (r : ℝ)) =
          (2 * (r : ℝ) - p) * (7 * (p : ℝ) - 2 * r) / (32 * (r : ℝ) * (p : ℝ)^2) := by
      field_simp
      ring
    apply sub_nonneg.mp
    rw [hid]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hfloor : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) hn).mpr
    exact_mod_cast (show n.sqrt ^ 2 ≤ n by simpa [pow_two] using Nat.sqrt_le n)
  have hsqr : Real.sqrt n - 1 ≤ (n : ℝ) / r := by
    apply (le_div_iff₀ hrR).mpr
    have hsq := Real.sq_sqrt hn
    by_cases h : Real.sqrt n ≤ 1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hrR.le).trans hn
    · have hrle : (r : ℝ) ≤ Real.sqrt n + 1 := by
        simpa [r] using add_le_add_right hfloor 1
      have hmul := mul_le_mul_of_nonneg_left hrle
        (show 0 ≤ Real.sqrt n - 1 by linarith)
      nlinarith
  change (7 / 32 : ℝ) * Real.sqrt n - 7 / 32 ≤ T.card
  calc
    _ ≤ (n : ℝ) * (7 / (32 * (r : ℝ))) := by
      linear_combination (7 / 32 : ℝ) * hsqr
    _ ≤ (n : ℝ) * (1 / (2 * (p : ℝ)) - r / (8 * (p : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hdifference hn
    _ = (1 / (p : ℝ)) * ((n : ℝ) / 2 - n * r / (8 * (p : ℝ))) := by
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hcollision _) (by positivity)).trans hbound

end ErdosSwarm.Erdos530
