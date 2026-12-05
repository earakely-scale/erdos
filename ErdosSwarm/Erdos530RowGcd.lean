import ErdosSwarm.Erdos530RowProjection
import ErdosSwarm.Erdos530RowResidues
import ErdosSwarm.Erdos530RowPairs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# Rows with arbitrary integer labels: inequality (2) for Erdős problem 530

Lean version of inequality (2) of Theorem 2 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2, with the exact gcd count. A finite set `B`
has *row coordinates* `(x, j)`: an integer row label `x a` and an offset `j a < L`, distinct points
having distinct coordinates, such that every equality of two pair sums in `B` gives equality of the
label sums and of the offset sums. Let `p` be a prime, `m = p * (p - 1) ≥ L`, and for two rows
`X < Y` write `g = gcd (Y - X, m)` and `n_X(r; g) = #{a ∈ B : x a = X, j a ≡ r (mod g)}`. Then `B`
has a Sidon subset `S` with

`|S| ≥ (1 / p) * (N - (1 / m) * ∑_{X < Y} g * ∑_{r mod g} n_X(r; g) * n_Y(r; g))`,

stated without division as `m * N ≤ p * m * |S| + ∑_{X < Y} g * ∑_{r < g} n_X(r; g) * n_Y(r; g)`
(`exists_sidon_subset_of_int_rows_gcd`). No hypothesis on the labels modulo `p` is needed.

The proof is the note's: average the sum-preserving maps `(x, j) ↦ t * x + j` into `ZMod m` over
all `t : ZMod m`. Two points of one row never collide (`L ≤ m`); two points `a`, `b` of different
rows collide for the `t` with `t * (x b - x a) = j a - j b`, and this congruence has no solution
unless `g ∣ j a - j b` and at most `g` solutions otherwise (`card_filter_mul_eq_le`). A map loses
at most one point per colliding pair, a translate of Ruzsa's Sidon set
(`Erdos530.exists_ruzsa_sidon`, of size `p - 1`) meets the image in at least a `1 / p` fraction of
its points, and one preimage per point is Sidon
(`Erdos530PrimeField.exists_sidon_of_image_sidon`).

Also here: the displayed real form (`exists_sidon_subset_real_of_int_rows_gcd`); the note's
passage from (2) to (3) when the labels are distinct modulo `p` (`two_mul_sum_rows_le`, from the
accepted `Erdos530RowResidues.holes_summand_le` and `Erdos530RowPairs.two_mul_sum_min_le`); and the
exact summand `L ^ 2 + v * (g - v)`, `v = L % g`, for full rows
(`exists_sidon_subset_of_full_int_rows`, from `Erdos530RowResidues.full_row_residue_sq_sum`).

Not in this file: the choice of the prime in the asymptotic (4) and the integer model for real
labels. The note chooses the prime in a short interval `[Q₁, (1 + η) Q₁]` by the prime number
theorem, a paper proof; `ErdosSwarm.Erdos530RowChebyshev` chooses it in Lean in a window
`(Q₁, μ Q₁]`, `μ > 2`, by Chebyshev's bounds, for inequality (3). The integer model remains a
paper proof.
-/

namespace ErdosSwarm.Erdos530RowGcd

open Finset

/-- The linear congruence `t * d = c` modulo `m` has no solution unless `gcd (d, m) ∣ c`, and at
most `gcd (d, m)` solutions otherwise. (The count is exact; only this bound is needed.) -/
theorem card_filter_mul_eq_le {m : ℕ} [NeZero m] (d c : ℤ) :
    (univ.filter fun t : ZMod m => t * (d : ZMod m) = (c : ZMod m)).card ≤
      if (Int.gcd d m : ℤ) ∣ c then Int.gcd d m else 0 := by
  classical
  have hg0 : 0 < Int.gcd d m :=
    Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast NeZero.ne m)
  rcases (univ.filter fun t : ZMod m => t * (d : ZMod m) = (c : ZMod m)).eq_empty_or_nonempty
    with hempty | ⟨t0, ht0⟩
  · rw [hempty, card_empty]
    exact Nat.zero_le _
  have ht0' : t0 * (d : ZMod m) = (c : ZMod m) := (mem_filter.mp ht0).2
  have hdvd : (Int.gcd d m : ℤ) ∣ c := by
    have h1 : (((t0.val : ℤ) * d - c : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ht0', sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : (Int.gcd d m : ℤ) ∣ (t0.val : ℤ) * d - c := (Int.gcd_dvd_right d m).trans h1
    have h3 : (Int.gcd d m : ℤ) ∣ (t0.val : ℤ) * d := Dvd.dvd.mul_left (Int.gcd_dvd_left d m) _
    have h4 := dvd_sub h3 h2
    rwa [sub_sub_cancel] at h4
  rw [if_pos hdvd]
  have hbez : ((Int.gcd d m : ℕ) : ZMod m) = (d : ZMod m) * ((Int.gcdA d m : ℤ) : ZMod m) := by
    have h := congrArg (Int.cast : ℤ → ZMod m) (Int.gcd_eq_gcd_ab d m)
    push_cast at h
    rw [h, ZMod.natCast_self, zero_mul, add_zero]
  refine le_trans ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) hg0)
  refine card_le_card_of_injOn (fun t => t - t0) ?_ (fun a _ b _ h => sub_left_injective h)
  intro t ht
  have ht' : t * (d : ZMod m) = (c : ZMod m) := (mem_filter.mp (mem_coe.mp ht)).2
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  rw [nsmul_eq_mul, hbez]
  linear_combination ((Int.gcdA d m : ℤ) : ZMod m) * (ht' - ht0')

/-- The pairs of points of two rows whose offsets agree modulo `γ`, counted by residue class. -/
theorem sum_residue_card_mul_card {α : Type*} [DecidableEq α] (B : Finset α) (x : α → ℤ)
    (j : α → ℕ) (X Y : ℤ) {γ : ℕ} (hγ : 0 < γ) :
    ∑ r ∈ range γ, (B.filter fun a => x a = X ∧ j a % γ = r).card *
        (B.filter fun a => x a = Y ∧ j a % γ = r).card =
      ((B ×ˢ B).filter fun z => x z.1 = X ∧ x z.2 = Y ∧ j z.1 % γ = j z.2 % γ).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : α × α => j z.1 % γ) (t := range γ)
    (fun z _ => mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hγ)))]
  refine sum_congr rfl fun r _ => ?_
  rw [← card_product]
  congr 1
  ext z
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨⟨h1, h4⟩, h2, h5, h3.trans h6.symm⟩, h3⟩
  · rintro ⟨⟨⟨h1, h4⟩, h2, h5, h36⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h36.symm.trans h3⟩

/-- Regrouping the weighted count of pairs of points by pairs of rows: for any positive weights
`g X Y`, the sum over the pairs `(a, b)` with `x a < x b` and `j a ≡ j b` modulo
`g (x a) (x b)` of that weight is `∑_{X < Y} g X Y * ∑_{r < g X Y} n_X(r) * n_Y(r)`. -/
theorem sum_pairs_eq_sum_rows {α : Type*} [DecidableEq α] (B : Finset α) (x : α → ℤ) (j : α → ℕ)
    (g : ℤ → ℤ → ℕ) (hg : ∀ X Y, 0 < g X Y) :
    ∑ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2),
        (if j z.1 % g (x z.1) (x z.2) = j z.2 % g (x z.1) (x z.2) then g (x z.1) (x z.2) else 0) =
      ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
        g X Y * ∑ r ∈ range (g X Y), (B.filter fun a => x a = X ∧ j a % g X Y = r).card *
          (B.filter fun a => x a = Y ∧ j a % g X Y = r).card := by
  have hmaps : ∀ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2),
      (x z.1, x z.2) ∈ ((B.image x) ×ˢ (B.image x)).filter (fun P => P.1 < P.2) := by
    intro z hz
    obtain ⟨hzB, hlt⟩ := mem_filter.mp hz
    obtain ⟨h1, h2⟩ := mem_product.mp hzB
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem x h1, mem_image_of_mem x h2⟩, hlt⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_filter, sum_product]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  by_cases hXY : X < Y
  · rw [if_pos hXY, if_pos hXY, sum_residue_card_mul_card B x j X Y (hg X Y)]
    have hfilt : ((B ×ˢ B).filter fun z => x z.1 = X ∧ x z.2 = Y ∧
          j z.1 % g X Y = j z.2 % g X Y) =
        (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          (fun z => (x z.1, x z.2) = (X, Y))).filter
          (fun z => j z.1 % g X Y = j z.2 % g X Y) := by
      ext z
      simp only [mem_filter, mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨hB, h1, h2, h3⟩
        exact ⟨⟨⟨hB, by rw [h1, h2]; exact hXY⟩, h1, h2⟩, h3⟩
      · rintro ⟨⟨⟨hB, -⟩, h1, h2⟩, h3⟩
        exact ⟨hB, h1, h2, h3⟩
    rw [hfilt, card_filter, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_filter.mp hz).2
    rw [h1, h2, mul_ite, mul_one, mul_zero]
  · rw [if_neg hXY, if_neg hXY]

/-- Inequality (2) for a modulus `m = p * (p - 1)` kept as a variable. -/
theorem exists_sidon_subset_of_int_rows_gcd_aux {p : ℕ} [Fact p.Prime] (m : ℕ)
    (hm : m = p * (p - 1)) {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ m)
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      m * B.card ≤ p * m * S.card +
        ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
          Int.gcd (Y - X) m * ∑ r ∈ range (Int.gcd (Y - X) m),
            (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) m = r).card *
              (B.filter fun a => x a = Y ∧ j a % Int.gcd (Y - X) m = r).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hm0 : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by omega) (by omega)
  have : NeZero m := ⟨by omega⟩
  have hG0 : ∀ X Y : ℤ, 0 < Int.gcd (Y - X) m := fun X Y =>
    Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hm0.ne')
  -- the maps
  let φ : ZMod m → α → ZMod m := fun t a => t * (x a : ZMod m) + (j a : ZMod m)
  have hφ : ∀ t, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      φ t a + φ t b = φ t c + φ t d := by
    intro t a ha b hb c hc' d hd h
    obtain ⟨hx, hjj⟩ := hsum a ha b hb c hc' d hd h
    have h1 : ((x a : ZMod m) + x b) = (x c : ZMod m) + x d := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) hx
    have h2 : ((j a : ZMod m) + j b) = (j c : ZMod m) + j d := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod m) hjj
    show t * (x a : ZMod m) + (j a : ZMod m) + (t * (x b : ZMod m) + (j b : ZMod m)) =
      t * (x c : ZMod m) + (j c : ZMod m) + (t * (x d : ZMod m) + (j d : ZMod m))
    linear_combination t * h1 + h2
  -- colliding pairs, ordered by their labels
  have hColl : ∀ t : ZMod m,
      (B.offDiag.filter fun z => φ t z.1 = φ t z.2).card ≤
        2 * (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          fun z => φ t z.1 = φ t z.2).card := by
    intro t
    have hsub : (B.offDiag.filter fun z => φ t z.1 = φ t z.2) ⊆
        (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter fun z => φ t z.1 = φ t z.2) ∪
          ((((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
            fun z => φ t z.1 = φ t z.2).image Prod.swap) := by
      intro z hz
      obtain ⟨hzB, hzφ⟩ := mem_filter.mp hz
      obtain ⟨h1B, h2B, hne⟩ := mem_offDiag.mp hzB
      have hxne : x z.1 ≠ x z.2 := by
        intro hxx
        have h' : t * (x z.1 : ZMod m) + (j z.1 : ZMod m) =
            t * (x z.2 : ZMod m) + (j z.2 : ZMod m) := hzφ
        rw [hxx] at h'
        have hmod : j z.1 ≡ j z.2 [MOD m] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_left_cancel h')
        exact hne (hinj _ h1B _ h2B hxx (Nat.ModEq.eq_of_lt_of_lt hmod
          (lt_of_lt_of_le (hj _ h1B) hL) (lt_of_lt_of_le (hj _ h2B) hL)))
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1B, h2B⟩, hlt⟩, hzφ⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨z.swap, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2B, h1B⟩, hgt⟩, hzφ.symm⟩, Prod.swap_swap z⟩)
    calc (B.offDiag.filter fun z => φ t z.1 = φ t z.2).card
        ≤ _ := card_le_card hsub
      _ ≤ _ + _ := card_union_le _ _
      _ ≤ _ + _ := Nat.add_le_add_left card_image_le _
      _ = _ := (two_mul _).symm
  -- the number of `t` at which a given pair collides
  have hpair : ∀ z : α × α,
      (univ.filter fun t : ZMod m => φ t z.1 = φ t z.2).card ≤
        if j z.1 % Int.gcd (x z.2 - x z.1) m = j z.2 % Int.gcd (x z.2 - x z.1) m
          then Int.gcd (x z.2 - x z.1) m else 0 := by
    intro z
    have hset : (univ.filter fun t : ZMod m => φ t z.1 = φ t z.2) =
        univ.filter fun t : ZMod m =>
          t * ((x z.2 - x z.1 : ℤ) : ZMod m) = (((j z.1 : ℤ) - (j z.2 : ℤ) : ℤ) : ZMod m) := by
      ext t
      simp only [mem_filter, mem_univ, true_and]
      show t * (x z.1 : ZMod m) + (j z.1 : ZMod m) = t * (x z.2 : ZMod m) + (j z.2 : ZMod m) ↔ _
      push_cast
      constructor
      · intro h
        linear_combination -h
      · intro h
        linear_combination -h
    rw [hset]
    refine (card_filter_mul_eq_le _ _).trans ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.modEq_iff_dvd.mpr h1).symm h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hsumC : ∑ t : ZMod m, (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
        fun z => φ t z.1 = φ t z.2).card ≤
      ∑ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2),
        (if j z.1 % Int.gcd (x z.2 - x z.1) m = j z.2 % Int.gcd (x z.2 - x z.1) m
          then Int.gcd (x z.2 - x z.1) m else 0) := by
    calc ∑ t : ZMod m, (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          fun z => φ t z.1 = φ t z.2).card
        = ∑ t : ZMod m, ∑ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2),
            if φ t z.1 = φ t z.2 then 1 else 0 := by
          simp only [card_filter]
      _ = ∑ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2), ∑ t : ZMod m,
            if φ t z.1 = φ t z.2 then 1 else 0 := sum_comm
      _ = ∑ z ∈ (B ×ˢ B).filter (fun z => x z.1 < x z.2),
            (univ.filter fun t : ZMod m => φ t z.1 = φ t z.2).card := by
          simp only [card_filter]
      _ ≤ _ := sum_le_sum fun z _ => hpair z
  rw [sum_pairs_eq_sum_rows B x j (fun X Y => Int.gcd (Y - X) m) hG0] at hsumC
  -- the best `t`
  obtain ⟨t, -, ht⟩ := exists_min_image (univ : Finset (ZMod m))
    (fun t => (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
      fun z => φ t z.1 = φ t z.2).card) univ_nonempty
  have hbest : m * (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
      fun z => φ t z.1 = φ t z.2).card ≤
      ∑ t' : ZMod m, (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
        fun z => φ t' z.1 = φ t' z.2).card := by
    calc _ = ∑ _t' : ZMod m, (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          fun z => φ t z.1 = φ t z.2).card := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun t' _ => ht t' (mem_univ _)
  have himg := ErdosSwarm.Erdos530RowProjection.two_mul_card_le_image_add_collisions B (φ t)
  have hBimg : B.card ≤ (B.image (φ t)).card +
      (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter fun z => φ t z.1 = φ t z.2).card := by
    have := hColl t
    omega
  -- the translate of Ruzsa's set
  obtain ⟨R, hRcard, hR⟩ : ∃ R : Finset (ZMod m),
      R.card = p - 1 ∧ IsSidon (R : Set (ZMod m)) := by
    subst hm
    exact ErdosSwarm.Erdos530.exists_ruzsa_sidon
  obtain ⟨u, hu⟩ := ErdosSwarm.Erdos530.exists_card_mul_card_le_card_mul_card_filter_sub_mem
    (B.image (φ t)) R
  have hT : IsSidon (((B.image (φ t)).filter fun a => a - u ∈ R : Finset _) :
      Set (ZMod m)) := by
    intro a ha c hc' b hb d hd h
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    have hc'' := (mem_filter.mp (mem_coe.mp hc')).2
    have hd' := (mem_filter.mp (mem_coe.mp hd)).2
    have h' : (a - u) + (b - u) = (c - u) + (d - u) := by
      rw [sub_add_sub_comm, sub_add_sub_comm, h]
    rcases hR _ ha' _ hc'' _ hb' _ hd' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨sub_left_injective h1, sub_left_injective h2⟩
    · exact Or.inr ⟨sub_left_injective h1, sub_left_injective h2⟩
  obtain ⟨S, hSB, hS, hScard⟩ := ErdosSwarm.Erdos530PrimeField.exists_sidon_of_image_sidon B (φ t)
    (hφ t) _ (filter_subset _ _) hT
  refine ⟨S, hSB, hS, ?_⟩
  rw [ZMod.card, hRcard, ← hScard] at hu
  have himgS : (B.image (φ t)).card * m ≤ p * m * S.card := by
    have e : ∀ n : ℕ, n * m = p * (n * (p - 1)) := by
      intro n
      rw [hm]
      ring
    calc (B.image (φ t)).card * m = p * ((B.image (φ t)).card * (p - 1)) := e _
      _ ≤ p * (m * S.card) := Nat.mul_le_mul_left _ hu
      _ = p * m * S.card := by ring
  calc m * B.card
      ≤ m * ((B.image (φ t)).card + (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          fun z => φ t z.1 = φ t z.2).card) := Nat.mul_le_mul_left _ hBimg
    _ = (B.image (φ t)).card * m + m * (((B ×ˢ B).filter (fun z => x z.1 < x z.2)).filter
          fun z => φ t z.1 = φ t z.2).card := by ring
    _ ≤ p * m * S.card + _ := Nat.add_le_add himgS (hbest.trans hsumC)

/-- **Inequality (2) of Theorem 2**, cleared of divisions. `B` has row coordinates `(x, j)` with
integer labels, offsets below `L ≤ m = p * (p - 1)`, distinct points having distinct coordinates,
and equal pair sums in `B` having equal label sums and equal offset sums. Then `B` has a Sidon
subset `S` with `m * |B| ≤ p * m * |S| + ∑_{X < Y} g * ∑_{r < g} n_X(r; g) * n_Y(r; g)`, where
`X < Y` run over the row labels, `g = gcd (Y - X, m)` and
`n_X(r; g) = #{a ∈ B : x a = X, j a % g = r}`. -/
theorem exists_sidon_subset_of_int_rows_gcd {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      p * (p - 1) * B.card ≤ p ^ 2 * (p - 1) * S.card +
        ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
          Int.gcd (Y - X) (p * (p - 1) : ℕ) *
            ∑ r ∈ Finset.range (Int.gcd (Y - X) (p * (p - 1) : ℕ)),
              (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card *
                (B.filter fun a => x a = Y ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card := by
  obtain ⟨S, hSB, hS, h⟩ :=
    exists_sidon_subset_of_int_rows_gcd_aux (p * (p - 1)) rfl B x j L hL hj hinj hsum
  refine ⟨S, hSB, hS, ?_⟩
  have e : p ^ 2 * (p - 1) * S.card = p * (p * (p - 1)) * S.card := by ring
  rw [e]
  exact h

/-- Inequality (2) of Theorem 2 in the displayed form
`|S| ≥ (1 / p) * (N - (1 / m) * ∑_{X < Y} g * ∑_r n_X(r; g) * n_Y(r; g))`, `m = p * (p - 1)`. -/
theorem exists_sidon_subset_real_of_int_rows_gcd {p : ℕ} [Fact p.Prime] {α : Type*}
    [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      ((B.card : ℝ) -
          ((∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
            Int.gcd (Y - X) (p * (p - 1) : ℕ) *
              ∑ r ∈ Finset.range (Int.gcd (Y - X) (p * (p - 1) : ℕ)),
                (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card *
                  (B.filter fun a => x a = Y ∧
                    j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card : ℕ) : ℝ) /
            ((p : ℝ) * ((p : ℝ) - 1))) / p ≤ S.card := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  obtain ⟨S, hSB, hS, h⟩ := exists_sidon_subset_of_int_rows_gcd B x j L hL hj hinj hsum
  refine ⟨S, hSB, hS, ?_⟩
  generalize (∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
    Int.gcd (Y - X) (p * (p - 1) : ℕ) *
      ∑ r ∈ Finset.range (Int.gcd (Y - X) (p * (p - 1) : ℕ)),
        (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card *
          (B.filter fun a => x a = Y ∧
            j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card) = T at h ⊢
  generalize B.card = N at h ⊢
  generalize S.card = s at h ⊢
  have hP : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have key : (p : ℝ) * ((p : ℝ) - 1) * N ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 1) * s + T := by
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    rw [hcast] at h'
    exact h'
  have hPP : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  rw [div_le_iff₀ (by linarith), sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hPP]
  have e : ((N : ℝ) - s * p) * ((p : ℝ) * ((p : ℝ) - 1)) =
      (p : ℝ) * ((p : ℝ) - 1) * N - (p : ℝ) ^ 2 * ((p : ℝ) - 1) * s := by ring
  rw [e]
  linarith

/-- The residue counts of a row of `B` are those of its set of offsets. -/
theorem card_filter_row_residue {α : Type*} [DecidableEq α] (B : Finset α) (x : α → ℤ)
    (j : α → ℕ) (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b) (X : ℤ) (g r : ℕ) :
    (B.filter fun a => x a = X ∧ j a % g = r).card =
      (((B.filter fun a => x a = X).image j).filter fun i => i % g = r).card := by
  have himage : ((B.filter fun a => x a = X).image j).filter (fun i => i % g = r) =
      (B.filter fun a => x a = X ∧ j a % g = r).image j := by
    ext i
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ⟨ha, hxa⟩, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, hxa, hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hxa, hr⟩, rfl⟩
      exact ⟨⟨a, ⟨ha, hxa⟩, rfl⟩, hr⟩
  rw [himage, card_image_of_injOn]
  intro a ha b hb hab
  have ha' := mem_filter.mp (mem_coe.mp ha)
  have hb' := mem_filter.mp (mem_coe.mp hb)
  exact hinj a ha'.1 b hb'.1 (ha'.2.1.trans hb'.2.1.symm) hab

/-- **From (2) to (3).** If the row labels are distinct modulo `p`, then every
`g = gcd (Y - X, p * (p - 1))` divides `p - 1`, each summand of (2) is at most
`(L + p - 2) * min (n_X, n_Y)` (`Erdos530RowResidues.holes_summand_le`), and
`2 * ∑_{X < Y} min (n_X, n_Y) ≤ (k - 1) * N` (`Erdos530RowPairs.two_mul_sum_min_le`). So twice
the sum subtracted in (2) is at most `N * (k - 1) * (L + p - 2)`, which turns
`exists_sidon_subset_of_int_rows_gcd` into inequality (3). -/
theorem two_mul_sum_rows_le {p : ℕ} [Fact p.Prime] {α : Type*}
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ)
    (hj : ∀ a ∈ B, j a < L)
    (hx : ∀ a ∈ B, ∀ b ∈ B, (x a : ZMod p) = (x b : ZMod p) → x a = x b)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b) :
    2 * ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
        Int.gcd (Y - X) (p * (p - 1) : ℕ) *
          ∑ r ∈ Finset.range (Int.gcd (Y - X) (p * (p - 1) : ℕ)),
            (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card *
              (B.filter fun a => x a = Y ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card ≤
      B.card * ((B.image x).card - 1) * (L + p - 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hgcd : ∀ X ∈ B.image x, ∀ Y ∈ B.image x, X < Y →
      Int.gcd (Y - X) (p * (p - 1) : ℕ) ≤ p - 1 := by
    intro X hX Y hY hXY
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hY
    have hndvd : ¬ (p : ℤ) ∣ x b - x a := by
      intro hdvd
      exact hXY.ne (hx a ha b hb ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd))
    have hcop : Nat.Coprime p (x b - x a).natAbs := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hndvd (Int.natCast_dvd.mpr h)
    have hg : Int.gcd (x b - x a) (p * (p - 1) : ℕ) = Nat.gcd (x b - x a).natAbs (p - 1) := by
      rw [Int.gcd, Int.natAbs_natCast]
      exact Nat.Coprime.gcd_mul_left_cancel_right (p - 1) hcop
    rw [hg]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hJsub : ∀ X : ℤ, (B.filter fun a => x a = X).image j ⊆ range L := by
    intro X i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hj a (mem_filter.mp ha).1)
  have hJcard : ∀ X : ℤ, ((B.filter fun a => x a = X).image j).card =
      (B.filter fun a => x a = X).card := by
    intro X
    refine card_image_of_injOn ?_
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    exact hinj a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm) hab
  have hterm : ∀ X ∈ B.image x, ∀ Y ∈ (B.image x).filter (fun Y => X < Y),
      Int.gcd (Y - X) (p * (p - 1) : ℕ) *
          ∑ r ∈ Finset.range (Int.gcd (Y - X) (p * (p - 1) : ℕ)),
            (B.filter fun a => x a = X ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card *
              (B.filter fun a => x a = Y ∧ j a % Int.gcd (Y - X) (p * (p - 1) : ℕ) = r).card ≤
        (L + p - 2) * min (B.filter fun a => x a = X).card (B.filter fun a => x a = Y).card := by
    intro X hX Y hY
    obtain ⟨hY', hXY⟩ := mem_filter.mp hY
    have hg := hgcd X hX Y hY' hXY
    have hg0 : 0 < Int.gcd (Y - X) (p * (p - 1) : ℕ) :=
      Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr hXY.ne')
    simp only [card_filter_row_residue B x j hinj]
    refine (ErdosSwarm.Erdos530RowResidues.holes_summand_le L _ hg0 _ _
      (hJsub X) (hJsub Y)).trans ?_
    rw [hJcard, hJcard]
    exact Nat.mul_le_mul_right _ (by omega)
  calc 2 * ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y), _
      ≤ 2 * ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
          (L + p - 2) * min (B.filter fun a => x a = X).card (B.filter fun a => x a = Y).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun X hX => sum_le_sum fun Y hY => hterm X hX Y hY)
    _ = (L + p - 2) * (2 * ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
          min (B.filter fun a => x a = X).card (B.filter fun a => x a = Y).card) := by
        simp only [← mul_sum]
        ring
    _ ≤ (L + p - 2) * (((B.image x).card - 1) *
          ∑ X ∈ B.image x, (B.filter fun a => x a = X).card) :=
        Nat.mul_le_mul_left _ (ErdosSwarm.Erdos530RowPairs.two_mul_sum_min_le _ _)
    _ = B.card * ((B.image x).card - 1) * (L + p - 2) := by
        rw [← card_eq_sum_card_image]
        ring

/-- **Inequality (2) for full rows.** If every row of `B` contains all offsets `0, …, L - 1`, the
summand of (2) is exactly `L ^ 2 + v * (g - v)` with `v = L % g`
(`Erdos530RowResidues.full_row_residue_sq_sum`). -/
theorem exists_sidon_subset_of_full_int_rows {p : ℕ} [Fact p.Prime] {α : Type*}
    [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hfull : ∀ a ∈ B, ∀ i < L, ∃ b ∈ B, x b = x a ∧ j b = i)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      p * (p - 1) * B.card ≤ p ^ 2 * (p - 1) * S.card +
        ∑ X ∈ B.image x, ∑ Y ∈ (B.image x).filter (fun Y => X < Y),
          (L ^ 2 + L % Int.gcd (Y - X) (p * (p - 1) : ℕ) *
            (Int.gcd (Y - X) (p * (p - 1) : ℕ) - L % Int.gcd (Y - X) (p * (p - 1) : ℕ))) := by
  classical
  obtain ⟨S, hSB, hS, h⟩ := exists_sidon_subset_of_int_rows_gcd B x j L hL hj hinj hsum
  refine ⟨S, hSB, hS, h.trans (Nat.add_le_add_left (le_of_eq ?_) _)⟩
  have hJ : ∀ X ∈ B.image x, (B.filter fun a => x a = X).image j = range L := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    ext i
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨b, ⟨hb, -⟩, rfl⟩
      exact hj b hb
    · intro hi
      obtain ⟨b, hb, hxb, hjb⟩ := hfull a ha i hi
      exact ⟨b, ⟨hb, hxb⟩, hjb⟩
  refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
  obtain ⟨hY', hXY⟩ := mem_filter.mp hY
  have hg0 : 0 < Int.gcd (Y - X) (p * (p - 1) : ℕ) :=
    Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr hXY.ne')
  simp only [card_filter_row_residue B x j hinj, hJ X hX, hJ Y hY', ← sq]
  exact ErdosSwarm.Erdos530RowResidues.full_row_residue_sq_sum L _ hg0

end ErdosSwarm.Erdos530RowGcd
