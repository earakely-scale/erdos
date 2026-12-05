import ErdosSwarm.Erdos530
import ErdosSwarm.Erdos530PrimeField
import ErdosSwarm.Erdos530Spread
import Mathlib.Data.Int.CardIntervalMod

/-!
# Rows with labels distinct modulo a prime: inequality (3) for Erdős problem 530

Lean version of inequality (3) of Theorem 2 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2. A finite set `B` has *row coordinates*
`(x, j)`: a row label `x a` and an offset `j a < L`, distinct points having distinct coordinates,
such that every equality of two pair sums in `B` gives equality of the label sums and of the
offset sums. Let `p` be a prime with `L ≤ p * (p - 1)` and suppose the labels are distinct modulo
`p` (here: they are elements of `ZMod p`; `exists_sidon_subset_of_int_rows` is the form with
integer labels). With `N = |B|` and `k` the number of rows, `B` has a Sidon subset `S` with

`|S| ≥ (N / p) * (1 - (k - 1) * (L + p - 2) / (2 * p * (p - 1)))`,

stated without division as
`2 * p * (p - 1) * N ≤ 2 * p ^ 2 * (p - 1) * |S| + N * (k - 1) * (L + p - 2)`.

The proof follows the note with one simplification. The note averages the maps
`(x, j) ↦ t * x + j` over all `t` modulo `m = p * (p - 1)`; here `t` runs only over the `p`
multiples of `p - 1`, which in the coordinates `ZMod m ≃ ZMod p × ZMod (p - 1)` of the Chinese
remainder theorem is the map `(x, j) ↦ (j - u * x, j)`, `u : ZMod p`. Two points of one row never
collide (`L ≤ m`), two points of different rows collide for at most one `u`, and only if their
offsets agree modulo `p - 1`; a point has at most `(L + p - 2) / (p - 1)` such partners in each
other row. This gives the same bound (3). A translate of Ruzsa's Sidon set
(`Erdos530.exists_ruzsa_sidon`, of size `p - 1`) then meets the image in at least a `1 / p` fraction of its points, and one
preimage per point is Sidon (`Erdos530PrimeField.exists_sidon_of_image_sidon`).

Not in this file, but Lean-checked elsewhere: inequality (2) of Theorem 2 with the exact gcd
count and the note's passage from (2) to (3) (`ErdosSwarm.Erdos530RowGcd`), and display (5), which
counts prime divisors of the label differences (`ErdosSwarm.Erdos530RowPrime`). Still paper
proofs: the count of primes in a short interval (prime number theorem) used to choose the prime,
hence the asymptotic (4), and the integer model for real labels.
-/

namespace ErdosSwarm.Erdos530RowProjection

open Finset

/-- A map loses at most one point for each unordered pair of distinct points that it
identifies (ordered pairs are counted here, hence the factors `2`). -/
theorem two_mul_card_le_image_add_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (g : α → β) :
    2 * R.card ≤ 2 * (R.image g).card + (R.offDiag.filter fun x => g x.1 = g x.2).card := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    have hsubset : (R.offDiag.filter fun x => g x.1 = g x.2) ⊆
        ((insert a R).offDiag.filter fun x => g x.1 = g x.2) := by
      intro x hx
      simp only [mem_filter, mem_offDiag, mem_insert] at hx ⊢
      exact ⟨⟨Or.inr hx.1.1, Or.inr hx.1.2.1, hx.1.2.2⟩, hx.2⟩
    rw [card_insert_of_notMem ha, image_insert]
    by_cases hlabel : g a ∈ R.image g
    · obtain ⟨b, hb, hba⟩ := mem_image.mp hlabel
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      have h1 : (a, b) ∈ (insert a R).offDiag.filter fun x => g x.1 = g x.2 := by
        rw [mem_filter, mem_offDiag]
        exact ⟨⟨mem_insert_self a R, mem_insert_of_mem hb, hab⟩, hba.symm⟩
      have h2 : (b, a) ∈ (insert a R).offDiag.filter fun x => g x.1 = g x.2 := by
        rw [mem_filter, mem_offDiag]
        exact ⟨⟨mem_insert_of_mem hb, mem_insert_self a R, hab.symm⟩, hba⟩
      have h1' : (a, b) ∉ R.offDiag.filter fun x => g x.1 = g x.2 := by
        simp only [mem_filter, mem_offDiag]
        exact fun h => ha h.1.1
      have h2' : (b, a) ∉ R.offDiag.filter fun x => g x.1 = g x.2 := by
        simp only [mem_filter, mem_offDiag]
        exact fun h => ha h.1.2.1
      have h12 : (a, b) ∉ insert (b, a) (R.offDiag.filter fun x => g x.1 = g x.2) := by
        rw [mem_insert]
        rintro (h | h)
        · exact hab (congrArg Prod.fst h)
        · exact h1' h
      have hcard := card_le_card (insert_subset h1 (insert_subset h2 hsubset))
      rw [card_insert_of_notMem h12, card_insert_of_notMem h2'] at hcard
      rw [insert_eq_of_mem hlabel]
      omega
    · rw [card_insert_of_notMem hlabel]
      have hcard := card_le_card hsubset
      omega

/-- At most `(L + g - 1) / g` of the numbers below `L` lie in one residue class modulo `g`. -/
theorem mul_card_filter_modEq_le (L v : ℕ) {g : ℕ} (hg : 0 < g) :
    g * ((range L).filter fun i => i ≡ v [MOD g]).card ≤ L + g - 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card L hg v, mul_add]
  have hdm := Nat.div_add_mod L g
  split_ifs with h
  · have := Nat.zero_le (v % g)
    omega
  · omega

/-- Ruzsa's Sidon set of size `p - 1`, in the coordinates `ZMod p × ZMod (p - 1)` of the Chinese
remainder theorem. -/
theorem exists_ruzsa_sidon_prod {p : ℕ} [Fact p.Prime] :
    ∃ R : Finset (ZMod p × ZMod (p - 1)),
      R.card = p - 1 ∧ IsSidon (R : Set (ZMod p × ZMod (p - 1))) := by
  classical
  have hp : p.Prime := Fact.out
  have hc : Nat.Coprime p (p - 1) :=
    Nat.coprime_of_lt_prime (by have := hp.two_le; omega) (by have := hp.two_le; omega) hp
  obtain ⟨S, hScard, hS⟩ := ErdosSwarm.Erdos530.exists_ruzsa_sidon (p := p)
  let e := ZMod.chineseRemainder hc
  refine ⟨S.image e, ?_, ?_⟩
  · rw [card_image_of_injective _ e.injective, hScard]
  · rw [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc', rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h
    have h' : a + b = c + d := e.injective (by rw [map_add, map_add]; exact h)
    rcases hS a ha c hc' b hb d hd h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg e h1, congrArg e h2⟩
    · exact Or.inr ⟨congrArg e h1, congrArg e h2⟩

/-- **Inequality (3) of Theorem 2**, cleared of divisions. `B` has row coordinates `(x, j)` with
labels in `ZMod p`, offsets below `L ≤ p * (p - 1)`, distinct points having distinct coordinates,
and equal pair sums in `B` having equal label sums and equal offset sums. Then `B` has a Sidon
subset `S` with
`2 * p * (p - 1) * |B| ≤ 2 * p ^ 2 * (p - 1) * |S| + |B| * (k - 1) * (L + p - 2)`,
`k` the number of rows. -/
theorem exists_sidon_subset_of_rows {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ZMod p) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      2 * p * (p - 1) * B.card ≤
        2 * p ^ 2 * (p - 1) * S.card + B.card * ((B.image x).card - 1) * (L + p - 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  obtain ⟨g, hg⟩ : ∃ g, g = p - 1 := ⟨_, rfl⟩
  have hg0 : 0 < g := by omega
  have : NeZero g := ⟨by omega⟩
  have hc : Nat.Coprime p g := by
    rw [hg]
    exact Nat.coprime_of_lt_prime (by omega) (by omega) hp
  rw [← hg] at hL ⊢
  -- the maps
  let φ : ZMod p → α → ZMod p × ZMod g := fun u a => ((j a : ZMod p) - u * x a, (j a : ZMod g))
  have hφ : ∀ u, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      φ u a + φ u b = φ u c + φ u d := by
    intro u a ha b hb c hc' d hd h
    obtain ⟨hx, hjj⟩ := hsum a ha b hb c hc' d hd h
    have h1 : ((j a : ZMod p) + j b) = (j c : ZMod p) + j d := by exact_mod_cast congrArg _ hjj
    have h2 : ((j a : ZMod g) + j b) = (j c : ZMod g) + j d := by exact_mod_cast congrArg _ hjj
    refine Prod.ext ?_ ?_
    · show (j a : ZMod p) - u * x a + ((j b : ZMod p) - u * x b) =
        (j c : ZMod p) - u * x c + ((j d : ZMod p) - u * x d)
      linear_combination h1 - u * hx
    · exact h2
  -- collisions
  let Coll : ZMod p → Finset (α × α) := fun u => B.offDiag.filter fun z => φ u z.1 = φ u z.2
  let P : Finset (α × α) :=
    B.offDiag.filter fun z => x z.1 ≠ x z.2 ∧ j z.2 ≡ j z.1 [MOD g]
  have hCollP : ∀ u, Coll u ⊆ P.filter fun z => φ u z.1 = φ u z.2 := by
    intro u z hz
    obtain ⟨hzB, hzφ⟩ := mem_filter.mp hz
    obtain ⟨h1B, h2B, hne⟩ := mem_offDiag.mp hzB
    have hsnd : (j z.1 : ZMod g) = (j z.2 : ZMod g) := congrArg Prod.snd hzφ
    have hmodg : j z.1 ≡ j z.2 [MOD g] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hsnd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hzB, ?_, hmodg.symm⟩, hzφ⟩
    intro hxx
    have hfst : (j z.1 : ZMod p) - u * x z.1 = (j z.2 : ZMod p) - u * x z.2 :=
      congrArg Prod.fst hzφ
    rw [hxx] at hfst
    have hmodp : j z.1 ≡ j z.2 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_left_injective hfst)
    have hmod : j z.1 ≡ j z.2 [MOD p * g] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hmodp, hmodg⟩
    have hjeq : j z.1 = j z.2 :=
      Nat.ModEq.eq_of_lt_of_lt hmod (lt_of_lt_of_le (hj _ h1B) hL) (lt_of_lt_of_le (hj _ h2B) hL)
    exact hne (hinj _ h1B _ h2B hxx hjeq)
  have hsumColl : ∑ u : ZMod p, (Coll u).card ≤ P.card := by
    calc ∑ u : ZMod p, (Coll u).card
        ≤ ∑ u : ZMod p, (P.filter fun z => φ u z.1 = φ u z.2).card :=
          sum_le_sum fun u _ => card_le_card (hCollP u)
      _ = ∑ u : ZMod p, ∑ z ∈ P, if φ u z.1 = φ u z.2 then 1 else 0 := by
          simp only [card_filter]
      _ = ∑ z ∈ P, ∑ u : ZMod p, if φ u z.1 = φ u z.2 then 1 else 0 := sum_comm
      _ = ∑ z ∈ P, (univ.filter fun u : ZMod p => φ u z.1 = φ u z.2).card := by
          simp only [card_filter]
      _ ≤ ∑ z ∈ P, 1 := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨-, hxne, -⟩ := mem_filter.mp hz
          rw [card_le_one]
          intro u hu u' hu'
          have e1 : (j z.1 : ZMod p) - u * x z.1 = (j z.2 : ZMod p) - u * x z.2 :=
            congrArg Prod.fst (mem_filter.mp hu).2
          have e2 : (j z.1 : ZMod p) - u' * x z.1 = (j z.2 : ZMod p) - u' * x z.2 :=
            congrArg Prod.fst (mem_filter.mp hu').2
          have e3 : (u - u') * (x z.1 - x z.2) = 0 := by linear_combination e2 - e1
          rcases mul_eq_zero.mp e3 with h | h
          · exact sub_eq_zero.mp h
          · exact (hxne (sub_eq_zero.mp h)).elim
      _ = P.card := by simp
  -- the pair count
  have hrow : ∀ a ∈ B, ∀ y : ZMod p,
      g * (B.filter fun a' => x a' = y ∧ j a' ≡ j a [MOD g]).card ≤ L + g - 1 := by
    intro a _ y
    refine le_trans (Nat.mul_le_mul_left g ?_) (mul_card_filter_modEq_le L (j a) hg0)
    refine card_le_card_of_injOn j ?_ ?_
    · intro a' ha'
      have ha'' := mem_filter.mp (mem_coe.mp ha')
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (hj _ ha''.1), ha''.2.2⟩)
    · intro a1 h1 a2 h2 h12
      have h1' := mem_filter.mp (mem_coe.mp h1)
      have h2' := mem_filter.mp (mem_coe.mp h2)
      exact hinj _ h1'.1 _ h2'.1 (h1'.2.1.trans h2'.2.1.symm) h12
  have hpt : ∀ a ∈ B,
      g * (B.filter fun a' => x a ≠ x a' ∧ j a' ≡ j a [MOD g]).card ≤
        ((B.image x).card - 1) * (L + g - 1) := by
    intro a ha
    have hfib := card_eq_sum_card_fiberwise (s := B.filter fun a' => x a ≠ x a' ∧ j a' ≡ j a [MOD g])
      (t := (B.image x).erase (x a)) (f := x) (by
        intro a' ha'
        have h := mem_filter.mp (mem_coe.mp ha')
        exact mem_coe.mpr (mem_erase.mpr ⟨fun h' => h.2.1 h'.symm, mem_image_of_mem x h.1⟩))
    rw [hfib, mul_sum]
    calc ∑ y ∈ (B.image x).erase (x a),
          g * ((B.filter fun a' => x a ≠ x a' ∧ j a' ≡ j a [MOD g]).filter fun a' => x a' = y).card
        ≤ ∑ _y ∈ (B.image x).erase (x a), (L + g - 1) := by
          refine sum_le_sum fun y _ => le_trans (Nat.mul_le_mul_left g (card_le_card ?_)) (hrow a ha y)
          intro a' ha'
          obtain ⟨h1, h2⟩ := mem_filter.mp ha'
          obtain ⟨h3, h4⟩ := mem_filter.mp h1
          exact mem_filter.mpr ⟨h3, h2, h4.2⟩
      _ = ((B.image x).card - 1) * (L + g - 1) := by
          rw [sum_const, card_erase_of_mem (mem_image_of_mem x ha), smul_eq_mul]
  have hP : g * P.card ≤ B.card * ((B.image x).card - 1) * (L + g - 1) := by
    have hfib := card_eq_sum_card_fiberwise (s := P) (t := B) (f := Prod.fst) (by
      intro z hz
      exact mem_coe.mpr (mem_offDiag.mp (mem_filter.mp (mem_coe.mp hz)).1).1)
    rw [hfib, mul_sum]
    calc ∑ a ∈ B, g * (P.filter fun z => z.1 = a).card
        ≤ ∑ _a ∈ B, ((B.image x).card - 1) * (L + g - 1) := by
          refine sum_le_sum fun a ha => le_trans (Nat.mul_le_mul_left g ?_) (hpt a ha)
          refine card_le_card_of_injOn Prod.snd ?_ ?_
          · intro z hz
            obtain ⟨hzP, hz1⟩ := mem_filter.mp (mem_coe.mp hz)
            obtain ⟨hzB, hxne, hmod⟩ := mem_filter.mp hzP
            rw [← hz1]
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_offDiag.mp hzB).2.1, hxne, hmod⟩)
          · intro z1 hz1 z2 hz2 h12
            have e1 := (mem_filter.mp (mem_coe.mp hz1)).2
            have e2 := (mem_filter.mp (mem_coe.mp hz2)).2
            exact Prod.ext (e1.trans e2.symm) h12
      _ = B.card * ((B.image x).card - 1) * (L + g - 1) := by
          rw [sum_const, smul_eq_mul, mul_assoc]
  -- the best `u`
  obtain ⟨u, -, hu⟩ := exists_min_image (univ : Finset (ZMod p)) (fun u => (Coll u).card)
    univ_nonempty
  have hbest : p * (Coll u).card ≤ P.card := by
    calc p * (Coll u).card = ∑ _u' : ZMod p, (Coll u).card := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
      _ ≤ ∑ u' : ZMod p, (Coll u').card := sum_le_sum fun u' _ => hu u' (mem_univ _)
      _ ≤ P.card := hsumColl
  have himg : 2 * B.card ≤ 2 * (B.image (φ u)).card + (Coll u).card :=
    two_mul_card_le_image_add_collisions B (φ u)
  -- the translate of Ruzsa's set
  obtain ⟨R, hRcard, hR⟩ : ∃ R : Finset (ZMod p × ZMod g),
      R.card = g ∧ IsSidon (R : Set (ZMod p × ZMod g)) := by
    subst hg
    exact exists_ruzsa_sidon_prod
  obtain ⟨t, ht⟩ := ErdosSwarm.Erdos530.exists_card_mul_card_le_card_mul_card_filter_sub_mem
    (B.image (φ u)) R
  have hT : IsSidon (((B.image (φ u)).filter fun a => a - t ∈ R : Finset _) :
      Set (ZMod p × ZMod g)) := by
    intro a ha c hc' b hb d hd h
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    have hc'' := (mem_filter.mp (mem_coe.mp hc')).2
    have hd' := (mem_filter.mp (mem_coe.mp hd)).2
    have h' : (a - t) + (b - t) = (c - t) + (d - t) := by
      rw [sub_add_sub_comm, sub_add_sub_comm, h]
    rcases hR _ ha' _ hc'' _ hb' _ hd' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨sub_left_injective h1, sub_left_injective h2⟩
    · exact Or.inr ⟨sub_left_injective h1, sub_left_injective h2⟩
  obtain ⟨S, hSB, hS, hScard⟩ := ErdosSwarm.Erdos530PrimeField.exists_sidon_of_image_sidon B (φ u)
    (hφ u) _ (filter_subset _ _) hT
  refine ⟨S, hSB, hS, ?_⟩
  rw [Fintype.card_prod, ZMod.card, ZMod.card, hRcard, ← hScard] at ht
  have himgS : (B.image (φ u)).card ≤ p * S.card := by
    have h : g * (B.image (φ u)).card ≤ g * (p * S.card) := by
      calc g * (B.image (φ u)).card = (B.image (φ u)).card * g := mul_comm _ _
        _ ≤ p * g * S.card := ht
        _ = g * (p * S.card) := by ring
    exact Nat.le_of_mul_le_mul_left h hg0
  have hLg : L + g - 1 = L + p - 2 := by omega
  rw [← hLg]
  calc 2 * p * g * B.card = p * g * (2 * B.card) := by ring
    _ ≤ p * g * (2 * (B.image (φ u)).card + (Coll u).card) := Nat.mul_le_mul_left _ himg
    _ = 2 * p * g * (B.image (φ u)).card + g * (p * (Coll u).card) := by ring
    _ ≤ 2 * p * g * (p * S.card) + g * P.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ himgS) (Nat.mul_le_mul_left _ hbest)
    _ ≤ 2 * p * g * (p * S.card) + B.card * ((B.image x).card - 1) * (L + g - 1) :=
        Nat.add_le_add_left hP _
    _ = 2 * p ^ 2 * g * S.card + B.card * ((B.image x).card - 1) * (L + g - 1) := by ring

/-- Inequality (3) of Theorem 2 for integer row labels that are distinct modulo `p`. -/
theorem exists_sidon_subset_of_int_rows {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hx : ∀ a ∈ B, ∀ b ∈ B, (x a : ZMod p) = (x b : ZMod p) → x a = x b)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      2 * p * (p - 1) * B.card ≤
        2 * p ^ 2 * (p - 1) * S.card + B.card * ((B.image x).card - 1) * (L + p - 2) := by
  classical
  have hcard : (B.image fun a => (x a : ZMod p)).card = (B.image x).card := by
    have himage : (B.image fun a => (x a : ZMod p)) =
        (B.image x).image fun n : ℤ => (n : ZMod p) := by
      rw [image_image]
      rfl
    rw [himage]
    refine card_image_of_injOn ?_
    intro m hm n hn hmn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hm)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hn)
    exact hx a ha b hb hmn
  have h := exists_sidon_subset_of_rows B (fun a => (x a : ZMod p)) j L hL hj
    (fun a ha b hb hab => hinj a ha b hb (hx a ha b hb hab))
    (fun a ha b hb c hc d hd habcd => by
      obtain ⟨h1, h2⟩ := hsum a ha b hb c hc d hd habcd
      refine ⟨?_, h2⟩
      have := congrArg (fun n : ℤ => (n : ZMod p)) h1
      simpa using this)
  rwa [hcard] at h

/-- **Inequality (3) of Theorem 2** in the note's form: with `N = |B|` points in `k` rows whose
integer labels are distinct modulo the prime `p`, and offsets below `L ≤ p * (p - 1)`, there is a
Sidon subset of size at least `(N / p) * (1 - (k - 1) * (L + p - 2) / (2 * p * (p - 1)))`. -/
theorem exists_sidon_subset_real_of_int_rows {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hx : ∀ a ∈ B, ∀ b ∈ B, (x a : ZMod p) = (x b : ZMod p) → x a = x b)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      ((B.card : ℝ) / p) *
          (1 - (((B.image x).card : ℝ) - 1) * ((L : ℝ) + p - 2) / (2 * p * ((p : ℝ) - 1))) ≤
        S.card := by
  classical
  obtain ⟨S, hSB, hS, hcard⟩ := exists_sidon_subset_of_int_rows B x j L hL hj hx hinj hsum
  refine ⟨S, hSB, hS, ?_⟩
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hk : 1 ≤ (B.image x).card := Finset.card_pos.mpr (hne.image x)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast [Nat.cast_pred hp.pos, Nat.cast_pred hk, Nat.cast_sub (show 2 ≤ L + p by omega)]
    at hreal
  have hD : (0 : ℝ) < 2 * (p : ℝ) ^ 2 * (p - 1) := by positivity
  have hrew : (B.card : ℝ) / p *
      (1 - (((B.image x).card : ℝ) - 1) * (L + p - 2) / (2 * p * (p - 1))) =
      (2 * p * (p - 1) * B.card - B.card * (((B.image x).card : ℝ) - 1) * (L + p - 2)) /
        (2 * (p : ℝ) ^ 2 * (p - 1)) := by
    field_simp
  rw [hrew, div_le_iff₀ hD]
  linarith

end ErdosSwarm.Erdos530RowProjection
