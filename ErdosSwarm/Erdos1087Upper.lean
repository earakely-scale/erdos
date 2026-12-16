import FormalConjectures.ErdosProblems.«1087»
import ErdosSwarm.Erdos652Product

/-!
# `f(n) ≪ n^{7/2}` (Erdős #1087, `variants.upper`, Erdős–Purdy)

Formal Conjectures' `Erdos1087.f n` is the largest number of degenerate four-point subsets of an
`n`-point set in the plane, a four-point set being degenerate when two of its six distances are
equal. Erdős and Purdy proved `f(n) ≪ n^{7/2}`. We prove `f(n)² ≤ 16 n⁷`.

* A degenerate four-set `S` has ordered pairs `(x, y)`, `(z, w)` of distinct points at the same
  distance that are not the same unordered pair (`exists_pairs`), since 12 ordered pairs take at
  most 5 values. If the two pairs share a point, `S` is an isosceles triple `(a; b, c)`
  (`|ab| = |ac|`, `b ≠ c`) plus one more point of `P`. Otherwise `S = {x, y, z, w}`.
* Kővári–Sós–Turán double counting (`sq_card_le`): if a relation `R ⊆ A × B` has every two
  distinct `a, a'` sharing at most `K` neighbours, then `E² ≤ |B| (E + |A|² K)`, where `E = |R|`.
  Two circles with distinct centres meet in at most two points
  (`ErdosSwarm.Erdos652.card_le_two_of_dist_eq`). With `A = P`, `B = P × P` this bounds the
  isosceles triples by `T² ≤ 4n⁵`. With `A = B = P` it bounds the ordered pairs at any one
  distance by `M² ≤ 4n³`, so the pairs of pairs at equal distances number `Q`, with `Q² ≤ 4n⁷`.
* Hence `degenerateCount P ≤ nT + Q` and `f(n)² ≤ 16 n⁷`, that is, `f(n) ≤ 4 n^{7/2}`.
-/

namespace ErdosSwarm.Erdos1087

open scoped EuclideanGeometry
open Finset Filter Asymptotics

/-- Kővári–Sós–Turán double counting. If every two distinct `a, a' ∈ A` have at most `K` common
`R`-neighbours in `B`, then `E² ≤ |B| (E + |A|² K)`, where `E` is the number of related pairs. -/
theorem sq_card_le {α β : Type*} [DecidableEq α] (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] (K : ℕ)
    (hK : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → #{b ∈ B | R a b ∧ R a' b} ≤ K) :
    #{x ∈ A ×ˢ B | R x.1 x.2} ^ 2 ≤ #B * (#{x ∈ A ×ˢ B | R x.1 x.2} + #A * #A * K) := by
  set E := #{x ∈ A ×ˢ B | R x.1 x.2} with hE
  have hE1 : E = ∑ b ∈ B, #{a ∈ A | R a b} := by
    rw [hE, card_filter, sum_product_right]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  have hE2 : E = ∑ a ∈ A, #{b ∈ B | R a b} := by
    rw [hE, card_filter, sum_product]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  have hsq : ∑ b ∈ B, #{a ∈ A | R a b} ^ 2 =
      ∑ a ∈ A, ∑ a' ∈ A, #{b ∈ B | R a b ∧ R a' b} := by
    simp_rw [card_filter, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  have hrow : ∀ a ∈ A, ∑ a' ∈ A, #{b ∈ B | R a b ∧ R a' b} ≤ #{b ∈ B | R a b} + #A * K := by
    intro a ha
    rw [← add_sum_erase _ _ ha]
    have h1 : #{b ∈ B | R a b ∧ R a b} = #{b ∈ B | R a b} := by simp only [and_self]
    have h2 : ∑ a' ∈ A.erase a, #{b ∈ B | R a b ∧ R a' b} ≤ #A * K := by
      calc ∑ a' ∈ A.erase a, #{b ∈ B | R a b ∧ R a' b}
          ≤ ∑ _a' ∈ A.erase a, K := sum_le_sum fun a' ha' =>
            hK a ha a' (mem_of_mem_erase ha') (ne_of_mem_erase ha').symm
        _ = #(A.erase a) * K := by rw [sum_const, smul_eq_mul]
        _ ≤ #A * K := Nat.mul_le_mul_right _ (card_erase_le)
    omega
  have hsum : ∑ b ∈ B, #{a ∈ A | R a b} ^ 2 ≤ E + #A * #A * K := by
    rw [hsq]
    calc ∑ a ∈ A, ∑ a' ∈ A, #{b ∈ B | R a b ∧ R a' b}
        ≤ ∑ a ∈ A, (#{b ∈ B | R a b} + #A * K) := sum_le_sum hrow
      _ = E + #A * #A * K := by rw [sum_add_distrib, ← hE2, sum_const, smul_eq_mul, mul_assoc]
  calc E ^ 2 = (∑ b ∈ B, #{a ∈ A | R a b}) ^ 2 := by rw [← hE1]
    _ ≤ #B * ∑ b ∈ B, #{a ∈ A | R a b} ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ #B * (E + #A * #A * K) := Nat.mul_le_mul_left _ hsum

/-- From `E² ≤ N E + K`: either `E ≤ 2N` or `E² ≤ 2K`. -/
theorem le_or_sq_le {E N K : ℕ} (h : E ^ 2 ≤ N * E + K) : E ≤ 2 * N ∨ E ^ 2 ≤ 2 * K := by
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  nlinarith

/-- At a fixed distance `r`, the ordered pairs of distinct points of `P` at distance `r` number
`M` with `M² ≤ 4 n³`. -/
theorem sq_card_dist_le (P : Finset ℝ²) (r : ℝ) :
    #{x ∈ P ×ˢ P | x.1 ≠ x.2 ∧ dist x.1 x.2 = r} ^ 2 ≤ 4 * #P ^ 3 := by
  classical
  have key := sq_card_le P P (fun z w => z ≠ w ∧ dist z w = r) 2 (by
    intro z _ z' _ hzz'
    refine ErdosSwarm.Erdos652.card_le_two_of_dist_eq hzz' (r₁ := r) (r₂ := r) _ fun w hw => ?_
    simp only [mem_filter] at hw
    exact ⟨by rw [dist_comm]; exact hw.2.1.2, by rw [dist_comm]; exact hw.2.2.2⟩)
  set M := #{x ∈ P ×ˢ P | x.1 ≠ x.2 ∧ dist x.1 x.2 = r}
  set n := #P
  have hM : M ≤ n * n := by
    calc M ≤ #(P ×ˢ P) := card_filter_le _ _
      _ = n * n := card_product _ _
  rcases le_or_sq_le (N := n) (K := n * (n * n * 2)) (by nlinarith [key]) with h | h
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · have : M = 0 := by simpa [hn] using hM
      simp [this, hn]
    · have : M ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h 2
      nlinarith
  · nlinarith

/-- Isosceles triples `(a, (b, c))` of `P`: `b ≠ c` and `|ab| = |ac|`. -/
noncomputable def isosceles (P : Finset ℝ²) : Finset (ℝ² × (ℝ² × ℝ²)) :=
  {x ∈ P ×ˢ (P ×ˢ P) | x.2.1 ≠ x.2.2 ∧ dist x.1 x.2.1 = dist x.1 x.2.2}

/-- `T² ≤ 4 n⁵` for the number `T` of isosceles triples. -/
theorem sq_card_isosceles_le (P : Finset ℝ²) : #(isosceles P) ^ 2 ≤ 4 * #P ^ 5 := by
  classical
  have key := sq_card_le P (P ×ˢ P)
    (fun a bc => bc.1 ≠ bc.2 ∧ dist a bc.1 = dist a bc.2) (2 * #P) (by
    intro a _ a' _ haa'
    calc #{bc ∈ P ×ˢ P | (bc.1 ≠ bc.2 ∧ dist a bc.1 = dist a bc.2) ∧
          (bc.1 ≠ bc.2 ∧ dist a' bc.1 = dist a' bc.2)}
        ≤ #(P.biUnion fun b => ({c ∈ P | dist c a = dist b a ∧ dist c a' = dist b a'}).image
            fun c => (b, c)) := by
          refine card_le_card fun bc hbc => ?_
          simp only [mem_filter, mem_product] at hbc
          simp only [mem_biUnion, mem_image, mem_filter]
          refine ⟨bc.1, hbc.1.1, bc.2, ⟨hbc.1.2, ?_, ?_⟩, rfl⟩
          · rw [dist_comm, ← hbc.2.1.2, dist_comm]
          · rw [dist_comm, ← hbc.2.2.2, dist_comm]
      _ ≤ ∑ b ∈ P, #(({c ∈ P | dist c a = dist b a ∧ dist c a' = dist b a'}).image
            fun c => (b, c)) := card_biUnion_le
      _ ≤ ∑ _b ∈ P, 2 := sum_le_sum fun b _ => card_image_le.trans
            (ErdosSwarm.Erdos652.card_le_two_of_dist_eq haa' _ fun c hc => (mem_filter.1 hc).2)
      _ = 2 * #P := by rw [sum_const, smul_eq_mul, mul_comm])
  have hT : #(isosceles P) = #{x ∈ P ×ˢ (P ×ˢ P) | x.2.1 ≠ x.2.2 ∧ dist x.1 x.2.1 = dist x.1 x.2.2} :=
    rfl
  rw [card_product] at key
  rw [hT]
  set T := #{x ∈ P ×ˢ (P ×ˢ P) | x.2.1 ≠ x.2.2 ∧ dist x.1 x.2.1 = dist x.1 x.2.2}
  set n := #P
  have hTle : T ≤ n * (n * n) := by
    calc T ≤ #(P ×ˢ (P ×ˢ P)) := card_filter_le _ _
      _ = n * (n * n) := by rw [card_product, card_product]
  rcases le_or_sq_le (N := n * n) (K := n * n * (n * n * (2 * n))) (by nlinarith [key]) with h | h
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · have : T = 0 := by simpa [hn] using hTle
      simp [this, hn]
    · have : T ^ 2 ≤ (2 * (n * n)) ^ 2 := Nat.pow_le_pow_left h 2
      have hn5 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by norm_num)
      nlinarith
  · nlinarith

/-- Ordered pairs of ordered pairs of distinct points of `P` at equal distances. -/
noncomputable def equalPairs (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  {x ∈ P.offDiag ×ˢ P.offDiag | dist x.1.1 x.1.2 = dist x.2.1 x.2.2}

/-- `Q² ≤ 4 n⁷` for the number `Q` of equal-distance pairs of pairs. -/
theorem sq_card_equalPairs_le (P : Finset ℝ²) : #(equalPairs P) ^ 2 ≤ 4 * #P ^ 7 := by
  classical
  have hQ : #(equalPairs P) =
      ∑ p ∈ P.offDiag, #{x ∈ P ×ˢ P | x.1 ≠ x.2 ∧ dist x.1 x.2 = dist p.1 p.2} := by
    unfold equalPairs
    rw [card_filter, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [← card_filter]
    congr 1
    ext q
    simp only [mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4.symm⟩
  have hO : #P.offDiag ≤ #P * #P := by rw [offDiag_card]; omega
  rw [hQ]
  calc (∑ p ∈ P.offDiag, #{x ∈ P ×ˢ P | x.1 ≠ x.2 ∧ dist x.1 x.2 = dist p.1 p.2}) ^ 2
      ≤ #P.offDiag * ∑ p ∈ P.offDiag,
          #{x ∈ P ×ˢ P | x.1 ≠ x.2 ∧ dist x.1 x.2 = dist p.1 p.2} ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ #P.offDiag * ∑ _p ∈ P.offDiag, 4 * #P ^ 3 :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p _ => sq_card_dist_le P _)
    _ = #P.offDiag * #P.offDiag * (4 * #P ^ 3) := by rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ (#P * #P) * (#P * #P) * (4 * #P ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hO hO)
    _ = 4 * #P ^ 7 := by ring

/-- A degenerate four-set has two ordered pairs of distinct points at the same distance that are
not the same unordered pair. -/
theorem exists_pairs {S : Finset ℝ²} (hS : #S = 4) (h : Erdos1087.HasRepeatedDistance S) :
    ∃ p ∈ S.offDiag, ∃ q ∈ S.offDiag, dist p.1 p.2 = dist q.1 q.2 ∧ q ≠ p ∧ q ≠ p.swap := by
  classical
  by_contra! hne
  unfold Erdos1087.HasRepeatedDistance distinctDistances distanceSet at h
  have h12 : #S.offDiag = 12 := by rw [offDiag_card, hS]
  have hle := card_le_mul_card_image S.offDiag 2 (f := fun pair => dist pair.1 pair.2)
    (by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
      calc #{x ∈ S.offDiag | dist x.1 x.2 = dist p.1 p.2} ≤ #({p, p.swap} : Finset _) := by
            refine card_le_card fun q hq => ?_
            obtain ⟨hq, hd⟩ := mem_filter.1 hq
            by_cases hqp : q = p
            · simp [hqp]
            · simp [hne p hp q hq hd.symm hqp]
        _ ≤ 2 := card_le_two)
  rw [hS] at h
  have : (4 : ℕ).choose 2 = 6 := by decide
  omega

open scoped Classical in
/-- Every degenerate four-subset of `P` is `{a, b, c, t}` for an isosceles triple `(a; b, c)` of
`P` and `t ∈ P`, or `{x, y, z, w}` for a pair of pairs at equal distances. -/
theorem degenerate_subset (P : Finset ℝ²) :
    {S ∈ P.powersetCard 4 | Erdos1087.HasRepeatedDistance S} ⊆
      ((isosceles P ×ˢ P).image fun u => insert u.2 {u.1.1, u.1.2.1, u.1.2.2}) ∪
        ((equalPairs P).image fun v => {v.1.1, v.1.2, v.2.1, v.2.2}) := by
  classical
  intro S hS
  obtain ⟨hS4, hrep⟩ := mem_filter.1 hS
  obtain ⟨hSP, hcard⟩ := mem_powersetCard.1 hS4
  obtain ⟨⟨x, y⟩, hp, ⟨z, w⟩, hq, hd, hqp, hqs⟩ := exists_pairs hcard hrep
  simp only [mem_offDiag] at hp hq
  simp only [ne_eq, Prod.mk.injEq, Prod.swap_prod_mk, not_and] at hqp hqs hd
  obtain ⟨hx, hy, hxy⟩ := hp
  obtain ⟨hz, hw, hzw⟩ := hq
  -- the isosceles case: `(a; b, c)` with all three in `S`
  have iso : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → b ≠ c → dist a b = dist a c →
      S ∈ (isosceles P ×ˢ P).image fun u => insert u.2 {u.1.1, u.1.2.1, u.1.2.2} := by
    intro a b c ha hb hc hbc habc
    have hab : a ≠ b := by
      rintro rfl
      rw [dist_self, eq_comm, dist_eq_zero] at habc
      exact hbc habc
    have hac : a ≠ c := by
      rintro rfl
      rw [dist_self, dist_eq_zero] at habc
      exact hbc habc.symm
    have h3 : #({a, b, c} : Finset ℝ²) = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have hsub : ({a, b, c} : Finset ℝ²) ⊆ S := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    obtain ⟨t, htS, htn⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := S)
      (by rw [h3, hcard]; norm_num)
    refine mem_image.2 ⟨((a, (b, c)), t), ?_, ?_⟩
    · refine mem_product.2 ⟨?_, hSP htS⟩
      simp only [isosceles, mem_filter, mem_product]
      exact ⟨⟨hSP ha, hSP hb, hSP hc⟩, hbc, habc⟩
    · refine eq_of_subset_of_card_le ?_ ?_
      · intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      · rw [hcard, card_insert_of_notMem htn, h3]
  by_cases hzx : z = x
  · subst hzx
    exact mem_union_left _ (iso z y w hz hy hw (fun h => hqp rfl h.symm) hd)
  by_cases hzy : z = y
  · subst hzy
    refine mem_union_left _ (iso z x w hz hx hw (fun h => hqs rfl h.symm) ?_)
    rw [dist_comm]; exact hd
  by_cases hwx : w = x
  · subst hwx
    refine mem_union_left _ (iso w y z hw hy hz (fun h => hqs h.symm rfl) ?_)
    rw [hd, dist_comm]
  by_cases hwy : w = y
  · subst hwy
    refine mem_union_left _ (iso w x z hw hx hz (fun h => hqp h.symm rfl) ?_)
    rw [dist_comm, hd, dist_comm]
  refine mem_union_right _ (mem_image.2 ⟨((x, y), (z, w)), ?_, ?_⟩)
  · simp only [equalPairs, mem_filter, mem_product, mem_offDiag]
    exact ⟨⟨⟨hSP hx, hSP hy, hxy⟩, hSP hz, hSP hw, hzw⟩, hd⟩
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · rw [hcard, card_insert_of_notMem (by simp [hxy, Ne.symm hzx, Ne.symm hwx]),
        card_insert_of_notMem (by simp [Ne.symm hzy, Ne.symm hwy]), card_pair hzw]

/-- `degenerateCount P ≤ n T + Q`, hence `degenerateCount P ^ 2 ≤ 16 n⁷`. -/
theorem sq_degenerateCount_le (P : Finset ℝ²) :
    Erdos1087.degenerateCount P ^ 2 ≤ 16 * #P ^ 7 := by
  classical
  have hD : Erdos1087.degenerateCount P ≤ #(isosceles P) * #P + #(equalPairs P) := by
    unfold Erdos1087.degenerateCount
    calc #{S ∈ P.powersetCard 4 | Erdos1087.HasRepeatedDistance S}
        ≤ #(((isosceles P ×ˢ P).image fun u => insert u.2 {u.1.1, u.1.2.1, u.1.2.2}) ∪
            ((equalPairs P).image fun v => {v.1.1, v.1.2, v.2.1, v.2.2})) := by
          convert card_le_card (degenerate_subset P)
      _ ≤ #((isosceles P ×ˢ P).image fun u => insert u.2 {u.1.1, u.1.2.1, u.1.2.2}) +
            #((equalPairs P).image fun v => {v.1.1, v.1.2, v.2.1, v.2.2}) := card_union_le _ _
      _ ≤ #(isosceles P ×ˢ P) + #(equalPairs P) := add_le_add card_image_le card_image_le
      _ = #(isosceles P) * #P + #(equalPairs P) := by rw [card_product]
  have hT := sq_card_isosceles_le P
  have hQ := sq_card_equalPairs_le P
  set T := #(isosceles P)
  set Q := #(equalPairs P)
  set n := #P
  set D := Erdos1087.degenerateCount P
  have h1 : D ^ 2 ≤ (T * n + Q) ^ 2 := Nat.pow_le_pow_left hD 2
  have h2 : (T * n + Q) ^ 2 ≤ 2 * ((T * n) ^ 2 + Q ^ 2) := by
    nlinarith [sq_nonneg ((T * n : ℤ) - Q)]
  have h3 : (T * n) ^ 2 ≤ 4 * n ^ 7 := by
    calc (T * n) ^ 2 = T ^ 2 * n ^ 2 := by ring
      _ ≤ 4 * n ^ 5 * n ^ 2 := Nat.mul_le_mul_right _ hT
      _ = 4 * n ^ 7 := by ring
  omega

/-- `f(n)² ≤ 16 n⁷`. -/
theorem sq_f_le (n : ℕ) : Erdos1087.f n ^ 2 ≤ 16 * n ^ 7 := by
  unfold Erdos1087.f
  set s := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ Erdos1087.degenerateCount P = m}
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, csSup_empty]; simp
  · have hb : BddAbove s := ⟨16 * n ^ 7, by
      rintro m ⟨P, hP, rfl⟩
      exact (Nat.le_self_pow (by norm_num) _).trans (hP ▸ sq_degenerateCount_le P)⟩
    obtain ⟨P, hP, hm⟩ := Nat.sSup_mem hs hb
    rw [← hm, ← hP]
    exact sq_degenerateCount_le P

/-- `f(n) ≤ 4 n^{7/2}`. -/
theorem f_le (n : ℕ) : (Erdos1087.f n : ℝ) ≤ 4 * (n : ℝ) ^ (7 / 2 : ℝ) := by
  have h := sq_f_le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hR : (Erdos1087.f n : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hpow]
    exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hn _)) (by norm_num)).1 hR

/-- Erdős–Purdy: `f(n) ≪ n^{7/2}`. -/
theorem erdos_1087_upper :
    (fun n : ℕ ↦ (Erdos1087.f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (7 / 2 : ℝ) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact f_le n

end ErdosSwarm.Erdos1087
