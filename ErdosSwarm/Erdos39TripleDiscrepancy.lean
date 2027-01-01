import ErdosSwarm.Erdos39GreedyWindows

/-!
# The outputs of ordered triples cannot be uniform

Cut the inputs at 1250, 2500, 3750 and 5001 in units of N/10000.
Almost uniform coverage would force very few inputs past 5001 (overflow),
but many in (3750, 5001] (to reach the top eighth). Two inputs from any one
of the first three bins and one from the fourth would then overfill
(3750, 6252], even allowing for the small discrepancy.
-/

namespace ErdosSwarm.Erdos39
namespace TripleBounds

open Finset

private def mixed (A B : Finset ℕ) :=
  ((A ×ˢ (A ×ˢ B)) ∪ (A ×ˢ (B ×ˢ A))) ∪ (B ×ˢ (A ×ˢ A))

private theorem mixed_le (A B : Finset ℕ) :
    (mixed A B).card ≤ 3 * A.card ^ 2 * B.card := by
  unfold mixed
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans_eq ?_)
  simp only [card_product]
  ring

private theorem mixed_eq {A B : Finset ℕ} (h : Disjoint A B) :
    (mixed A B).card = 3 * A.card ^ 2 * B.card := by
  have no := disjoint_left.mp h
  unfold mixed
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_product]
    ring
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      no (mem_product.mp (mem_product.mp h₁).2).1 (mem_product.mp (mem_product.mp h₂).2).1
  · refine disjoint_left.mpr fun t ht hg => ?_
    rcases mem_union.mp ht with ha | ha <;> exact no (mem_product.mp ha).1 (mem_product.mp hg).1

private theorem prefix_le (S : Finset ℕ) (u : ℕ) :
    windowCount S (Icc 1 u) ≤ #{x ∈ S | x ≤ u} ^ 3 := by
  let A := S.filter fun x => x ≤ u
  have e : (A ×ˢ (A ×ˢ A)).card = A.card ^ 3 := by simp only [card_product]; ring
  refine le_trans (card_le_card ?_) e.le
  rintro ⟨x, y, z⟩ ht
  obtain ⟨h, hval⟩ := mem_filter.mp ht
  simp only [mem_product] at h
  have hu : x + y + z - 2 * min x (min y z) ≤ u := (mem_Icc.mp hval).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h.1, show x ≤ u by omega⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨h.2.1, show y ≤ u by omega⟩,
      mem_filter.mpr ⟨h.2.2, show z ≤ u by omega⟩⟩⟩

private theorem room {S W : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (h : ∀ t ∈ T, t ∈ S ×ˢ (S ×ˢ S) ∧ tripleOutput t ∉ W) :
    T.card + windowCount S W ≤ S.card ^ 3 := by
  let V := (S ×ˢ (S ×ˢ S)).filter fun t => tripleOutput t ∈ W
  have d : Disjoint T V := disjoint_left.mpr fun _ ht hv => (h _ ht).2 (mem_filter.mp hv).2
  change T.card + V.card ≤ _
  rw [← card_union_of_disjoint d]
  exact (card_le_card (union_subset (fun _ ht => (h _ ht).1) (filter_subset _ _))).trans_eq
    (by simp only [card_product]; ring)

private theorem overflow (S : Finset ℕ) (m : ℕ) :
    #{x ∈ S | x ≤ 2 * m} * #{x ∈ S | 5001 * m < x} ^ 2 +
      windowCount S (Icc 1 (10000 * m)) ≤ S.card ^ 3 := by
  let L := S.filter fun x => x ≤ 2 * m
  let Z := S.filter fun x => 5001 * m < x
  have eq : (L ×ˢ (Z ×ˢ Z)).card = L.card * Z.card ^ 2 := by rw [card_product, card_product, sq]
  rw [← show (L ×ˢ (Z ×ˢ Z)).card = _ from eq]
  apply room
  rintro ⟨x, y, z⟩ ht
  simp only [L, Z, mem_product, mem_filter] at ht
  exact ⟨mem_product.mpr ⟨ht.1.1, mem_product.mpr ⟨ht.2.1.1, ht.2.2.1⟩⟩, fun h =>
    (show 10000 * m < x + y + z - 2 * min x (min y z) by omega).not_ge (mem_Icc.mp h).2⟩

private def bin (S : Finset ℕ) (u v : ℕ) :=
  S.filter fun x => u < x ∧ x ≤ v

private theorem top_le (S : Finset ℕ) (m : ℕ) :
    windowCount S (Ioc (8752 * m) (10000 * m)) ≤
      3 * S.card ^ 2 * #{x ∈ S | 5001 * m < x} +
      3 * (bin S (3750 * m) (5001 * m)).card ^ 2 * #{x ∈ S | x ≤ 1250 * m} := by
  let A := S.filter fun x => x ≤ 1250 * m
  let B := bin S (3750 * m) (5001 * m)
  let Z := S.filter fun x => 5001 * m < x
  refine (card_le_card ?_).trans ((card_union_le (mixed S Z) (mixed B A)).trans
    (Nat.add_le_add (mixed_le S Z) (mixed_le B A)))
  rintro ⟨x, y, z⟩ h
  obtain ⟨ht, hv⟩ := mem_filter.mp h
  have he : 8752 * m < x + y + z - 2 * min x (min y z) := (mem_Ioc.mp hv).1
  simp only [mem_product] at ht
  obtain ⟨hx, hy, hz⟩ := ht
  simp only [mixed, A, B, bin, Z, mem_union, mem_product, mem_filter, hx, hy, hz, true_and,
    and_true, and_self]
  omega

private def mid (m : ℕ) := Ioc (3750 * m) (6252 * m)

-- Peel off one short bin U. A pair in U and one point in the fourth bin
-- land in the middle, separately from triples using only the remaining bins.
private theorem peel {S U V B : Finset ℕ} {m v : ℕ}
    (bound : v ≤ 3750 * m)
    (hu : ∀ x ∈ U, x ∈ S ∧ x ≤ v ∧ v ≤ x + 1250 * m)
    (hv : ∀ x ∈ V, x ∈ S ∧ v < x)
    (hb : ∀ x ∈ B, x ∈ V ∧ 3750 * m < x ∧ x ≤ 5001 * m) :
    3 * U.card ^ 2 * B.card + windowCount V (mid m) ≤ windowCount S (mid m) := by
  have no {x} (hx : x ∈ U) (h : x ∈ V) : False :=
    (hv _ h).2.not_ge (hu _ hx).2.1
  have hUB : Disjoint U B := disjoint_left.mpr fun _ hx h => no hx (hb _ h).1
  let R := (V ×ˢ (V ×ˢ V)).filter fun t => tripleOutput t ∈ mid m
  have d : Disjoint (mixed U B) R := by
    refine disjoint_left.mpr fun t ht hr => ?_
    have h := mem_product.mp (mem_filter.mp hr).1
    rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht <;> exact no (mem_product.mp ht).1 h.1
    · exact no (mem_product.mp (mem_product.mp ht).2).1 (mem_product.mp h.2).1
  rw [← mixed_eq hUB]
  change (mixed U B).card + R.card ≤ _
  rw [← card_union_of_disjoint d]
  apply card_le_card
  rintro ⟨x, y, z⟩ ht
  rcases mem_union.mp ht with ht | ht
  · have hs {w} (hw : w ∈ B) := And.intro (hv w (hb w hw).1).1 (hb w hw).2
    simp only [mixed, mem_union, mem_product] at ht
    rcases ht with (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩) | ⟨h₁, h₂, h₃⟩
    · obtain ⟨a, ax, xa⟩ := hu x h₁
      obtain ⟨b, ay, ya⟩ := hu y h₂
      obtain ⟨c, az, za⟩ := hs h₃
      exact mem_filter.mpr ⟨by simp [a, b, c], mem_Ioc.mpr (by simp only [tripleOutput]; omega)⟩
    · obtain ⟨a, ax, xa⟩ := hu x h₁
      obtain ⟨b, ay, ya⟩ := hs h₂
      obtain ⟨c, az, za⟩ := hu z h₃
      exact mem_filter.mpr ⟨by simp [a, b, c], mem_Ioc.mpr (by simp only [tripleOutput]; omega)⟩
    · obtain ⟨a, ax, xa⟩ := hs h₁
      obtain ⟨b, ay, ya⟩ := hu y h₂
      obtain ⟨c, az, za⟩ := hu z h₃
      exact mem_filter.mpr ⟨by simp [a, b, c], mem_Ioc.mpr (by simp only [tripleOutput]; omega)⟩
  · obtain ⟨h, e⟩ := mem_filter.mp ht
    obtain ⟨a, bc⟩ := mem_product.mp h
    obtain ⟨b, c⟩ := mem_product.mp bc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hv _ a).1, mem_product.mpr ⟨(hv _ b).1, (hv _ c).1⟩⟩, e⟩

private theorem fourth (S : Finset ℕ) (m : ℕ) :
    (bin S (3750 * m) (5001 * m)).card ^ 3 ≤
      windowCount (S.filter fun x => 3750 * m < x) (mid m) := by
  let B := bin S (3750 * m) (5001 * m)
  have e : B.card ^ 3 = (B ×ˢ (B ×ˢ B)).card := by simp only [card_product]; ring
  rw [e]
  apply card_le_card
  rintro ⟨x, y, z⟩ ht
  simp only [B, bin, mem_product, mem_filter] at ht
  apply mem_filter.mpr
  exact ⟨by simp only [mem_product, mem_filter]; tauto,
    mem_Ioc.mpr (by simp only [tripleOutput]; omega)⟩

private def above (S : Finset ℕ) (v : ℕ) := S.filter fun x => v < x

private theorem peel_bin (S : Finset ℕ) (m u v : ℕ) (huv : u ≤ v)
    (hv : v ≤ 3750 * m) (hw : v ≤ u + 1250 * m) :
    3 * (bin S u v).card ^ 2 * (bin S (3750 * m) (5001 * m)).card +
      windowCount (above S v) (mid m) ≤ windowCount (above S u) (mid m) := by
  apply peel hv
  · intro x hx
    obtain ⟨h, a, b⟩ := mem_filter.mp hx
    exact ⟨mem_filter.mpr ⟨h, a⟩, b, hw.trans (Nat.add_le_add_right a.le _)⟩
  · intro x hx
    obtain ⟨h, a⟩ := mem_filter.mp hx
    exact ⟨mem_filter.mpr ⟨h, huv.trans_lt a⟩, a⟩
  · intro x hx
    obtain ⟨h, a, b⟩ := mem_filter.mp hx
    exact ⟨mem_filter.mpr ⟨h, hv.trans_lt a⟩, a, b⟩

private theorem middle_le (S : Finset ℕ) (m : ℕ) :
    let a := #{x ∈ S | x ≤ 1250 * m}
    let p := (bin S (1250 * m) (2500 * m)).card
    let q := (bin S (2500 * m) (3750 * m)).card
    let b := (bin S (3750 * m) (5001 * m)).card
    3 * (a ^ 2 + p ^ 2 + q ^ 2) * b + b ^ 3 +
      windowCount S (Icc 1 (10000 * m) \ mid m) ≤ S.card ^ 3 := by
  have h₁ : 3 * #{x ∈ S | x ≤ 1250 * m} ^ 2 * (bin S (3750 * m) (5001 * m)).card +
      windowCount (above S (1250 * m)) (mid m) ≤ windowCount S (mid m) := by
    apply peel (v := 1250 * m) (by omega)
    · intro x hx
      obtain ⟨h, hx⟩ := mem_filter.mp hx
      exact ⟨h, hx, Nat.le_add_left _ _⟩
    · exact fun _ h => mem_filter.mp h
    · intro x hx
      obtain ⟨h, a, b⟩ := mem_filter.mp hx
      exact ⟨mem_filter.mpr ⟨h, lt_of_le_of_lt (by omega : 1250 * m ≤ 3750 * m) a⟩, a, b⟩
  have h₂ := peel_bin S m (1250 * m) (2500 * m) (by omega) (by omega) (by omega)
  have h₃ := peel_bin S m (2500 * m) (3750 * m) (by omega) le_rfl (by omega)
  have h₄ := fourth S m
  have h₅ : windowCount S (mid m) + windowCount S (Icc 1 (10000 * m) \ mid m) ≤ S.card ^ 3 := by
    apply room
    intro t ht
    exact ⟨(mem_filter.mp ht).1, fun h => (mem_sdiff.mp h).2 (mem_filter.mp ht).2⟩
  dsimp only
  unfold above at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, h₄, h₅]

private theorem split_bin (S : Finset ℕ) {u v : ℕ} (h : u ≤ v) :
    (bin S u v).card + (above S v).card = (above S u).card := by
  have e : (above S u).filter (fun x => x ≤ v) = bin S u v := by
    ext
    simp [above, bin, and_assoc]
  have f : (above S u).filter (fun x => ¬ x ≤ v) = above S v := by
    ext x
    simp only [above, mem_filter, not_le]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, h.trans_lt hx.2⟩, hx.2⟩⟩
  rw [← e, ← f, card_filter_add_card_filter_not]

private theorem mass (S : Finset ℕ) (m : ℕ) :
    #{x ∈ S | x ≤ 1250 * m} + (bin S (1250 * m) (2500 * m)).card +
      (bin S (2500 * m) (3750 * m)).card + (bin S (3750 * m) (5001 * m)).card +
      #{x ∈ S | 5001 * m < x} = S.card := by
  simp only [add_assoc]
  rw [← show above S (5001 * m) = S.filter (fun x => 5001 * m < x) from rfl,
    split_bin S (by omega), split_bin S (by omega),
    split_bin S (by omega)]
  simpa only [above, not_le] using card_filter_add_card_filter_not (s := S) (fun x => x ≤ 1250 * m)

-- Here a, p, q and b count the four consecutive bins, and z is the rest.
-- Squaring 3a²b gives (3a³)(3ab²), so the lower bound on 3ab² from the
-- top window makes an upper bound on 3a²b into an upper bound on a.
-- Alternate this with lower bounds on b, then use p² + q² ≥ (p + q)²/2.
private theorem impossible {k a p q b z : ℕ} (hk : 0 < k) (tot : a + p + q + b + z = k)
    (ha : 499 * k ≤ 1000 * a) (hz : 20000 * z ≤ k)
    (top : 1246 * k ^ 3 ≤ 30000 * b ^ 2 * a)
    (mid : 10000 * (3 * (a ^ 2 + p ^ 2 + q ^ 2) * b + b ^ 3) ≤ 2503 * k ^ 3) : False := by
  have hk₃ : 0 < k ^ 3 := by positivity
  have hk₆ : 0 < k ^ 6 := by positivity
  have core : 3 * 1246 * a ^ 3 * k ^ 3 ≤ 10000 * (3 * a ^ 2 * b) ^ 2 := by
    linarith only [Nat.mul_le_mul_left (3 * a ^ 3) top]
  have main : 10000 * (3 * a ^ 2 * b + b ^ 3) ≤ 2503 * k ^ 3 := by
    linarith only [mid, Nat.zero_le (p ^ 2 * b), Nat.zero_le (q ^ 2 * b)]
  have a₁ : 1000 * a ≤ 560 * k := by
    by_contra! h
    have up : 10000 * (3 * a ^ 2 * b) ≤ 2503 * k ^ 3 := by linarith only [main, Nat.zero_le (b ^ 3)]
    linarith only [core, Nat.pow_le_pow_left up 2,
      Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left h.le 3), hk₆]
  have b₁ : 272 * k ≤ 1000 * b := by
    by_contra! h
    linarith only [top, Nat.mul_le_mul (Nat.pow_le_pow_left h.le 2) a₁, hk₃]
  have a₂ : 1000 * a ≤ 522 * k := by
    by_contra! h
    have up : 10000 * (3 * a ^ 2 * b) ≤ 2302 * k ^ 3 := by
      linarith only [main, Nat.pow_le_pow_left b₁ 3, hk₃]
    linarith only [core, Nat.pow_le_pow_left up 2,
      Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left h.le 3), hk₆]
  have b₂ : 282 * k ≤ 1000 * b := by
    by_contra! h
    linarith only [top, Nat.mul_le_mul (Nat.pow_le_pow_left h.le 2) a₂, hk₃]
  have b₃ : 1000 * b ≤ 300 * k := by
    by_contra! h
    linarith only [main, Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) h.le,
      Nat.pow_le_pow_left h.le 3, hk₃]
  have high : 2155 * k ^ 3 ≤ 10000 * (3 * a ^ 2 * b) := by
    by_contra! h
    linarith only [core, Nat.pow_le_pow_left h.le 2,
      Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left ha 3), hk₆]
  have remn : 177 * k ≤ 1000 * (p + q) := by omega
  have cauchy : (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg ((p : ℤ) - q)]
  linarith only [mid, high, Nat.pow_le_pow_left b₂ 3, hk₃,
    Nat.mul_le_mul ((Nat.pow_le_pow_left remn 2).trans
      (show (1000 * (p + q)) ^ 2 ≤ 1000 ^ 2 * (2 * (p ^ 2 + q ^ 2)) by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ cauchy)) b₂]

end TripleBounds

open Finset TripleBounds

/-- Some window receives strictly less than its uniform share of ordered
triples by more than one part in ten billion of all triples. The displayed
inequality clears denominators for a target interval of length 10000m.
This requires neither a Sidon hypothesis nor any bound on the inputs. -/
theorem exists_deficient_window (S : Finset ℕ) (hs : 0 < S.card) (m : ℕ) (hm : 0 < m) :
    ∃ W ⊆ Icc 1 (10000 * m),
      m * (10 ^ 10 * windowCount S W + S.card ^ 3) < 10 ^ 6 * W.card * S.card ^ 3 := by
  by_contra! h
  have lower {W : Finset ℕ} {j : ℕ} (hw : W ⊆ Icc 1 (10000 * m)) (e : W.card = j * m) :
      10 ^ 6 * j * S.card ^ 3 ≤ 10 ^ 10 * windowCount S W + S.card ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    refine le_trans ?_ (h W hw)
    rw [e]
    exact le_of_eq (by ring)
  have pre (j : ℕ) (hj : j ≤ 10000) :
      10 ^ 6 * j * S.card ^ 3 ≤ 10 ^ 10 * #{x ∈ S | x ≤ j * m} ^ 3 + S.card ^ 3 := by
    have sub : Icc 1 (j * m) ⊆ Icc 1 (10000 * m) :=
      Icc_subset_Icc le_rfl (Nat.mul_le_mul_right m hj)
    exact (lower sub (by simp)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (prefix_le S (j * m))) _)
  have hk : 0 < S.card ^ 3 := by positivity
  have ha : 499 * S.card ≤ 1000 * #{x ∈ S | x ≤ 1250 * m} := by
    by_contra! hn
    linarith only [pre 1250 (by decide), Nat.pow_le_pow_left hn.le 3, hk]
  have hl : S.card ≤ 20 * #{x ∈ S | x ≤ 2 * m} := by
    by_contra! hn
    linarith only [pre 2 (by decide), Nat.pow_le_pow_left hn.le 3, hk]
  have whole := lower (W := Icc 1 (10000 * m)) (j := 10000) Subset.rfl (by simp)
  have hz : 20000 * #{x ∈ S | 5001 * m < x} ≤ S.card := by
    by_contra! hn
    linarith only [whole, overflow S m, Nat.mul_le_mul hl (Nat.pow_le_pow_left hn.le 2), hk]
  have top := lower (W := Ioc (8752 * m) (10000 * m)) (j := 1248)
    (by intro x hx; have := mem_Ioc.mp hx; apply mem_Icc.mpr; omega) (by rw [Nat.card_Ioc]; omega)
  have cut : mid m ⊆ Icc 1 (10000 * m) := by
    intro x hx
    have hh := mem_Ioc.mp hx
    apply mem_Icc.mpr
    omega
  have other := lower (W := Icc 1 (10000 * m) \ mid m) (j := 7498) sdiff_subset (by
    rw [card_sdiff_of_subset cut, Nat.card_Icc, mid, Nat.card_Ioc]
    omega)
  apply impossible hs (mass S m) ha hz
  · linarith only [top, top_le S m, Nat.mul_le_mul_left (S.card ^ 2) hz, hk]
  · have H := middle_le S m
    dsimp only at H
    linarith only [other, H, hk]

end ErdosSwarm.Erdos39
