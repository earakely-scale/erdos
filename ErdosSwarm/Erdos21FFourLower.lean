import ErdosSwarm.Erdos21Lower
import ErdosSwarm.Erdos21KFiveCovers
import ErdosSwarm.Erdos21FFour

/-!
# No Erdős–Lovász family of order four has eight members (Erdős #21)

Let `F` be an Erdős–Lovász family of order `4`. The greedy bound `Lower.greedy` gives `|F| ≥ 8`
and (`Lower.exists_deg`) a point `x` lying in at least three members. Suppose `|F| ≤ 8`. The
members avoiding `x` form a family `G` in which every set of at most two points misses a member,
so `|G| ≥ 5`, and hence `|F| = 8`, `x` lies in exactly three members `C₁, C₂, C₃` and `|G| = 5`.
No point lies in three members of `G`: the other two would meet in a point, giving a two-point
transversal of `G`. Label `G = {B₀, …, B₄}` and put `I y = {i | y ∈ B i}`, so `|I y| ≤ 2`.
Double counting the pairs `(y, k)` with `y ∈ B i ∩ B k`, `k ≠ i`, gives `|B i ∩ B j| = 1` for
`i ≠ j` and `|I y| = 2` for every `y ∈ B i`: the points of `⋃ G` are the edges of `K₅`.

For each `Cₘ`, the sets `I c` with `c ∈ Cₘ \ {x}` that are nonempty are edges and cover all five
vertices (each `B k` meets `Cₘ` away from `x`), so they form a three-edge cover `E Cₘ`. Given a
three-edge cover `D` meeting `E C₁`, `E C₂` and `E C₃`, the points `p e` with `I (p e) = e`,
`e ∈ D`, form a set of at most three points meeting every `B k` (as `D` covers `k`) and every `Cₘ`
(an edge in `D ∩ E Cₘ` is `I c` for some `c ∈ Cₘ`, and `p (I c) = c` since `|B i ∩ B j| = 1`).
This contradicts the Erdős–Lovász property, so `|F| ≥ 9` (`nine_le_card_of_covers`), given the
finite fact about three-edge covers of `K₅`.

That fact is `exists_kFiveCover_meeting_three` (`ErdosSwarm/Erdos21KFiveCovers.lean`), so
`nine_le_card` holds outright. With `f_four_le` this gives Tripathi's value `Erdos21.f 4 = 9`
(`f_four`).
-/

namespace ErdosSwarm.Erdos21.FourLower

open Finset

/-- The three-edge covers of `K₅`, written out (the set `ErdosSwarm.Erdos21.kFiveCovers`). -/
abbrev covers : Finset (Finset (Finset (Fin 5))) :=
  (((Finset.univ : Finset (Fin 5)).powersetCard 2).powersetCard 3).filter
    (fun C => C.biUnion id = Finset.univ)

/-- A set of at most `k` points missing every member avoiding `y` gives, with `y`, a set of at most
`k + 1` points. -/
theorem miss_filter (H : Finset (Finset ℕ)) (k y : ℕ)
    (h : ∀ S : Finset ℕ, S.card ≤ k + 1 → ∃ A ∈ H, Disjoint S A) :
    ∀ S : Finset ℕ, S.card ≤ k → ∃ A ∈ H.filter (fun C => y ∉ C), Disjoint S A := by
  intro S hS
  obtain ⟨C, hC, hdisj⟩ := h (insert y S) ((card_insert_le y S).trans (by omega))
  rw [disjoint_insert_left] at hdisj
  exact ⟨C, mem_filter.mpr ⟨hC, hdisj.1⟩, hdisj.2⟩

/-- An Erdős–Lovász family of order four has at least nine members, given that any three
three-edge covers of `K₅` are met by a common one. -/
theorem nine_le_card_of_covers
    (hK5 : ∀ A ∈ covers, ∀ B ∈ covers, ∀ C ∈ covers, ∃ D ∈ covers,
      (D ∩ A).Nonempty ∧ (D ∩ B).Nonempty ∧ (D ∩ C).Nonempty)
    (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 4 F) : 9 ≤ F.card := by
  classical
  obtain ⟨hsize, hmeet, hmiss⟩ := hF
  have hmiss3 : ∀ S : Finset ℕ, S.card ≤ 3 → ∃ A ∈ F, Disjoint S A :=
    fun S hS => hmiss S (by omega)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨A0, hA0, -⟩ := hmiss ∅ (by simp)
  obtain ⟨x, hx⟩ := Lower.exists_deg 4 F hsize hmeet A0 hA0
  set G := F.filter (fun C => x ∉ C) with hGdef
  have hGsize : ∀ A ∈ G, A.card = 4 := fun A hA => hsize A (mem_filter.mp hA).1
  have hGmeet : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty := fun A hA B hB =>
    hmeet A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  have hGmiss : ∀ S : Finset ℕ, S.card ≤ 2 → ∃ A ∈ G, Disjoint S A :=
    miss_filter F 2 x hmiss3
  have h8 := (Lower.greedy 4 (by norm_num) 3 F hsize hmeet hmiss3).2.2
  have hG5 := (Lower.greedy 4 (by norm_num) 2 G hGsize hGmeet hGmiss).1
  have hsplit : (F.filter fun C => x ∈ C).card + G.card = F.card :=
    card_filter_add_card_filter_not _
  norm_num at h8
  have hdeg3 : (F.filter fun C => x ∈ C).card = 3 := by omega
  have hGcard : G.card = 5 := by omega
  -- every point lies in at most two members avoiding `x`
  have hGdeg : ∀ y, (G.filter fun C => y ∈ C).card ≤ 2 := by
    intro y
    have h3 := (Lower.greedy 4 (by norm_num) 1 (G.filter fun C => y ∉ C)
      (fun A hA => hGsize A (mem_filter.mp hA).1)
      (fun A hA B hB => hGmeet A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
      (miss_filter G 1 y hGmiss)).1
    have := card_filter_add_card_filter_not (s := G) (fun C => y ∈ C)
    omega
  -- label the five members avoiding `x`
  let e : {C // C ∈ G} ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hGcard])
  let B : Fin 5 → Finset ℕ := fun i => (e.symm i).1
  have hBG : ∀ i, B i ∈ G := fun i => (e.symm i).2
  have hBinj : Function.Injective B := fun i j h => e.symm.injective (Subtype.ext h)
  have hBsurj : ∀ C ∈ G, ∃ i, B i = C := fun C hC => ⟨e ⟨C, hC⟩, by simp [B]⟩
  have hB4 : ∀ i, (B i).card = 4 := fun i => hGsize _ (hBG i)
  have hBmeet : ∀ i j, (B i ∩ B j).Nonempty := fun i j => hGmeet _ (hBG i) _ (hBG j)
  have hxB : ∀ i, x ∉ B i := fun i => (mem_filter.mp (hBG i)).2
  set I : ℕ → Finset (Fin 5) := fun y => univ.filter (fun i => y ∈ B i) with hIdef
  have hmemI : ∀ y i, i ∈ I y ↔ y ∈ B i := fun y i => by simp [hIdef]
  have hIle : ∀ y, (I y).card ≤ 2 := by
    intro y
    refine le_trans ?_ (hGdeg y)
    refine card_le_card_of_injOn B ?_ (fun i _ j _ h => hBinj h)
    intro i hi
    exact mem_filter.mpr ⟨hBG i, (hmemI y i).mp hi⟩
  -- double counting inside `B i`
  have hdc : ∀ i, ∑ y ∈ B i, ((univ.erase i).filter (fun k => y ∈ B k)).card =
      ∑ k ∈ univ.erase i, (B i ∩ B k).card := by
    intro i
    simp only [card_filter, ← filter_mem_eq_inter]
    exact sum_comm
  have hterm : ∀ i, ∀ y ∈ B i, ((univ.erase i).filter (fun k => y ∈ B k)).card + 1 =
      (I y).card := by
    intro i y hy
    rw [filter_erase, card_erase_of_mem (by simpa [hIdef] using hy)]
    have : 1 ≤ (I y).card := card_pos.mpr ⟨i, (hmemI y i).mpr hy⟩
    simp only [hIdef] at this ⊢
    omega
  have hcard4 : ∀ i, (univ.erase i : Finset (Fin 5)).card = 4 := fun i => by
    rw [card_erase_of_mem (mem_univ i)]; simp
  have hsumle : ∀ i, ∑ k ∈ univ.erase i, (B i ∩ B k).card ≤ 4 := by
    intro i
    rw [← hdc i]
    calc ∑ y ∈ B i, ((univ.erase i).filter (fun k => y ∈ B k)).card
        ≤ ∑ y ∈ B i, 1 := sum_le_sum fun y hy => by have := hterm i y hy; have := hIle y; omega
      _ = 4 := by rw [sum_const, hB4 i, smul_eq_mul, mul_one]
  have hsing : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1 := by
    intro i j hij
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have h1 := hsumle i
    rw [← add_sum_erase _ _ hj] at h1
    have h2 : ((univ.erase i).erase j).card ≤ ∑ k ∈ (univ.erase i).erase j, (B i ∩ B k).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun k _ => card_pos.mpr (hBmeet i k)
    have h3 := card_erase_of_mem hj
    rw [hcard4 i] at h3
    omega
  have hsumge : ∀ i, 4 ≤ ∑ y ∈ B i, ((univ.erase i).filter (fun k => y ∈ B k)).card := by
    intro i
    rw [hdc i]
    calc 4 = ∑ k ∈ univ.erase i, 1 := by rw [sum_const, hcard4 i, smul_eq_mul, mul_one]
      _ ≤ _ := sum_le_sum fun k _ => card_pos.mpr (hBmeet i k)
  have hI2 : ∀ i, ∀ y ∈ B i, (I y).card = 2 := by
    intro i y hy
    have h1 := hsumge i
    rw [← add_sum_erase _ _ hy] at h1
    have h2 : ∑ z ∈ (B i).erase y, ((univ.erase i).filter (fun k => z ∈ B k)).card ≤
        ((B i).erase y).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun z hz => by
        have := hterm i z (mem_of_mem_erase hz); have := hIle z; omega
    have h3 := card_erase_of_mem hy
    rw [hB4 i] at h3
    have := hterm i y hy
    have := hIle y
    omega
  -- every edge of K5 is `I y` for some point `y`
  have hIpair : ∀ e ∈ (univ : Finset (Fin 5)).powersetCard 2, ∃ y, I y = e := by
    intro e he
    obtain ⟨-, he2⟩ := mem_powersetCard.mp he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
    obtain ⟨y, hy⟩ := hBmeet a b
    obtain ⟨hya, hyb⟩ := mem_inter.mp hy
    refine ⟨y, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact (hmemI y k).mpr hya
      · rw [mem_singleton.mp hk]; exact (hmemI y b).mpr hyb
    · rw [card_pair hab]; exact hIle y
  have huniq : ∀ y z, (I y).card = 2 → I y = I z → y = z := by
    intro y z hy hyz
    obtain ⟨a, b, hab, hI⟩ := card_eq_two.mp hy
    have hya : y ∈ B a := (hmemI y a).mp (by rw [hI]; simp)
    have hyb : y ∈ B b := (hmemI y b).mp (by rw [hI]; simp)
    have hza : z ∈ B a := (hmemI z a).mp (by rw [← hyz, hI]; simp)
    have hzb : z ∈ B b := (hmemI z b).mp (by rw [← hyz, hI]; simp)
    exact card_le_one.mp (hsing a b hab) y (mem_inter.mpr ⟨hya, hyb⟩) z (mem_inter.mpr ⟨hza, hzb⟩)
  -- a point for each edge
  choose! p hp using hIpair
  -- the edge cover given by a member through `x`
  set E : Finset ℕ → Finset (Finset (Fin 5)) :=
    fun C => ((C.erase x).filter (fun c => (I c).Nonempty)).image I with hEdef
  have hE : ∀ C ∈ F, x ∈ C → E C ∈ covers := by
    intro C hC hxC
    have hsub : E C ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
      intro e he
      obtain ⟨c, hc, rfl⟩ := mem_image.mp he
      obtain ⟨i, hi⟩ := (mem_filter.mp hc).2
      exact mem_powersetCard.mpr ⟨subset_univ _, hI2 i c ((hmemI c i).mp hi)⟩
    have hcov : (E C).biUnion id = univ := by
      refine eq_univ_iff_forall.mpr fun k => ?_
      obtain ⟨c, hc⟩ := hmeet C hC (B k) (mem_filter.mp (hBG k)).1
      obtain ⟨hcC, hcB⟩ := mem_inter.mp hc
      have hcx : c ≠ x := fun h => hxB k (h ▸ hcB)
      refine mem_biUnion.mpr ⟨I c, mem_image.mpr ⟨c, mem_filter.mpr
        ⟨mem_erase.mpr ⟨hcx, hcC⟩, ⟨k, (hmemI c k).mpr hcB⟩⟩, rfl⟩, (hmemI c k).mpr hcB⟩
    have hle3 : (E C).card ≤ 3 := by
      calc (E C).card ≤ ((C.erase x).filter (fun c => (I c).Nonempty)).card := card_image_le
        _ ≤ (C.erase x).card := card_filter_le _ _
        _ = 3 := by rw [card_erase_of_mem hxC, hsize C hC]
    have hge3 : 3 ≤ (E C).card := by
      have h1 : (univ : Finset (Fin 5)).card ≤ ∑ e ∈ E C, e.card := by
        rw [← hcov]; exact card_biUnion_le
      have h2 : ∑ e ∈ E C, e.card = ∑ e ∈ E C, 2 :=
        sum_congr rfl fun e he => (mem_powersetCard.mp (hsub he)).2
      rw [h2, sum_const, smul_eq_mul] at h1
      simp at h1
      omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, by omega⟩, hcov⟩
  -- the three members through `x`
  obtain ⟨C1, C2, C3, -, -, -, hC⟩ := card_eq_three.mp hdeg3
  have hCmem : ∀ C ∈ ({C1, C2, C3} : Finset (Finset ℕ)), C ∈ F ∧ x ∈ C := by
    intro C hC'
    rw [← hC] at hC'
    exact mem_filter.mp hC'
  obtain ⟨D, hD, hD1, hD2, hD3⟩ := hK5 _ (hE C1 (hCmem C1 (by simp)).1 (hCmem C1 (by simp)).2)
    _ (hE C2 (hCmem C2 (by simp)).1 (hCmem C2 (by simp)).2)
    _ (hE C3 (hCmem C3 (by simp)).1 (hCmem C3 (by simp)).2)
  obtain ⟨hDsub, hDcov⟩ := mem_filter.mp hD
  obtain ⟨hDsub, hD3card⟩ := mem_powersetCard.mp hDsub
  have hT : (D.image p).card ≤ 3 := card_image_le.trans hD3card.le
  obtain ⟨A, hA, hdisj⟩ := hmiss3 _ hT
  -- the transversal meets every member through `x`
  have hhitC : ∀ C, (D ∩ E C).Nonempty → ∃ t ∈ D.image p, t ∈ C := by
    intro C ⟨e, he⟩
    obtain ⟨heD, heE⟩ := mem_inter.mp he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp heE
    obtain ⟨hcC, ⟨i, hi⟩⟩ := mem_filter.mp hc
    have hc2 := hI2 i c ((hmemI c i).mp hi)
    have hpc : p (I c) = c := huniq _ _ (by rw [hp _ (hDsub heD)]; exact hc2) (hp _ (hDsub heD))
    refine ⟨p (I c), mem_image_of_mem p heD, ?_⟩
    rw [hpc]
    exact mem_of_mem_erase hcC
  by_cases hxA : x ∈ A
  · have hAC : A ∈ ({C1, C2, C3} : Finset (Finset ℕ)) := by
      rw [← hC]; exact mem_filter.mpr ⟨hA, hxA⟩
    have : ∃ t ∈ D.image p, t ∈ A := by
      rcases mem_insert.mp hAC with rfl | hAC
      · exact hhitC _ hD1
      rcases mem_insert.mp hAC with rfl | hAC
      · exact hhitC _ hD2
      rw [mem_singleton.mp hAC]; exact hhitC _ hD3
    obtain ⟨t, ht, htA⟩ := this
    exact disjoint_left.mp hdisj ht htA
  · obtain ⟨k, rfl⟩ := hBsurj A (mem_filter.mpr ⟨hA, hxA⟩)
    have hk : k ∈ D.biUnion id := by rw [hDcov]; exact mem_univ k
    obtain ⟨e, heD, hke⟩ := mem_biUnion.mp hk
    have hpe : p e ∈ B k := (hmemI (p e) k).mp (by rw [hp e (hDsub heD)]; exact hke)
    exact disjoint_left.mp hdisj (mem_image_of_mem p heD) hpe

end ErdosSwarm.Erdos21.FourLower

namespace ErdosSwarm.Erdos21

open Finset

/-- The written-out cover set of `FourLower` is `kFiveCovers`. -/
theorem FourLower.covers_eq : FourLower.covers = kFiveCovers := rfl

/-- An Erdős–Lovász family of order four has at least nine members. -/
theorem nine_le_card (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 4 F) :
    9 ≤ F.card :=
  FourLower.nine_le_card_of_covers (FourLower.covers_eq ▸ exists_kFiveCover_meeting_three) F hF

/-- `9 ≤ f 4`: no Erdős–Lovász family of order four has fewer than nine members. -/
theorem nine_le_f_four : 9 ≤ Erdos21.f 4 := by
  unfold Erdos21.f
  exact le_csInf ⟨_, _, isErdosLovaszFamily_powersetCard 4 (by norm_num), rfl⟩
    (by rintro m ⟨F, hF, rfl⟩; exact nine_le_card F hF)

/-- Tripathi's value: `f 4 = 9`. -/
theorem f_four : Erdos21.f 4 = 9 := le_antisymm f_four_le nine_le_f_four

end ErdosSwarm.Erdos21
