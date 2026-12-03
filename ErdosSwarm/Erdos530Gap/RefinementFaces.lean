import ErdosSwarm.Erdos530Gap.Queries
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort

/-!
# Incidences and links in the five-rule graph refinement

The rules count quadruples by their four-element supports. A triple has at
most three completions, including before any constraints have been stored.
The incidence estimates here apply to both the original faces and their links.
-/

namespace ErdosSwarm.Erdos530Gap.Refinement.Accounting

open Finset

def incident (F : Faces) (p : Finset ℕ) := F.filter (p ⊆ ·)

def links (F : Faces) (p : Finset ℕ) := (incident F p).image (· \ p)

def Uniform (F : Faces) (U : Finset ℕ) (k : ℕ) : Prop :=
  ∀ t ∈ F, t ⊆ U ∧ t.card = k

def Bounded (F : Faces) (k d : ℕ) : Prop :=
  ∀ p : Finset ℕ, p.card = k → (incident F p).card ≤ d

def Avoids (F G : Faces) : Prop := ∀ t ∈ F, ∀ e ∈ G, ¬ e ⊆ t

lemma Uniform.subfamily {F G : Faces} {U : Finset ℕ} {k : ℕ} (h : Uniform F U k)
    (hG : G ⊆ F) : Uniform G U k := fun t ht => h t (hG ht)

lemma Uniform.union {F G : Faces} {U : Finset ℕ} {k : ℕ}
    (hF : Uniform F U k) (hG : Uniform G U k) : Uniform (F ∪ G) U k :=
  fun t ht => (mem_union.mp ht).elim (hF t) (hG t)

lemma Bounded.subfamily {F G : Faces} {k d : ℕ} (h : Bounded F k d)
    (hG : G ⊆ F) : Bounded G k d :=
  fun p hp => (card_le_card (filter_subset_filter _ hG)).trans (h p hp)

lemma Bounded.weaken {F : Faces} {k d d' : ℕ} (h : Bounded F k d)
    (hd : d ≤ d') : Bounded F k d' := fun p hp => (h p hp).trans hd

lemma Bounded.union {F G : Faces} {k d e : ℕ}
    (hF : Bounded F k d) (hG : Bounded G k e) : Bounded (F ∪ G) k (d + e) := by
  intro p hp
  rw [incident, filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (hF p hp) (hG p hp))

lemma card_links (F : Faces) (p : Finset ℕ) : (links F p).card = (incident F p).card := by
  apply card_image_of_injOn
  intro u hu v hv huv
  have hpu := (mem_filter.mp hu).2
  have hpv := (mem_filter.mp hv).2
  simpa only [sdiff_union_of_subset hpu, sdiff_union_of_subset hpv] using
    congrArg (fun t : Finset ℕ => t ∪ p) huv

lemma mem_links {F : Faces} {p t : Finset ℕ} :
    t ∈ links F p ↔ ∃ u ∈ F, p ⊆ u ∧ u \ p = t := by
  simp [links, incident, and_assoc]

lemma Uniform.links {F : Faces} {U p : Finset ℕ} {k : ℕ} (h : Uniform F U k) :
    Uniform (links F p) U (k - p.card) := by
  intro t ht
  obtain ⟨u, hu, hp, rfl⟩ := mem_links.mp ht
  exact ⟨sdiff_subset.trans (h u hu).1, by rw [card_sdiff_of_subset hp, (h u hu).2]⟩

lemma Avoids.links {F G : Faces} {p : Finset ℕ} (h : Avoids F G) :
    Avoids (links F p) G := by
  intro t ht e he het
  obtain ⟨u, hu, _, rfl⟩ := mem_links.mp ht
  exact h u hu e he (het.trans sdiff_subset)

lemma Avoids.disjoint {F G : Faces} (h : Avoids F G) : Disjoint F G :=
  disjoint_left.mpr fun _ ht he => h _ ht _ he Subset.rfl

/-- Adding a disjoint face to the queried face recovers its pre-link degree. -/
lemma bounded_links {F : Faces} {p : Finset ℕ} {k d : ℕ}
    (h : Bounded F (p.card + k) d) : Bounded (links F p) k d := by
  intro t ht
  by_cases hne : (incident (links F p) t).Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨hv, htv⟩ := mem_filter.mp hv
    obtain ⟨u, _, _, rfl⟩ := mem_links.mp hv
    have hdis : Disjoint p t := disjoint_left.mpr fun _ hx hxt => (mem_sdiff.mp (htv hxt)).2 hx
    have sub : incident (links F p) t ⊆ (incident F (p ∪ t)).image (· \ p) := by
      intro w hw
      obtain ⟨hw, htw⟩ := mem_filter.mp hw
      obtain ⟨a, ha, hpa, rfl⟩ := mem_links.mp hw
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, union_subset hpa (htw.trans sdiff_subset)⟩, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans
      (h _ (by rw [card_union_of_disjoint hdis, ht])))
  · simp [not_nonempty_iff_eq_empty.mp hne]

def quadSupport : ℕ × ℕ × ℕ × ℕ → Finset ℕ
  | (a, b, c, d) => {a, b, c, d}

def quads (U : Finset ℕ) : Faces := (additiveQuadruples U).image quadSupport

lemma quads_uniform (U : Finset ℕ) : Uniform (quads U) U 4 := by
  intro t ht
  obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp ht
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, _⟩ := mem_additiveQuadruples.mp hq
  refine ⟨insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))), ?_⟩
  simp [quadSupport, card_insert_of_notMem, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
    (hbc.trans hcd).ne, ((hab.trans hbc).trans hcd).ne]

lemma quads_mono {J U : Finset ℕ} (h : J ⊆ U) : quads J ⊆ quads U := by
  apply image_subset_image
  rintro ⟨a, b, c, d⟩ hq
  obtain ⟨ha, hb, hc, hd, hs⟩ := mem_additiveQuadruples.mp hq
  exact mem_additiveQuadruples.mpr ⟨h ha, h hb, h hc, h hd, hs⟩

private lemma sort_support {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (quadSupport (a, b, c, d)).sort (· ≤ ·) = [a, b, c, d] := by
  have hlt : [a, b, c, d].Pairwise (· < ·) := by simp; omega
  have hle := hlt.imp Nat.le_of_lt
  simpa [quadSupport] using (List.toFinset_sort (· ≤ ·) hlt.nodup).mpr hle

lemma card_quads (U : Finset ℕ) : (quads U).card = (additiveQuadruples U).card := by
  apply card_image_of_injOn
  rintro ⟨a, b, c, d⟩ h ⟨e, f, g, j⟩ h' heq
  obtain ⟨_, _, _, _, hab, hbc, hcd, _⟩ := mem_additiveQuadruples.mp h
  obtain ⟨_, _, _, _, hef, hfg, hgj, _⟩ := mem_additiveQuadruples.mp h'
  have he := congrArg (fun u : Finset ℕ => u.sort (· ≤ ·)) heq
  change (quadSupport _).sort _ = (quadSupport _).sort _ at he
  rw [sort_support hab hbc hcd, sort_support hef hfg hgj] at he
  simpa using he

/-- The point paired with `w` in the equal-sum partition gives half the total
when added to `w`. -/
private lemma quad_partner {U t : Finset ℕ} (ht : t ∈ quads U) {w : ℕ} (hw : w ∈ t) :
    ∃ v ∈ t, v ≠ w ∧ ∑ x ∈ t, x = 2 * (w + v) := by
  obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp ht
  obtain ⟨_, _, _, _, hab, hbc, hcd, hs⟩ := mem_additiveQuadruples.mp hq
  have total : ∑ x ∈ quadSupport (a, b, c, d), x = 2 * (a + d) := by
    simp [quadSupport, sum_insert, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
      (hbc.trans hcd).ne, ((hab.trans hbc).trans hcd).ne]
    omega
  simp only [quadSupport, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨d, by simp [quadSupport], by omega, total⟩
  · exact ⟨c, by simp [quadSupport], hbc.ne', hs ▸ total⟩
  · exact ⟨b, by simp [quadSupport], hbc.ne, by omega⟩
  · exact ⟨a, by simp [quadSupport], by omega, by omega⟩

/-- For a fixed triple, each choice of partner in it determines the fourth
point. The triple sums to the fourth point plus twice its partner. -/
lemma quads_triple_degree (U : Finset ℕ) : Bounded (quads U) 3 3 := by
  intro p hp
  let extend (v : ℕ) := insert ((∑ x ∈ p, x) - 2 * v) p
  have sub : incident (quads U) p ⊆ p.image extend := by
    intro t ht
    obtain ⟨ht, hpt⟩ := mem_filter.mp ht
    have hcard : (t \ p).card = 1 := by rw [card_sdiff_of_subset hpt, (quads_uniform U t ht).2, hp]
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hwt : w ∈ t ∧ w ∉ p := mem_sdiff.mp (hw ▸ mem_singleton_self w)
    have ht' : insert w p = t := by simpa [hw] using sdiff_union_of_subset hpt
    obtain ⟨v, hv, hvw, total⟩ := quad_partner ht hwt.1
    have hsum : ∑ x ∈ t, x = w + ∑ x ∈ p, x := by rw [← ht', sum_insert hwt.2]
    have heq : (∑ x ∈ p, x) - 2 * v = w := by omega
    rw [← ht'] at hv
    exact mem_image.mpr ⟨v, (mem_insert.mp hv).resolve_left hvw, by simpa [extend, heq] using ht'⟩
  exact ((card_le_card sub).trans card_image_le).trans hp.le

lemma active_sub (s : State) : active s ⊆ quads s.live := filter_subset _ _

lemma active_avoids (s : State) : Avoids (active s) (s.edges ∪ s.triples) :=
  fun _ ht => (mem_filter.mp ht).2

/-- Count the incidences first by faces, then by vertices. -/
lemma card_mul_width_le {F : Faces} {U : Finset ℕ} {k d : ℕ} (hu : Uniform F U k)
    (hb : Bounded F 1 d) : F.card * k ≤ U.card * d := by
  apply card_mul_le_card_mul (fun (t : Finset ℕ) (x : ℕ) => x ∈ t)
  · intro t ht
    have : U.filter (· ∈ t) = t := by ext x; simp +contextual [(hu t ht).1]
    change k ≤ (U.filter (· ∈ t)).card
    rw [this, (hu t ht).2]
  · intro x _
    simpa [incident, bipartiteBelow] using hb {x} (card_singleton _)

end ErdosSwarm.Erdos530Gap.Refinement.Accounting
