import ErdosSwarm.Erdos530Parabola
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval

/-!
# Compressed Erdős–Turán positions have bounded additive energy (Erdős problem 530)

For an odd prime `p` and a spacing `Y ≥ 1`, the positions
`c_i = Y·i + (i² mod p)` for `0 ≤ i < p` have few additive coincidences: every sum is
represented by at most `2K` ordered pairs, every nonzero difference by at most `K`, where
`K = 2⌊(2p − 2)/Y⌋ + 1`. This is Lemma 1 of
`experiments/erdos530/upper-marginal-sharp/terminal/DENSITY2.md` (task t-fff9d7cdcb); every
load bound in that note rests on it.

Proof: two solutions `(a, b)`, `(e, f)` of `c_a + c_b = c_e + c_f` have
`κ = a + b − e − f` with `|Y·κ| ≤ 2p − 2`, so `κ` takes at most `K` values. For fixed `κ`
the sum `e + f` and the residue of `e² + f²` are fixed, and the Sidon parabola
`ErdosSwarm.Erdos530Parabola.parabola_pair` (over `ZMod p`, where `2 ≠ 0`) fixes `{e, f}`.
-/

namespace ErdosSwarm.Erdos530QuadPos

open ErdosSwarm.Erdos530Parabola

/-- The compressed Erdős–Turán position `c_i = Y·i + (i² mod p)`. -/
def pos (p Y i : ℕ) : ℤ := Y * i + (i ^ 2 % p : ℕ)

/-- The number `2⌊(2p − 2)/Y⌋ + 1` of possible offsets `κ` between two representations. -/
def K (p Y : ℕ) : ℕ := 2 * ((2 * p - 2) / Y) + 1

section aux

variable {p Y : ℕ}

/-- The position reduces to `Y·i + i²` modulo `p`. -/
private lemma pos_cast (i : ℕ) :
    ((pos p Y i : ℤ) : ZMod p) = (Y : ZMod p) * i + (i : ZMod p) ^ 2 := by
  simp [pos]

/-- `2 ≠ 0` in `ZMod p` for an odd prime `p`. -/
private lemma two_ne_zero' [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)

/-- Indices below `p` are determined by their residues. -/
private lemma eq_of_cast_eq {i j : ℕ} (hi : i < p) (hj : j < p) (h : (i : ZMod p) = j) :
    i = j := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- Two representations of one sum with the same index sum are the same unordered pair. -/
private lemma pair_eq [Fact p.Prime] (hp : p ≠ 2) {i j k l : ℕ} (hi : i < p) (hj : j < p)
    (hk : k < p) (hl : l < p) (hs : i + j = k + l)
    (hq : pos p Y i + pos p Y j = pos p Y k + pos p Y l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hq' := congrArg (fun z : ℤ => (z : ZMod p)) hq
  simp only [Int.cast_add, pos_cast] at hq'
  have hs' : (i : ZMod p) + j = k + l := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hs
    push_cast at this
    exact this
  have hsq : (i : ZMod p) ^ 2 + (j : ZMod p) ^ 2 = (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    linear_combination hq' - (Y : ZMod p) * hs'
  rcases parabola_pair (two_ne_zero' hp) hs' hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨eq_of_cast_eq hi hk h1, eq_of_cast_eq hj hl h2⟩
  · exact Or.inr ⟨eq_of_cast_eq hi hl h1, eq_of_cast_eq hj hk h2⟩

/-- The residue part of a position lies in `[0, p − 1]`. -/
private lemma res_bounds (hp0 : 0 < p) (i : ℕ) :
    (0 : ℤ) ≤ ((i ^ 2 % p : ℕ) : ℤ) ∧ ((i ^ 2 % p : ℕ) : ℤ) ≤ p - 1 := by
  have := Nat.mod_lt (i ^ 2) hp0
  constructor <;> omega

/-- If `|Y·κ| ≤ 2p − 2` then `|κ| ≤ ⌊(2p − 2)/Y⌋`. -/
private lemma kappa_le (hY : 0 < Y) (hp0 : 0 < p) {κ : ℤ} (h1 : (Y : ℤ) * κ ≤ 2 * p - 2)
    (h2 : -(2 * (p : ℤ) - 2) ≤ (Y : ℤ) * κ) :
    -(((2 * p - 2) / Y : ℕ) : ℤ) ≤ κ ∧ κ ≤ (((2 * p - 2) / Y : ℕ) : ℤ) := by
  have hM : (((2 * p - 2) / Y : ℕ) : ℤ) = (2 * (p : ℤ) - 2) / Y := by
    rw [Int.natCast_div]
    congr 1
    omega
  have hYz : (0 : ℤ) < Y := by exact_mod_cast hY
  rw [hM]
  constructor
  · have : -κ ≤ (2 * (p : ℤ) - 2) / Y := by
      rw [Int.le_ediv_iff_mul_le hYz]
      linarith
    linarith
  · rw [Int.le_ediv_iff_mul_le hYz]
    linarith

/-- Two representations of one sum have index sums within `⌊(2p − 2)/Y⌋` of each other. -/
private lemma kappa_bound (hY : 0 < Y) (hp0 : 0 < p) {i j k l : ℕ}
    (hq : pos p Y i + pos p Y j = pos p Y k + pos p Y l) :
    -(((2 * p - 2) / Y : ℕ) : ℤ) ≤ (i : ℤ) + j - k - l ∧
      (i : ℤ) + j - k - l ≤ (((2 * p - 2) / Y : ℕ) : ℤ) := by
  have ri := res_bounds (p := p) hp0 i
  have rj := res_bounds (p := p) hp0 j
  have rk := res_bounds (p := p) hp0 k
  have rl := res_bounds (p := p) hp0 l
  unfold pos at hq
  apply kappa_le hY hp0
  · nlinarith
  · nlinarith

end aux

/-- Every sum `s` is represented by at most `2K` ordered pairs of positions. -/
theorem sum_card_le (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (s : ℤ) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => pos p Y x.1 + pos p Y x.2 = s)).card ≤ 2 * K p Y := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set S := (Finset.range p ×ˢ Finset.range p).filter (fun x => pos p Y x.1 + pos p Y x.2 = s)
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp [h]
  obtain ⟨M, hM⟩ : ∃ M, (2 * p - 2) / Y = M := ⟨_, rfl⟩
  have hK : K p Y = 2 * M + 1 := by rw [K, hM]
  have hmem : ∀ x ∈ S, x.1 < p ∧ x.2 < p ∧ pos p Y x.1 + pos p Y x.2 = s := by
    intro x hx
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨ha, hb, hs0⟩ := hmem x0 hx0
  have himg : S.image (fun x => x.1 + x.2) ⊆
      Finset.Icc (x0.1 + x0.2 - M) (x0.1 + x0.2 + M) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨he, hf, hs⟩ := hmem x hx
    have := kappa_bound (p := p) (Y := Y) hY hp0 (i := x.1) (j := x.2) (k := x0.1) (l := x0.2)
      (hs.trans hs0.symm)
    rw [hM] at this
    rw [Finset.mem_Icc]
    omega
  have hfib : ∀ n ∈ S.image (fun x => x.1 + x.2),
      (S.filter (fun x => x.1 + x.2 = n)).card ≤ 2 := by
    intro n _
    rcases (S.filter (fun x => x.1 + x.2 = n)).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    have hsub : S.filter (fun x => x.1 + x.2 = n) ⊆ {y, y.swap} := by
      intro z hz
      rw [Finset.mem_filter] at hy hz
      obtain ⟨hy1, hy2, hys⟩ := hmem y hy.1
      obtain ⟨hz1, hz2, hzs⟩ := hmem z hz.1
      rcases pair_eq (Y := Y) hp hz1 hz2 hy1 hy2 (hz.2.trans hy.2.symm)
          (hzs.trans hys.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc S.card ≤ 2 * (S.image (fun x => x.1 + x.2)).card :=
        Finset.card_le_mul_card_image S 2 hfib
    _ ≤ 2 * (Finset.Icc (x0.1 + x0.2 - M) (x0.1 + x0.2 + M)).card := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ ≤ 2 * K p Y := by
        rw [Nat.card_Icc, hK]
        omega

/-- Every nonzero difference `δ` is represented by at most `K` ordered pairs of positions. -/
theorem diff_card_le (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (δ : ℤ) (hδ : δ ≠ 0) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => pos p Y x.1 - pos p Y x.2 = δ)).card ≤ K p Y := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set S := (Finset.range p ×ˢ Finset.range p).filter (fun x => pos p Y x.1 - pos p Y x.2 = δ)
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp [h]
  obtain ⟨M, hM⟩ : ∃ M, (2 * p - 2) / Y = M := ⟨_, rfl⟩
  have hK : K p Y = 2 * M + 1 := by rw [K, hM]
  have hmem : ∀ x ∈ S, x.1 < p ∧ x.2 < p ∧ pos p Y x.1 - pos p Y x.2 = δ := by
    intro x hx
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨ha, hb, hs0⟩ := hmem x0 hx0
  set d0 : ℤ := (x0.1 : ℤ) - x0.2 with hd0
  have himg : S.image (fun x => (x.1 : ℤ) - x.2) ⊆ Finset.Icc (d0 - M) (d0 + M) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨he, hf, hs⟩ := hmem x hx
    have := kappa_bound (p := p) (Y := Y) hY hp0 (i := x.1) (j := x0.2) (k := x0.1) (l := x.2)
      (by linarith)
    rw [hM] at this
    rw [Finset.mem_Icc]
    omega
  have hfib : ∀ n ∈ S.image (fun x => (x.1 : ℤ) - x.2),
      (S.filter (fun x => (x.1 : ℤ) - x.2 = n)).card ≤ 1 := by
    intro n _
    rw [Finset.card_le_one]
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    obtain ⟨hy1, hy2, hys⟩ := hmem y hy.1
    obtain ⟨hz1, hz2, hzs⟩ := hmem z hz.1
    have hn : y.1 + z.2 = z.1 + y.2 := by omega
    rcases pair_eq (Y := Y) hp hy1 hz2 hz1 hy2 hn (by linarith) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2.symm
    · exact absurd (by rw [← hys, h1, sub_self]) hδ
  calc S.card ≤ 1 * (S.image (fun x => (x.1 : ℤ) - x.2)).card :=
        Finset.card_le_mul_card_image S 1 hfib
    _ ≤ 1 * (Finset.Icc (d0 - M) (d0 + M)).card := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ ≤ K p Y := by
        rw [Int.card_Icc, hK]
        omega

/-- The centre `c_a` is the midpoint of at most `K − 1` pairs `c_e < c_f`, `e < f`. -/
theorem centre_card_le (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (a : ℕ) (ha : a < p) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => x.1 < x.2 ∧ pos p Y x.1 + pos p Y x.2 = 2 * pos p Y a)).card ≤ K p Y - 1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set S := (Finset.range p ×ˢ Finset.range p).filter
    (fun x => x.1 < x.2 ∧ pos p Y x.1 + pos p Y x.2 = 2 * pos p Y a) with hSdef
  obtain ⟨M, hM⟩ : ∃ M, (2 * p - 2) / Y = M := ⟨_, rfl⟩
  have hK : K p Y = 2 * M + 1 := by rw [K, hM]
  have hmem : ∀ x ∈ S, x.1 < p ∧ x.2 < p ∧ x.1 < x.2 ∧
      pos p Y x.1 + pos p Y x.2 = pos p Y a + pos p Y a := by
    intro x hx
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, by rw [hx.2.2]; ring⟩
  have himg :
      S.image (fun x => x.1 + x.2) ⊆ (Finset.Icc (2 * a - M) (2 * a + M)).erase (2 * a) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨he, hf, hlt, hs⟩ := hmem x hx
    have := kappa_bound (p := p) (Y := Y) hY hp0 hs
    rw [hM] at this
    rw [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨fun h2 => ?_, by omega⟩
    rcases pair_eq (Y := Y) hp he hf ha ha (by omega) hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hfib : ∀ n ∈ S.image (fun x => x.1 + x.2),
      (S.filter (fun x => x.1 + x.2 = n)).card ≤ 1 := by
    intro n _
    rw [Finset.card_le_one]
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    obtain ⟨hy1, hy2, hylt, hys⟩ := hmem y hy.1
    obtain ⟨hz1, hz2, hzlt, hzs⟩ := hmem z hz.1
    rcases pair_eq (Y := Y) hp hy1 hy2 hz1 hz2 (hy.2.trans hz.2.symm) (hys.trans hzs.symm)
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  calc S.card ≤ 1 * (S.image (fun x => x.1 + x.2)).card :=
        Finset.card_le_mul_card_image S 1 hfib
    _ ≤ 1 * ((Finset.Icc (2 * a - M) (2 * a + M)).erase (2 * a)).card := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ ≤ K p Y - 1 := by
        rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc, hK]
        omega

/-- The end `c_a` starts at most `2(K − 1)` three-term progressions `c_a, c_e, c_f`, `f ≠ a`. -/
theorem end_card_le (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (a : ℕ) (ha : a < p) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => x.2 ≠ a ∧ pos p Y a + pos p Y x.2 = 2 * pos p Y x.1)).card ≤ 2 * (K p Y - 1) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set S := (Finset.range p ×ˢ Finset.range p).filter
    (fun x => x.2 ≠ a ∧ pos p Y a + pos p Y x.2 = 2 * pos p Y x.1) with hSdef
  obtain ⟨M, hM⟩ : ∃ M, (2 * p - 2) / Y = M := ⟨_, rfl⟩
  have hK : K p Y = 2 * M + 1 := by rw [K, hM]
  have hmem : ∀ x ∈ S, x.1 < p ∧ x.2 < p ∧ x.2 ≠ a ∧
      pos p Y a + pos p Y x.2 = pos p Y x.1 + pos p Y x.1 := by
    intro x hx
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, by rw [hx.2.2]; ring⟩
  let g : ℕ × ℕ → ℤ := fun x => 2 * (x.1 : ℤ) - a - x.2
  have himg : S.image g ⊆ (Finset.Icc (-(M : ℤ)) M).erase 0 := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hb, hc, hca, hs⟩ := hmem x hx
    have := kappa_bound (p := p) (Y := Y) hY hp0 hs
    rw [hM] at this
    rw [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨fun h0 => ?_, by simp only [g]; omega⟩
    simp only [g] at h0
    rcases pair_eq (Y := Y) hp ha hc hb hb (by omega) hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- Two triples with the same offset: `b ≡ b'` or `c + c' ≡ b + b'` modulo `p`.
  have key : ∀ y ∈ S, ∀ z ∈ S, g y = g z →
      ((y.1 : ZMod p) - z.1) * (((y.2 : ZMod p) + z.2) - (y.1 + z.1)) = 0 := by
    intro y hy z hz hg
    obtain ⟨hy1, hy2, -, hys⟩ := hmem y hy
    obtain ⟨hz1, hz2, -, hzs⟩ := hmem z hz
    have hyq := congrArg (fun w : ℤ => (w : ZMod p)) hys
    have hzq := congrArg (fun w : ℤ => (w : ZMod p)) hzs
    simp only [Int.cast_add, pos_cast] at hyq hzq
    have hgq : (2 : ZMod p) * y.1 - a - y.2 = 2 * z.1 - a - z.2 := by
      have := congrArg (fun w : ℤ => (w : ZMod p)) hg
      simpa [g] using this
    apply mul_left_cancel₀ (two_ne_zero' hp)
    linear_combination (hyq - hzq) + ((Y : ZMod p) + y.2 + z.2) * hgq
  have hfib : ∀ n ∈ S.image g, (S.filter (fun x => g x = n)).card ≤ 2 := by
    intro n _
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hlt
    rw [Finset.mem_filter] at hu hv hw
    obtain ⟨hu1, hu2, -, -⟩ := hmem u hu.1
    obtain ⟨hv1, hv2, -, -⟩ := hmem v hv.1
    obtain ⟨hw1, hw2, -, -⟩ := hmem w hw.1
    -- Equal first coordinates force equal triples.
    have hne : ∀ y z : ℕ × ℕ, y.1 < p → z.1 < p → g y = g z → y ≠ z →
        (y.1 : ZMod p) - z.1 ≠ 0 := by
      intro y z hy1 hz1 hg hyz h0
      have h1 := eq_of_cast_eq hy1 hz1 (sub_eq_zero.mp h0)
      apply hyz
      simp only [g] at hg
      exact Prod.ext h1 (by omega)
    have guv : g u = g v := hu.2.trans hv.2.symm
    have guw : g u = g w := hu.2.trans hw.2.symm
    have gvw : g v = g w := hv.2.trans hw.2.symm
    have e1 := (mul_eq_zero.mp (key u hu.1 v hv.1 guv)).resolve_left
      (hne u v hu1 hv1 guv huv)
    have e2 := (mul_eq_zero.mp (key u hu.1 w hw.1 guw)).resolve_left
      (hne u w hu1 hw1 guw huw)
    have hgq : (2 : ZMod p) * v.1 - v.2 = 2 * w.1 - w.2 := by
      have := congrArg (fun t : ℤ => (t : ZMod p)) gvw
      simp only [g] at this
      push_cast at this
      linear_combination this
    exact hne v w hv1 hw1 gvw hvw (by linear_combination e1 - e2 + hgq)
  calc S.card ≤ 2 * (S.image g).card := Finset.card_le_mul_card_image S 2 hfib
    _ ≤ 2 * ((Finset.Icc (-(M : ℤ)) M).erase 0).card := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ ≤ 2 * (K p Y - 1) := by
        rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Int.card_Icc, hK]
        omega

end ErdosSwarm.Erdos530QuadPos
