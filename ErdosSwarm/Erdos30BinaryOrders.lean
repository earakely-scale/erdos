import ErdosSwarm.Erdos30FiveGaps
import ErdosSwarm.Erdos30OrbitGaps
import ErdosSwarm.Erdos30PerfectDouble
import ErdosSwarm.Erdos30PrescribedUnits
import ErdosSwarm.Singer

/-!
# A strict additive gain at large binary orders

Normalize a Singer line by a unit from a prescribed class. At orders
congruent to two modulo seven, this places a second point of order
seven at the desired position without losing doubling symmetry. The
three- and five-gap exclusions give partial lower bounds for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset
open scoped Pointwise

private def GoodLine {m : ℕ} (q : ℕ) (S : Finset (ZMod m)) : Prop :=
  S.card = q+1 ∧ IsSidon (S : Set (ZMod m)) ∧
    ∀ (T : Finset (ZMod m)) (z : ZMod m),
      (∀ x, (∀ t ∈ T, x+t ∉ S) ↔ x = z) → 2*q ≤ T.card+1

variable {q m : ℕ} [NeZero m] {S : Finset (ZMod m)}

private theorem pull_line (h : GoodLine q S) {w : ZMod m} (hw : IsUnit w) (z : ZMod m) :
    ∃ D : Finset (ZMod m), GoodLine q D ∧ ∀ x, x ∈ D ↔ w*x+z ∈ S := by
  let f (x : ZMod m) := w*x+z
  let D := univ.filter fun x => f x ∈ S
  have mem (x) : x ∈ D ↔ f x ∈ S := by simp [D]
  have inj : Function.Injective f := fun _ _ he => hw.mul_right_inj.mp (add_right_cancel he)
  have surj := Finite.surjective_of_injective inj
  refine ⟨D, ⟨?_, ?_, ?_⟩, mem⟩
  · rw [← h.1]
    exact card_bij (fun x _ => f x) (fun x hx => (mem x).mp hx) (fun _ _ _ _ he => inj he)
      (fun y hy => by obtain ⟨x,rfl⟩ := surj y; exact ⟨x,(mem x).mpr hy,rfl⟩)
  · intro a ha b hb c hc d hd he
    have hh : f a + f c = f b + f d := by
      unfold f
      linear_combination w*he
    rcases h.2.1 _ ((mem a).mp ha) _ ((mem b).mp hb) _ ((mem c).mp hc) _ ((mem d).mp hd)
        hh with H | H
    · exact Or.inl ⟨inj H.1,inj H.2⟩
    · exact Or.inr ⟨inj H.1,inj H.2⟩
  · intro T y hy
    apply le_trans _ (Nat.add_le_add_right (card_image_le (f := (w*·)) (s := T)) 1)
    apply h.2.2 _ (f y)
    intro u
    obtain ⟨x,rfl⟩ := surj u
    rw [inj.eq_iff, ← hy, forall_mem_image]
    apply forall_congr' fun t => forall_congr' fun _ => ?_
    rw [mem, show f x + w*t = f (x+t) by unfold f; ring]

private theorem double_line (h : GoodLine q S) (hd : ∀ x ∈ S, 2*x ∈ S)
    {f u : ZMod m} (hf : IsUnit f) (hu : IsUnit u) (hs : u ∈ S) :
    ∃ (D : Finset (ZMod m)) (r : ZMod m), GoodLine q D ∧ (∀ x ∈ D, 2*x ∈ D) ∧
      r ∈ D ∧ f*r = 1 ∧ ∀ x, x ∈ D ↔ f*u*x ∈ S := by
  obtain ⟨D,hD,he⟩ := pull_line h (hf.mul hu) 0
  simp only [add_zero] at he
  obtain ⟨r,hr⟩ := hf.exists_right_inv
  refine ⟨D,r,hD,?_,(he _).mpr ?_,hr,he⟩
  · intro x hx
    rw [he, mul_left_comm]
    exact hd _ ((he x).mp hx)
  · rwa [mul_right_comm, hr, one_mul]

private theorem order_seven_point (h : GoodLine q S) (hm : m = q^2+q+1)
    (hd : ∀ x ∈ S, 2*x ∈ S) (h7 : 7 ∣ m) :
    ∃ t : ℕ, ¬7 ∣ t ∧ (t : ZMod m) * ↑(m/7 : ℕ) ∈ S := by
  let L := m/7
  have hm' : 7*L = m := Nat.mul_div_cancel' h7
  have hL : (L : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by have := NeZero.pos m; omega)
      (by have := NeZero.pos m; omega)
  have h0 : (7 : ZMod m)*L = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (7*L) m).mpr (dvd_of_eq hm'.symm)
  have hall : S - S = univ := by
    apply eq_univ_of_card
    rw [card_sub_self_of_isSidon h.2.1 (card_pos.mp (by rw [h.1]; omega)),
      ZMod.card, h.1, Nat.add_sub_cancel]
    nlinarith
  obtain ⟨a,ha,b,hb,hab⟩ := mem_sub.mp (hall.symm ▸ mem_univ (L : ZMod m))
  have h8 (x) (hx : x ∈ S) : 8*x ∈ S := by
    rw [show 8*x = 2*(2*(2*x)) by ring]
    exact hd _ (hd _ (hd x hx))
  have he : 8*a - 8*b = a-b := by linear_combination 7*hab + h0
  have hne : a ≠ b := sub_ne_zero.mp (hab ▸ hL)
  obtain ⟨ha',hb'⟩ : 8*a = a ∧ 8*b = b := by
    rcases h.2.1 _ (h8 a ha) _ ha _ hb _ (h8 b hb)
        (sub_eq_sub_iff_add_eq_add.mp he) with H | H
    · exact ⟨H.1,H.2.symm⟩
    · exact (hne H.2.symm).elim
  obtain ⟨x,hx,hx0,heq⟩ : ∃ x ∈ S, x ≠ 0 ∧ 8*x = x := by
    by_cases hz : a = 0
    · exact ⟨b,hb,hz ▸ hne.symm,hb'⟩
    exact ⟨a,ha,hz,ha'⟩
  have hv : m ∣ 7*x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    norm_num
    linear_combination heq
  have hv' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) ((dvd_of_eq hm').trans hv)
  obtain ⟨t,ht⟩ := hv'
  have he' : (t : ZMod m) * L = x := by
    rw [mul_comm, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
  refine ⟨t, ?_, he'.symm ▸ hx⟩
  rintro ⟨s,rfl⟩
  apply hx0
  rw [← he', Nat.cast_mul, mul_right_comm]
  norm_num [h0]

omit [NeZero m] in
private theorem unit_three (hq : 4 ≤ q) (he : Even q) (h : q % 7 ≠ 2)
    (hm : m = q^2+q+1) : IsUnit (2*((q : ZMod m)-2)) := by
  have ho : ¬ 2 ∣ m := by
    obtain ⟨k,hk⟩ := he
    have he' : m = 2*(2*k^2+k)+1 := by rw [hm,hk]; ring
    omega
  have hu : (q-2).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hd hpm
    have ht : (q-2)*(q+3)+7 = m := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
      rw [hm,ha,Nat.add_sub_cancel_left]
      ring
    have hp7 : p ∣ 7 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (q+3))).mp (ht ▸ hpm)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp hp7
    omega
  have h2 := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr ho)
  have h' := (ZMod.isUnit_iff_coprime (q-2) m).mpr hu
  rw [Nat.cast_sub (by omega : 2 ≤ q)] at h'
  norm_num at h2 h'
  exact h2.mul h'

private theorem cut_three {n : ℕ} (hn : 28 ≤ n) (hq : q = 2^n) (h : q % 7 ≠ 2)
    (D : Finset (ZMod (q^2+q+1))) (hD : GoodLine q D) (hd : ∀ x ∈ D, 2*x ∈ D) :
    q+1 ≤ _root_.Erdos30.h (q^2-q-1) := by
  have ht : 2^28 ≤ q := by rw [hq]; exact Nat.pow_le_pow_right (by decide) hn
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  obtain ⟨u,hu,hu',-⟩ := exists_prescribed_unit rfl D hD.2.1 hD.1 (one_dvd _)
    (Nat.coprime_one_right 0) (by simpa using ht)
  have he : Even q := by rw [hq]; exact Even.pow_of_ne_zero even_two (by omega)
  obtain ⟨A,r,hA,ha,hr,hi,-⟩ := double_line hD hd (unit_three (by omega) he h rfl) hu' hu
  have hk : 2 ≤ A.card := by rw [hA.1]; omega
  obtain ⟨g,hg,hg'⟩ := (cyclicGaps A).exists_max_image id
    (card_pos.mp (by rw [(card_sum_cyclicGaps A hA.2.1 hk).1]; omega))
  obtain ⟨T,hT,z,hz⟩ := exists_unique_empty_translate A hA.2.1 hk hg hg'
  have hl := (hA.2.2 T z hz).trans_eq hT
  have hl' : 2*q+3 ≤ g := by
    subst q
    exact two_mul_add_three_le_of_mem_cyclicGaps n (by omega) A hA.2.1 ha r hr hi g hg hl
  obtain ⟨-, -, t, ht'⟩ := cut_of_mem_cyclicGaps hg
  rw [← hA.1]
  exact card_le_h_of_translate_val_lt A hA.2.1 t fun x hx => (ht' x hx).trans_le (by omega)

private theorem cut_five {n : ℕ} (hn : 45 ≤ n) (hq : q = 2^n) (h : q % 7 = 2)
    (D : Finset (ZMod (q^2+q+1))) (hD : GoodLine q D) (hd : ∀ x ∈ D, 2*x ∈ D) :
    q+1 ≤ _root_.Erdos30.h (q^2-q-3) := by
  let M := q^2+q+1
  let j := q/7
  have hj : q = 7*j+2 := by unfold j; omega
  have : NeZero M := ⟨by unfold M; omega⟩
  have ht : 2^45 ≤ q := by rw [hq]; exact Nat.pow_le_pow_right (by decide) hn
  have h7 : 7 ∣ M := ⟨7*j^2+5*j+1, by unfold M; rw [hj]; ring⟩
  have hq' : (q : ZMod M) = 7*j+2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod M) hj
  have hm : (q : ZMod M)^2 + q + 1 = 0 := by exact_mod_cast ZMod.natCast_self M
  have hf : IsUnit (1-2*(q : ZMod M)) := by
    apply IsUnit.of_mul_eq_one (2 + (2*(q : ZMod M)+3)*(4*j+1))
    linear_combination -4*(4*(j : ZMod M)+1)*hm - 4*hq'
  obtain ⟨t,ht7,hmem⟩ := order_seven_point hD rfl hd h7
  have ha : (2*t).Coprime 7 := (Nat.coprime_comm.mp
    (Nat.prime_seven.coprime_iff_not_dvd.mpr
      (fun h' => ht7 ((Nat.prime_seven.dvd_mul.mp h').resolve_left (by decide)))))
  obtain ⟨u,hu,hu',hres⟩ := exists_prescribed_unit rfl D hD.2.1 hD.1 h7 ha
    ((by decide : 2^28 * 7^6 ≤ 2^45).trans ht)
  obtain ⟨A,r,hA,hA',hr,hi,he⟩ := double_line hD hd hf hu' hu
  let L := M/7
  have hl : (7 : ZMod M) * L = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (7*L) M).mpr
      (dvd_of_eq (Nat.mul_div_cancel' h7).symm)
  have hul : u * L = 2 * (t : ZMod M) * L := by
    have e : u.val * L ≡ 2*t*L [MOD M] := by
      have h' := hres.mul_right' L
      rwa [show 7*L = M from Nat.mul_div_cancel' h7] at h'
    have h' := (ZMod.natCast_eq_natCast_iff _ _ M).mpr e
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat] using h'
  have hL : (L : ZMod M) ∈ A := by
    rw [he, mul_assoc, hul, show (1 - 2*(q : ZMod M)) * (2*t*L) = t*L by
      rw [hq']
      linear_combination -((4*(j : ZMod M)+1)*t)*hl]
    exact hmem
  rw [← hA.1]
  exact card_le_h_of_five_gaps hq (by omega) h hA.2.1 hA' hL hr hi
    (by rw [hA.1]; omega) hA.2.2

private theorem binary_line {n : ℕ} (hn : 2 ≤ n) (hq : q = 2^n) :
    ∃ D : Finset (ZMod (q^2+q+1)), GoodLine q D ∧ ∀ x ∈ D, 2*x ∈ D := by
  have hp : IsPrimePow q := (isPrimePow_nat_iff q).mpr ⟨2,n,Nat.prime_two,by omega,hq.symm⟩
  have he : Even q := by rw [hq]; exact Even.pow_of_ne_zero even_two (by omega)
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  obtain ⟨A,hA,hs,hc⟩ := exists_singer_sidon_cover q hp
  obtain ⟨z,hz⟩ := exists_double_translate hp.one_lt he A hA hs
  obtain ⟨D,hD,heq⟩ := pull_line (q := q) (S := A) ⟨hA,hs,hc⟩ isUnit_one z
  simp only [one_mul] at heq
  refine ⟨D,hD,fun x hx => ?_⟩
  rw [heq, show 2*x+z = 2*(x+z)-z by ring]
  exact hz _ ((heq x).mp hx)

/-- At binary orders congruent to two modulo seven we save two more places. -/
theorem binary_five_bound (n : ℕ) (hn : 45 ≤ n) (h : 2^n % 7 = 2) :
    let Q : ℕ := 2^n
    Q+1 ≤ _root_.Erdos30.h (Q^2-Q-3) := by
  obtain ⟨D,hD,hd⟩ := binary_line (by omega : 2 ≤ n) rfl
  exact cut_five hn rfl h D hD hd

/-- A strict additive gain of 3/2 at every binary order from 2^45 on. -/
theorem binary_three_bound (n : ℕ) (hn : 45 ≤ n) :
    let Q : ℕ := 2^n
    Q+1 ≤ _root_.Erdos30.h (Q^2-Q-1) := by
  by_cases h : 2^n % 7 = 2
  · exact (binary_five_bound n hn h).trans (h_mono (by omega))
  obtain ⟨D,hD,hd⟩ := binary_line (by omega : 2 ≤ n) rfl
  exact cut_three (by omega : 28 ≤ n) rfl h D hD hd

/-- In particular the additive difference strictly exceeds 3/2. -/
theorem binary_strict_gain (n : ℕ) (hn : 45 ≤ n) :
    let Q : ℕ := 2^n
    let N : ℕ := Q^2-Q-1
    Real.sqrt N + 3/2 < (_root_.Erdos30.h N : ℝ) := by
  intro Q N
  have hq : 2 ≤ Q := Nat.le_self_pow (by omega) _
  have hN : (N : ℝ) = (Q : ℝ)^2 - Q - 1 := by
    have h : Q+1 ≤ Q^2 := by nlinarith
    unfold N
    rw [Nat.cast_sub (by omega : 1 ≤ Q^2-Q), Nat.cast_sub (by omega : Q ≤ Q^2),
      Nat.cast_pow, Nat.cast_one]
  have he : (2 : ℝ) ≤ Q := by exact_mod_cast hq
  have hs : Real.sqrt N < (Q : ℝ) - 1/2 := by
    apply (Real.sqrt_lt (by positivity) (by linarith)).mpr
    nlinarith
  have hl : (Q : ℝ)+1 ≤ _root_.Erdos30.h N := by exact_mod_cast binary_three_bound n hn
  linarith

end ErdosSwarm.Erdos30
