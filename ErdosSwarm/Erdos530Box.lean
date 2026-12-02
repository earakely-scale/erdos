import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Short quotient intervals for Erdős Problem 530

On the box with coordinates `x < w` and `e < L`, replacing the point `x + e*q` by
`x + e*w` preserves equal pair sums when `2*(w-1) < q`. This allows a Sidon set in
`ZMod (L*w)` to be pulled back to the box in `ZMod (L*q)`.
-/

namespace ErdosSwarm.Erdos530

/-- An equality modulo `L*s` determines the remainder below `s` and the quotient modulo `L`.
It therefore persists when the sheet spacing changes from `s` to `t`. -/
private theorem box_modEq_change_width {L s t x y a b : ℕ} (hx : x < s) (hy : y < s)
    (h : x + a * s ≡ y + b * s [MOD L * s]) :
    x + a * t ≡ y + b * t [MOD L * t] := by
  have hxy : x = y := by
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] using h.of_mul_left L
  subst y
  have hab : a ≡ b [MOD L] :=
    Nat.ModEq.mul_right_cancel' (by omega : s ≠ 0) (Nat.ModEq.add_left_cancel' x h)
  exact (hab.mul_right' t).add_left x

/-- The short-box map preserves pair-sum congruences, even for unbounded sheet indices. -/
theorem box_sum_modEq {q w L x₁ x₂ x₃ x₄ e₁ e₂ e₃ e₄ : ℕ} (hw : 2 * (w - 1) < q)
    (h₁ : x₁ < w) (h₂ : x₂ < w) (h₃ : x₃ < w) (h₄ : x₄ < w)
    (h : (x₁ + e₁ * q) + (x₂ + e₂ * q) ≡ (x₃ + e₃ * q) + (x₄ + e₄ * q) [MOD L * q]) :
    (x₁ + e₁ * w) + (x₂ + e₂ * w) ≡ (x₃ + e₃ * w) + (x₄ + e₄ * w) [MOD L * w] := by
  have regroup (x y a b k : ℕ) : (x + a * k) + (y + b * k) = (x + y) + (a + b) * k := by
    rw [add_add_add_comm x _ y, Nat.add_mul]
  simp only [regroup] at h ⊢
  exact box_modEq_change_width (by omega) (by omega) h

/-- The point with coordinates `(x,e)` and sheet spacing `k` is `x + e*k` modulo `L*k`. -/
def boxPoint {w L : ℕ} (k : ℕ) (p : Fin w × Fin L) : ZMod (L * k) :=
  (p.1.val + p.2.val * k : ℕ)

/-- If the box width is at most the sheet spacing, each point determines both coordinates. -/
theorem boxPoint_injective {w L k : ℕ} (hk : w ≤ k) :
    Function.Injective (boxPoint k : Fin w × Fin L → ZMod (L * k)) := by
  rintro ⟨x, e⟩ ⟨y, f⟩ h
  simp only [boxPoint, ZMod.natCast_eq_natCast_iff] at h
  have hx := x.isLt.trans_le hk
  have hxy : x = y := by
    apply Fin.ext
    simpa using box_modEq_change_width (t := 0) hx (y.isLt.trans_le hk) h
  subst y
  have hef : e.val ≡ f.val [MOD L] :=
    Nat.ModEq.mul_right_cancel' (Nat.ne_zero_of_lt hx) (Nat.ModEq.add_left_cancel' x.val h)
  exact Prod.ext rfl (Fin.ext (hef.eq_of_lt_of_lt e.isLt f.isLt))

/-- The points `x + e*q` in the box for which `x + e*w` belongs to `B`. -/
def boxPreimage {L w : ℕ} (q : ℕ) (B : Finset (ZMod (L * w))) : Finset (ZMod (L * q)) :=
  ((Finset.univ : Finset (Fin w × Fin L)).filter fun p => boxPoint w p ∈ B).image (boxPoint q)

/-- With sheet spacing equal to the width, the box coordinates enumerate every residue once. -/
theorem boxPoint_bijective {w L : ℕ} (hL : 0 < L) (hw : 0 < w) :
    Function.Bijective (boxPoint w : Fin w × Fin L → ZMod (L * w)) := by
  have : NeZero (L * w) := ⟨(Nat.mul_pos hL hw).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨boxPoint_injective le_rfl, ?_⟩
  simp [ZMod.card, Nat.mul_comm]

/-- Pulling a set back into a box with sheet spacing at least its width preserves its size. -/
theorem card_boxPreimage {q w L : ℕ} (hL : 0 < L) (hw : 0 < w) (hwq : w ≤ q)
    (B : Finset (ZMod (L * w))) : (boxPreimage q B).card = B.card := by
  rw [boxPreimage, Finset.card_image_of_injective _ (boxPoint_injective hwq)]
  exact Finset.card_bijective (boxPoint w) (boxPoint_bijective hL hw) (by simp)

/-- The preimage in a short box of a Sidon set modulo `L*w` is Sidon modulo `L*q`. -/
theorem isSidon_boxPreimage {q w L : ℕ} (hw : 2 * (w - 1) < q)
    (B : Finset (ZMod (L * w))) (hB : IsSidon (B : Set (ZMod (L * w)))) :
    IsSidon (boxPreimage q B : Set (ZMod (L * q))) := by
  intro a ha c hc b hb d hd h
  simp only [boxPreimage, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at ha hc hb hd
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hc
  obtain ⟨s, hs, rfl⟩ := hb
  obtain ⟨t, ht, rfl⟩ := hd
  simp only [boxPoint, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at h
  have hsum : boxPoint w p + boxPoint w s = boxPoint w r + boxPoint w t := by
    simpa only [boxPoint, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] using
      box_sum_modEq hw p.1.isLt s.1.isLt r.1.isLt t.1.isLt h
  have lift_eq {u v : Fin w × Fin L} (huv : boxPoint w u = boxPoint w v) :
      boxPoint q u = boxPoint q v := by
    simp only [boxPoint, ZMod.natCast_eq_natCast_iff] at huv ⊢
    exact box_modEq_change_width u.1.isLt v.1.isLt huv
  rcases hB _ hp _ hr _ hs _ ht hsum with heq | heq
  · exact Or.inl ⟨lift_eq heq.1, lift_eq heq.2⟩
  · exact Or.inr ⟨lift_eq heq.1, lift_eq heq.2⟩

end ErdosSwarm.Erdos530
