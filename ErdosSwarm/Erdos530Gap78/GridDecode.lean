import ErdosSwarm.Erdos530Gap78.GridCheck

/-!
# Reading a successful 77/78 grid check

The evaluator prepares a packed ordinate vector and a residual budget for each
witness. Its continuation receives these pairs in the same order as the list
of witnesses, so the index in each peak block identifies an original witness.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

private def prep78 (first last lo n : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  let X := xP (knotsP w.1) w.2
  let Y := yP first last lo n X
  (Y, budgetP n w.1 w.2 X Y)

/- Prove the nested continuation identity on variables so the kernel can use
its equality without expanding an entire packed 769-node vector. -/
private theorem force_witness78 {α : Type} (h : ℕ) (knots residuals minima : ℕ → ℕ)
    (budget : ℕ → ℕ → ℕ → ℕ) (consume : ℕ → ℕ → α) :
    (forceN h fun H => forceN (knots H) fun K => forceN (residuals K) fun X =>
      forceN (minima X) fun Y => forceN (budget H X Y) fun b => consume Y b) =
      (let X := residuals (knots h); let Y := minima X; consume Y (budget h X Y)) := rfl

private theorem prepared78_cons (a b lo n H L : ℕ) (ws : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool) :
    prepared78 a b lo n ((H, L) :: ws) k =
      (Nat.blt 0 L && (Nat.blt L 12288000 &&
        prepared78 a b lo n ws (fun ps => k (prep78 a b lo n (H, L) :: ps)))) := by
  refine (prepared78.eq_2 a b lo n k H L ws).trans ?_
  refine congrArg (fun z => Nat.blt 0 L && (Nat.blt L 12288000 && z)) ?_
  exact force_witness78 H knotsP (fun KN => xP KN L) (yP a b lo n) (fun H X Y => budgetP n H L X Y)
    (fun Y bud => prepared78 a b lo n ws (fun ps => k ((Y, bud) :: ps)))

private theorem prepared78_spec (first last lo n : ℕ) (ws : List (ℕ × ℕ)) :
    ∀ k : List (ℕ × ℕ) → Bool, prepared78 first last lo n ws k = true →
      (∀ w ∈ ws, 0 < w.2 ∧ w.2 < 12288000) ∧ k (ws.map (prep78 first last lo n)) = true := by
  induction ws with
  | nil =>
    intro k h
    exact ⟨by simp, (prepared78.eq_1 ..).symm.trans h⟩
  | cons w ws ih =>
    obtain ⟨H, L⟩ := w
    intro k h
    rw [prepared78_cons] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hL₀, hL₁, hr⟩ := h
    obtain ⟨hws, hk⟩ := ih _ hr
    exact ⟨List.forall_mem_cons.mpr ⟨⟨hL₀, hL₁⟩, hws⟩, hk⟩

/-- A passing group test supplies a checked integer comparison for every
orientation and every inward peak distance from 0 to 217. -/
theorem facts_of_check78 {first last : ℕ} {ws left right : List (ℕ × ℕ)}
    (h : gridCheck78 first last ws left right = true) :
    first ≤ last ∧ last ≤ 384 ∧ ∀ (σ : Bool) (p : ℕ), p ≤ 217 →
      ∃ w ∈ ws, ∃ l e, 0 < w.2 ∧ w.2 < 12288000 ∧ l ≤ p ∧ p ≤ e ∧ e ≤ 217 ∧
        20000000 * ∑ s ∈ range (cnt78 first last),
          (y78 first last (lo78 first) w.1 w.2 s -
            z78 (lo78 first) (node78 (last + 1)) l e σ s) ^ 2 <
          budget78 first last (lo78 first) (cnt78 first last) w.1 w.2 := by
  let lo := lo78 first
  let n := cnt78 first last
  let f := node78 (last + 1)
  let prep := ws.map (prep78 first last lo n)
  have hg : first ≤ last ∧ last ≤ 384 ∧
      prepared78 first last lo n ws (fun ps =>
        peaksOK78 ps lo n f false left 0 && peaksOK78 ps lo n f true right 0) = true := by
    simpa only [gridCheck78, Bool.and_eq_true, forceN_eq, Nat.ble_eq, lo, lo78, n, cnt78, f] using h
  obtain ⟨hfl, hl, hprep⟩ := hg
  obtain ⟨hlevel, hblocks⟩ := prepared78_spec first last lo n ws _ hprep
  have hb : peaksOK78 prep lo n f false left 0 = true ∧ peaksOK78 prep lo n f true right 0 = true :=
    (Bool.and_eq_true ..).mp hblocks
  refine ⟨hfl, hl, fun σ p hp => ?_⟩
  have hor : peaksOK78 prep lo n f σ (if σ then right else left) 0 = true := by
    cases σ
    · exact hb.1
    · exact hb.2
  obtain ⟨l, e, idx, hlp, hpe, he, hblock⟩ := peaksOK78_spec prep lo n f σ _ 0 hor p (Nat.zero_le _) hp
  rcases nth78_mem prep idx with hzero | hmem
  · rw [hzero] at hblock
    exact False.elim ((Nat.not_lt_zero _) (Nat.blt_eq.mp hblock))
  · obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
    obtain ⟨h0, h1⟩ := hlevel w hw
    refine ⟨w, hw, l, e, h0, h1, hlp, hpe, he, ?_⟩
    rw [← heq] at hblock
    simp only [prep78, lo, n] at hblock
    have hnum := (blockOK78_iff hfl hl w.1 h1 _ f l e σ).mp hblock
    rwa [budgetP_eq hfl hl w.1 h1] at hnum

end ErdosSwarm.Erdos530Gap78
