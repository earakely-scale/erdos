import ErdosSwarm

/-! Five estimates for a normalized Singer line. -/
open Finset ErdosSwarm.Erdos30

variable {K : Type*} [Field K] {q e G L : ℕ} {t : K}
    (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (S : Finset (ZMod (q^2+q+1))) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hs : ∀ i : ℕ, ↑i ∈ S ↔ 1+t^i+t^((q+1)*i) = 0)
    (hG : G ∈ cyclicGaps S) (hmax : ∀ g ∈ cyclicGaps S, g ≤ G)

include hq ht hS hs hG hmax

example (hk : 2 ≤ S.card) (hL : L+2*e = 2*(q-1)) :
    (e+1)*(e+2) ≤ ∑ g ∈ cyclicGaps S, (g-L) :=
  long_gap_excess hq ht S hS hs hG hmax hk hL

example (hk : 2 ≤ S.card) (hL : L+2*e = 2*(q-1)) :
    (e+1)*(e+2) ≤ #{g ∈ cyclicGaps S | L < g} * (G-L) :=
  long_gap_count hq ht S hS hs hG hmax hk hL

example (hc : S.card = q+1) {r : ℕ} (hr : r < q) :
    r*(r+1) ≤ 1 + ∑ g ∈ cyclicGaps S, (2*r-g) :=
  short_gap_sum hq ht S hS hs hG hmax hc hr

example (hc : S.card = q+1) (hl : 2 ≤ L) (hL : L+2*e = 2*(q-1)) :
    ((e+1)*(e+2))^2 ≤ 4*q^3 * #{g ∈ cyclicGaps S | L < g}^2 :=
  long_gap_frequency hq ht S hS hs hG hmax hc hl hL

example (hc : S.card = q+1) (hL : L+2*e = 2*(q-1)) {k : ℕ}
    (h : #{g ∈ cyclicGaps S | L < g} * k < (e+1)*(e+2)) :
    q+1 ≤ _root_.Erdos30.h (q^2+q+1-(L+k)) :=
  cut_of_long_gap_count hq ht S hS hs hG hmax hL hc h

#print axioms long_gap_excess
#print axioms long_gap_count
#print axioms short_gap_sum
#print axioms long_gap_frequency
#print axioms cut_of_long_gap_count
