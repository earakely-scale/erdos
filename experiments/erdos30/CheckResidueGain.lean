import ErdosSwarm

/-!
# Tests for Erdos30ResidueGain
-/

open Finset ErdosSwarm.Erdos30 ErdosSwarm.Erdos30.TwoWidths

example {J : ℕ} [NeZero J] {n b q : ℕ} {A : Finset ℕ} (ha : ∀ a ∈ A, a < J) (hq : 0 < q)
    (hb : 0 < b) (h : n+1 = 10*b) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    120 * (V/J) + (121*total J A n (p n) - total J A n (box b))/q ≤
      121*energy J A q n (p n) - energy J A q n (box b) :=
  ErdosSwarm.Erdos30.TwoWidths.residue_gain ha hq hb h

#print axioms ErdosSwarm.Erdos30.TwoWidths.residue_gain

example {n b N q : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (hq : 0 < q) (hb : 0 < b) (h : n+1 = 10*b)
    {l : ℕ} (hl : l*n ≤ N+n) (hp : (n:ℝ)^3 ≤ 2^l) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    let m := mask q n (p n)
    let z := mask q n (box b)
    let k : ℝ := A.card
    let L : ℝ := N+n
    120 * (V/L) + 121 * (k^2 / (L - (n-1)/3 + 4)) / q ≤
      121*m - z + 1/q + (k-1)*(121*(∑ i ∈ range n, p n i ^ 2) - (1-1/q)*(1/b)) :=
  ErdosSwarm.Erdos30.TwoWidths.variance_mask hA hs hq hb h hl hp

#print axioms ErdosSwarm.Erdos30.TwoWidths.variance_mask

example {n b N q : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (hne : A.Nonempty) (hq : 0 < q) (hb : 0 < b) (h : n+1 = 10*b)
    {l : ℕ} (hl : l*n ≤ N+n) (hp : (n:ℝ)^3 ≤ 2^l) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    let k : ℝ := A.card
    let L : ℝ := N+n
    120 * (V/L) * q + 121 * (k^2 / (L - (n-1)/3 + 4)) ≤
      121 + 242*q/(n+1) + (k-1)*(484*q/(3*n) - (q-1)/b) :=
  ErdosSwarm.Erdos30.TwoWidths.variance_two_widths hA hs hne hq hb h hl hp

#print axioms ErdosSwarm.Erdos30.TwoWidths.variance_two_widths

example {A : Finset ℕ} (ha : A ⊆ Icc 1 81) (hs : IsSidon (A : Set ℕ)) (hne : A.Nonempty) :
    let V := ∑ r ∈ range 1, (((A.filter fun a => a % 1 = r).card:ℝ) - A.card/1)^2
    let k : ℝ := A.card
    let L : ℝ := 81+9
    120 * (V/L) * 1 + 121 * (k^2 / (L - (9-1)/3 + 4)) ≤
      121 + 242*1/(9+1) + (k-1)*(484*1/(3*9) - (1-1)/1) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using
    variance_two_widths (n := 9) (q := 1) (b := 1) (l := 10) ha hs hne
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
