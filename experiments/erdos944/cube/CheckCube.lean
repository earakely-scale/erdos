import ErdosSwarm

/-!
# Root-import fixture: the cyclic binary-cube family (Erdős #944, t-db3d9cf509)

Run from the repository root: `lake env lean experiments/erdos944/cube/CheckCube.lean`.

For `d ≥ 2` and `B ∈ {4, 6}`: `q = 2 ^ d`, `h = q / 2 = 2 ^ (d - 1)`, `m = (B / 2) ^ d`,
`n = B ^ d + 1`. The sites are `ZMod n`, and the graph joins `u, v` unless `v - u` is
`∑ δ i * B ^ i` with every `δ i ∈ {-1, 0, 1}`.
-/

open ErdosSwarm.Erdos944.Cube

/- The graph is the displayed one. -/

example {B d : ℕ} (u v : CubeSite B d) :
    (cubeGraph B d).Adj u v ↔ ¬ ∃ δ : Fin d → ℤ, (∀ i, |δ i| ≤ 1) ∧
      v - u = ((∑ i : Fin d, δ i * (B : ℤ) ^ (i : ℕ) : ℤ) : ZMod (B ^ d + 1)) :=
  Iff.rfl

/- Uniform `d ≥ 2`, radix 4: `q = 2 ^ d`, `m = 2 ^ d`, `h = 2 ^ (d - 1)`. -/

example {d : ℕ} (hd : 2 ≤ d) : Fintype.card (ZMod (4 ^ d + 1)) = 2 ^ d * 2 ^ d + 1 :=
  (cube_family_four (by omega)).1

example {d : ℕ} (hd : 2 ≤ d) (v : ZMod (4 ^ d + 1)) :
    ((cubeGraph 4 d).induce {v}ᶜ).Colorable (2 ^ d) :=
  (cube_family_four (by omega)).2.1 v

example {d : ℕ} (hd : 2 ≤ d) (S : Finset (ZMod (4 ^ d + 1))) (hS : S.card = 2 ^ d + 1) :
    2 * 2 ^ (d - 1) ≤ ((S ×ˢ S).filter (fun p => (cubeGraph 4 d).Adj p.1 p.2)).card := by
  have h := (cube_family_four (by omega)).2.2.1 S hS
  rwa [← pow_succ', show d - 1 + 1 = d by omega]

example {d : ℕ} (hd : 2 ≤ d) (F : Set (Sym2 (ZMod (4 ^ d + 1)))) (hF : F.ncard < 2 ^ (d - 1))
    (S : Finset (ZMod (4 ^ d + 1)))
    (hS : ((cubeGraph 4 d).deleteEdges F).IsIndepSet (S : Set (ZMod (4 ^ d + 1)))) :
    S.card ≤ 2 ^ d :=
  (cube_family_four (by omega)).2.2.2 F S hF hS

/- Uniform `d ≥ 2`, radix 6: `q = 2 ^ d`, `m = 3 ^ d`, `h = 2 ^ (d - 1)`. -/

example {d : ℕ} (hd : 2 ≤ d) : Fintype.card (ZMod (6 ^ d + 1)) = 2 ^ d * 3 ^ d + 1 :=
  (cube_family_six (by omega)).1

example {d : ℕ} (hd : 2 ≤ d) (v : ZMod (6 ^ d + 1)) :
    ((cubeGraph 6 d).induce {v}ᶜ).Colorable (3 ^ d) :=
  (cube_family_six (by omega)).2.1 v

example {d : ℕ} (hd : 2 ≤ d) (S : Finset (ZMod (6 ^ d + 1))) (hS : S.card = 2 ^ d + 1) :
    2 * 2 ^ (d - 1) ≤ ((S ×ˢ S).filter (fun p => (cubeGraph 6 d).Adj p.1 p.2)).card := by
  have h := (cube_family_six (by omega)).2.2.1 S hS
  rwa [← pow_succ', show d - 1 + 1 = d by omega]

example {d : ℕ} (hd : 2 ≤ d) (F : Set (Sym2 (ZMod (6 ^ d + 1)))) (hF : F.ncard < 2 ^ (d - 1))
    (S : Finset (ZMod (6 ^ d + 1)))
    (hS : ((cubeGraph 6 d).deleteEdges F).IsIndepSet (S : Set (ZMod (6 ^ d + 1)))) :
    S.card ≤ 2 ^ d :=
  (cube_family_six (by omega)).2.2.2 F S hF hS

/- The instances `(B, d) = (4, 2), (6, 2), (4, 3), (6, 3)`, with
`(n, q, m, h) = (17, 4, 4, 2), (37, 4, 9, 2), (65, 8, 8, 4), (217, 8, 27, 4)`. -/

section Instances

/-- All four properties at radix `B`, dimension `d`, with explicit `n, q, m, h`. -/
def Props (B d n q m h : ℕ) : Prop :=
  Fintype.card (ZMod (B ^ d + 1)) = q * m + 1 ∧
  (∀ v : ZMod (B ^ d + 1), ((cubeGraph B d).induce {v}ᶜ).Colorable m) ∧
  (∀ S : Finset (ZMod (B ^ d + 1)), S.card = q + 1 →
    2 * h ≤ ((S ×ˢ S).filter (fun p => (cubeGraph B d).Adj p.1 p.2)).card) ∧
  (∀ (F : Set (Sym2 (ZMod (B ^ d + 1)))) (S : Finset (ZMod (B ^ d + 1))), F.ncard < h →
    ((cubeGraph B d).deleteEdges F).IsIndepSet (S : Set (ZMod (B ^ d + 1))) → S.card ≤ q) ∧
  Fintype.card (ZMod (B ^ d + 1)) = n

example : Props 4 2 17 4 4 2 :=
  have h := cube_family_four (d := 2) (by norm_num)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ZMod.card _⟩

example : Props 6 2 37 4 9 2 :=
  have h := cube_family_six (d := 2) (by norm_num)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ZMod.card _⟩

example : Props 4 3 65 8 8 4 :=
  have h := cube_family_four (d := 3) (by norm_num)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ZMod.card _⟩

example : Props 6 3 217 8 27 4 :=
  have h := cube_family_six (d := 3) (by norm_num)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ZMod.card _⟩

end Instances

/- A direct look at `(4, 2)`: `n = 17`, the close offsets are `±{0, 1, 3, 4, 5}`. -/

example : ¬ (cubeGraph 4 2).Adj (0 : CubeSite 4 2) 5 := by decide
example : (cubeGraph 4 2).Adj (0 : CubeSite 4 2) 2 := by decide

/- Through the accepted criterion `isErdos944_one_of_indep`, at both radices. -/

example {d : ℕ} (hd : 2 ≤ d) :
    _root_.Erdos944.SimpleGraph.IsErdos944 (cubeGraph 4 d) (2 ^ d + 1) 1 :=
  cubeGraph_isErdos944_one (c := 2) le_rfl hd

example {d : ℕ} (hd : 2 ≤ d) :
    _root_.Erdos944.SimpleGraph.IsErdos944 (cubeGraph 6 d) (3 ^ d + 1) 1 :=
  cubeGraph_isErdos944_one (c := 3) (by norm_num) hd

/- `Hyp944Copy` restates `ErdosSwarm.Erdos944.LargeK.Hyp944` from
`ErdosSwarm/Erdos944LargeK.lean` (t-344c9c985a, accepted in `e7b95c6`) verbatim.
Here `q = 2 ^ d`, `m = (B / 2) ^ d` and `r = 2 ^ (d - 1) - 1`. The spanned-edge bound
below gives the hypothesis of `indep_le_of_edges` at these values of `q` and `r`.
In `ErdosSwarm/Erdos944LargeKExport.lean`, `realizable_cube` uses `cube_hyp944_data`, and
`hcube_of_cube` specializes it to radices 4 and 6 for `large_k_for_any_r`. -/

section Gluing

universe u

def Hyp944Copy {V : Type u} (G : SimpleGraph V) (q m r : ℕ) : Prop :=
  Nat.card V = q * m + 1 ∧
  (∀ E : Set (Sym2 V), E.ncard ≤ r → ∀ s : Finset V,
    (G.deleteEdges E).IsIndepSet (s : Set V) → s.card ≤ q) ∧
  ∀ v : V, (G.induce {v}ᶜ).Colorable m

example (B d : ℕ) (hB : B = 4 ∨ B = 6) (hd : 2 ≤ d) :
    Hyp944Copy (cubeGraph B d) (2 ^ d) ((B / 2) ^ d) (2 ^ (d - 1) - 1) :=
  cube_hyp944_data_radix hB (by omega)

example (d : ℕ) (hd : 2 ≤ d) : Hyp944Copy (cubeGraph 4 d) (2 ^ d) (2 ^ d) (2 ^ (d - 1) - 1) :=
  cube_hyp944_data (c := 2) le_rfl (by omega)

example (d : ℕ) (hd : 2 ≤ d) : Hyp944Copy (cubeGraph 6 d) (2 ^ d) (3 ^ d) (2 ^ (d - 1) - 1) :=
  cube_hyp944_data (c := 3) (by norm_num) (by omega)

example (B d : ℕ) (hB : B = 4 ∨ B = 6) (hd : 2 ≤ d) (s : Finset (ZMod (B ^ d + 1)))
    (hs : s.card = 2 ^ d + 1) :
    2 ^ (d - 1) - 1 <
      ((cubeGraph B d).edgeSet ∩ {e : Sym2 (ZMod (B ^ d + 1)) | ∀ x ∈ e, x ∈ s}).ncard := by
  have h := cubeGraph_spanned_edges (B := B) (by omega) (by omega) s hs
  have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  exact (Nat.sub_lt hpos Nat.one_pos).trans_le h

/- The four instances, with `(q, m, r) = (4, 4, 1), (4, 9, 1), (8, 8, 3), (8, 27, 3)`. -/

example : Hyp944Copy (cubeGraph 4 2) 4 4 1 := cube_hyp944_data_radix (Or.inl rfl) (by norm_num)
example : Hyp944Copy (cubeGraph 6 2) 4 9 1 := cube_hyp944_data_radix (Or.inr rfl) (by norm_num)
example : Hyp944Copy (cubeGraph 4 3) 8 8 3 := cube_hyp944_data_radix (Or.inl rfl) (by norm_num)
example : Hyp944Copy (cubeGraph 6 3) 8 27 3 := cube_hyp944_data_radix (Or.inr rfl) (by norm_num)

end Gluing

#print axioms cube_family
#print axioms cubeGraph_isErdos944_one
#print axioms cube_family_four
#print axioms cube_family_six
#print axioms ternary_far_pairs
#print axioms card_le_of_indep_deleteEdges
#print axioms cubeGraph_spanned_edges
#print axioms cube_hyp944_data
#print axioms cube_hyp944_data_radix
