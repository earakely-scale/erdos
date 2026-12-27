import ErdosSwarm.Erdos530HPerfectPieces

/-!
# Erdős #530 BOUND P9ed: independent-set blow-ups keep h-perfection

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD8.md` §1. `H.comap f` is the blow-up of
`H` whose part over `w` is the fibre of `f`: parts are independent, and two parts are completely
joined or not joined at all, as in `H`.

**Lean-checked here:** the replication lemma `HPerfect.comap`; the transfer of deletion sets
`HPerfect.comap_deletion`; in a blown-up wheel every induced subgraph that is not h-perfect contains
a hub (`exists_hub_of_not_hPerfect`); odd wheels with at least five rim vertices are not h-perfect
(`not_hPerfect_wheel`).

**Not Lean-checked:** the terminal outputs of SIGFOLD5/6 and the count `τ_nhp = kT` on them. No bound
for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V W : Type*}

/-- Setting one coordinate to `0` keeps a point in the stable-set polytope. -/
lemma update_zero_mem_stab [DecidableEq V] {G : SimpleGraph V} {y : V → ℚ} (hy : y ∈ stab G)
    (v : V) : Function.update y v 0 ∈ stab G := by
  classical
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun y => Function.update y v 0
      map_add' := fun a b => by
        ext u; by_cases h : u = v <;> simp [h]
      map_smul' := fun a b => by
        ext u; by_cases h : u = v <;> simp [h] }
  have key : stab G ⊆ L ⁻¹' stab G := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨S \ {v}, hS.mono Set.sdiff_subset, ?_⟩
    ext u
    by_cases h : u = v <;> simp [L, Set.indicator_apply, h]
  exact key hy

/-- The stable-set polytope of a finite graph is closed downwards in the nonnegative orthant. -/
theorem mem_stab_of_le [Finite V] {G : SimpleGraph V} {x y : V → ℚ} (hy : y ∈ stab G)
    (h0 : ∀ v, 0 ≤ x v) (hxy : ∀ v, x v ≤ y v) : x ∈ stab G := by
  classical
  cases nonempty_fintype V
  have key : ∀ s : Finset V, (fun v => if v ∈ s then x v else y v) ∈ stab G := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | insert v s hv ih =>
      set z : V → ℚ := fun v => if v ∈ s then x v else y v with hz
      have zv : z v = y v := by simp [hz, hv]
      have e : (fun u => if u ∈ insert v s then x u else y u) = Function.update z v (x v) := by
        ext u
        by_cases h : u = v
        · subst h; simp
        · simp [h, hz]
      rw [e]
      rcases (h0 v).eq_or_lt with h | h
      · rw [← h]; exact update_zero_mem_stab ih v
      · have hyv : 0 < y v := h.trans_le (hxy v)
        have := (convex_convexHull ℚ _) ih (update_zero_mem_stab ih v)
          (a := x v / y v) (b := 1 - x v / y v) (by positivity)
          (by rw [sub_nonneg, div_le_one hyv]; exact hxy v) (by ring)
        have e' : Function.update z v (x v) =
            (x v / y v) • z + (1 - x v / y v) • Function.update z v 0 := by
          ext u
          by_cases h : u = v
          · subst h; simp [zv, hyv.ne']
          · simp [h]; ring
        rw [e']; exact this
  simpa using key Finset.univ

/-- **Replication lemma.** Replacing each vertex of an h-perfect graph by an independent set
(possibly empty) keeps the graph h-perfect: `H.comap f` joins `u, v` exactly when `H` joins
`f u, f v`. -/
theorem HPerfect.comap [Finite V] {H : SimpleGraph W} (hH : HPerfect H) (f : V → W) :
    HPerfect (H.comap f) := by
  classical
  cases nonempty_fintype V
  intro x hx
  -- choose a heaviest vertex in each nonempty part
  have pick : ∀ w : Set.range f, ∃ u, f u = w ∧ ∀ v, f v = w → x v ≤ x u := by
    rintro ⟨_, v₀, rfl⟩
    obtain ⟨u, hu, hmax⟩ := (Finset.univ.filter fun v => f v = f v₀).exists_max_image x
      ⟨v₀, by simp⟩
    exact ⟨u, by simpa using hu, fun v hv => hmax v (by simpa using hv)⟩
  choose u hu hmax using pick
  let H' := H.induce (Set.range f)
  have uinj : Function.Injective u := fun a b h => Subtype.ext (by rw [← hu a, ← hu b, h])
  let e : H' ↪g H.comap f :=
    { toFun := u, inj' := uinj, map_rel_iff' := by intro a b; simp [H', hu] }
  have hy : InHStab H' (x ∘ u) := by
    refine ⟨fun w => hx.nonneg _, fun K hK => ?_, fun w c hc ho => ?_⟩
    · have := hx.clique (K.map ⟨u, uinj⟩) (by
        intro a ha b hb hab
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        exact e.map_rel_iff.2 (hK ha hb fun h => hab (by rw [h])))
      simpa using this
    · have := hx.cycle _ (c.map e.toHom) (hc.map e.injective) (by simpa using ho)
      simpa [Walk.support_map, ← List.map_tail, e, Function.comp_def] using this
  have hy' := (hH.of_embedding (Embedding.induce (Set.range f))) _ hy
  -- pull the stable sets back along `f`
  have pull : stab H' ⊆ LinearMap.funLeft ℚ ℚ (Set.rangeFactorization f) ⁻¹'
      stab (H.comap f) := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨Set.rangeFactorization f ⁻¹' S, fun a ha b hb _ hadj => ?_, rfl⟩
    exact hS ha hb (fun h => H.loopless.irrefl (f a)
      (by have h' := congrArg Subtype.val h; change f a = f b at h'; rw [comap_adj, ← h'] at hadj
          exact hadj)) hadj
  exact mem_stab_of_le (pull hy') hx.nonneg fun v => hmax ⟨f v, v, rfl⟩ v rfl

/-- A blow-up with no empty part is h-perfect exactly when the original graph is. -/
theorem hPerfect_comap_iff [Finite V] {H : SimpleGraph W} {f : V → W}
    (hf : Function.Surjective f) : HPerfect (H.comap f) ↔ HPerfect H := by
  refine ⟨fun h => h.of_embedding (⟨⟨Function.surjInv hf, Function.injective_surjInv hf⟩, ?_⟩ :
    H ↪g H.comap f), fun h => h.comap f⟩
  intro a b
  simp [Function.surjInv_eq hf]

/-- If deleting `D` makes `H` h-perfect, deleting the parts over `D` makes the blow-up h-perfect. -/
theorem HPerfect.comap_deletion [Finite V] {H : SimpleGraph W} {D : Set W}
    (hH : HPerfect (H.induce {w | w ∉ D})) (f : V → W) :
    HPerfect ((H.comap f).induce {v | f v ∉ D}) :=
  hH.comap (fun v : {v | f v ∉ D} => (⟨f v, v.2⟩ : {w | w ∉ D}))

/-- The wheel: the hub `none` joined to every vertex of the rim `cycleGraph n`. -/
def wheel (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => (cycleGraph n).Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h <;>
      first | trivial | exact SimpleGraph.Adj.symm (G := cycleGraph n) h⟩
  loopless := ⟨by rintro (_ | a) h; exacts [h, (cycleGraph n).loopless.irrefl _ h]⟩

/-- In a blown-up wheel, every induced subgraph that is not h-perfect contains a hub. -/
theorem exists_hub_of_not_hPerfect [Finite V] {n : ℕ} (f : V → Option (Fin n)) {U : Set V}
    (hU : ¬ HPerfect (((wheel n).comap f).induce U)) : ∃ v ∈ U, f v = none := by
  by_contra! h
  refine hU ?_
  have g : ∀ v : U, ∃ a, f v = some a := fun v => Option.ne_none_iff_exists'.1 (h v v.2)
  choose g hg using g
  have e : ((wheel n).comap f).induce U = (cycleGraph n).comap g := by
    ext a b
    simp only [comap_adj, Function.Embedding.subtype_apply, hg]
    rfl
  rw [e]
  exact (hPerfect_cycleGraph n).comap g

/-- The difference of two residues, without `%`. -/
lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  have ha := a.2
  have hb := b.2
  rw [Fin.sub_def]
  split_ifs with h
  · change (n - b.val + a.val) % n = _
    rw [show n - b.val + a.val = n + (a.val - b.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- A cycle on at least four vertices has no triangle. -/
lemma cycleGraph_no_triangle {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n} (h1 : (cycleGraph n).Adj a b)
    (h2 : (cycleGraph n).Adj b c) (h3 : (cycleGraph n).Adj a c) : False := by
  rw [cycleGraph_adj'] at h1 h2 h3
  simp only [fin_sub_val] at h1 h2 h3
  have := a.2
  have := b.2
  have := c.2
  split_ifs at h1 h2 h3 <;> omega

/-- A sum over a set of vertices of the wheel splits into the hub and the rim. -/
lemma sum_wheel {n : ℕ} (K : Finset (Option (Fin n))) (w : Option (Fin n) → ℚ) :
    ∑ v ∈ K, w v = (if none ∈ K then w none else 0) + ∑ a ∈ K.eraseNone, w (some a) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not K (· = none)]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_ite_eq' K none w]
  · symm
    refine Finset.sum_bij (fun a _ => some a) ?_ ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; simpa using h
    · rintro (_ | a) h
      · simp at h
      · exact ⟨a, by simpa using h, rfl⟩
    · intro a _; rfl

/-- A clique of a wheel with at least four rim vertices has at most two rim vertices. -/
lemma card_clique_wheel_le {n : ℕ} (hn : 4 ≤ n) {K : Finset (Option (Fin n))}
    (hK : (wheel n).IsClique (K : Set (Option (Fin n)))) : K.eraseNone.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  rw [Finset.mem_eraseNone] at ha hb hc
  exact cycleGraph_no_triangle hn (hK ha hb (by simpa using hab)) (hK hb hc (by simpa using hbc))
    (hK ha hc (by simpa using hac))

/-- Odd wheels with at least five rim vertices are not h-perfect. -/
theorem not_hPerfect_wheel {r : ℕ} (hr : 2 ≤ r) : ¬ HPerfect (wheel (2 * r + 1)) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  refine not_hPerfect_of_cert (x := fun _ => 1 / 3) ⟨fun _ => by norm_num, fun K hK => ?_,
    fun v c hc _ => ?_⟩ (fun o => o.elim ((j : ℚ) + 1) fun _ => 1) fun S hS => ?_
  · have h : (K.eraseNone.card : ℚ) ≤ 2 := by
      exact_mod_cast card_clique_wheel_le (by omega) hK
    rw [sum_wheel, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> linarith
  · have h : (3 : ℚ) ≤ c.length := by exact_mod_cast hc.three_le_length
    simp only [List.map_const', List.sum_replicate, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel, nsmul_eq_mul]
    linarith
  · have hR : ∑ v, (Option.elim v ((j : ℚ) + 1) fun _ : Fin (2 * (j + 1) + 1) => 1) * (1 / 3) =
        j + 1 + 1 / 3 := by
      rw [Fintype.sum_option]
      simp
      ring
    rw [hR, sum_wheel]
    by_cases h : none ∈ S
    · have hE : S.eraseNone = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        exact hS h (Finset.mem_eraseNone.1 ha) (by simp) trivial
      simp [h, hE]
    · have hI : (cycleGraph (2 * j + 3)).IsIndepSet (S.eraseNone : Set (Fin (2 * j + 3))) := by
        intro a ha b hb hab hadj
        exact hS (Finset.mem_eraseNone.1 ha) (Finset.mem_eraseNone.1 hb) (by simpa using hab) hadj
      have := sum_cycleGraph_le (inHStab_indicator hI)
      simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter] at this
      simp only [h, if_false, Option.elim, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add]
      exact this.trans_lt (by linarith)

end ErdosSwarm.Erdos530HPerfect
