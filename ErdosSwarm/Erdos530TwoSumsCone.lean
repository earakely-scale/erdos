import ErdosSwarm.Erdos530SinglePairHPerfect

/-!
# Erdős #530 P9dn: two sums and one difference, the self-paired classes

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/TWO_SUMS.md`, the cone case. A graph `G`
has its vertices placed in `ℤ` by `f`, and every edge has sum `s₁`, sum `s₂ = s₁ + g * D` or
difference `d = g * E`, where `0 < g`. Put `h v = 2 * f v - s₁`. The self-paired classes of the
paper are `A₀ = {v | 2 * g ∣ h v}` and `A₁ = {v | 2 * g ∣ h v - g}`; together they are the sites
with `g ∣ h v`.

**Lean-checked here:**

* `dvd_two_iff_of_two_sums`: every edge stays inside `A₀`, inside `A₁`, or outside both.
* `colorable_two_of_two_sums`: if `D` is even and `E` is odd, `G` is 2-colourable on `A₁`.
* `exists_map_coneModel_zero`: if `f` is injective, `G` on `A₀` maps injectively into the explicit
  graph `coneModel D E` on `ℤ`, whose edges have sum `0`, sum `D` or difference `E`.
* `exists_map_coneModel_one`: the same for `A₁` if `D` is odd.
* `hPerfect_selfPaired_of_coneModel`: if `D` or `E` is odd and all graphs on finite sets of sites
  with edges from `coneModel D E` are h-perfect, then so is `G` on `{v | g ∣ h v}`.

**Not Lean-checked:** the hypothesis of the last result, that is, h-perfection of the finite
subgraphs of `coneModel D E`. It is proved only on paper, in TWO_SUMS.md §§2-7. The classes with
`¬ g ∣ h v` (the cylinder case) are not treated here. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect

open SimpleGraph Erdos530SinglePairHPerfect

/-- The model of the cone case: distinct integers are joined when their sum is `0` or `D`, or their
difference is `E`. -/
def coneModel (D E : ℤ) : SimpleGraph ℤ :=
  .fromRel fun m n => m + n = 0 ∨ m + n = D ∨ |m - n| = E

variable {V : Type*} {G : SimpleGraph V} {f : V → ℤ} {s₁ g D E : ℤ}

/-- Every edge keeps the classes `A₀` and `A₁`. -/
theorem dvd_two_iff_of_two_sums
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    {u v : V} (h : G.Adj u v) :
    (2 * g ∣ 2 * f u - s₁ ↔ 2 * g ∣ 2 * f v - s₁) ∧
    (2 * g ∣ 2 * f u - s₁ - g ↔ 2 * g ∣ 2 * f v - s₁ - g) := by
  rcases hG u v h with h | h | h
  · constructor <;> constructor <;> rintro ⟨k, hk⟩
    exacts [⟨-k, by linarith⟩, ⟨-k, by linarith⟩, ⟨-k - 1, by linarith⟩, ⟨-k - 1, by linarith⟩]
  · constructor <;> constructor <;> rintro ⟨k, hk⟩
    exacts [⟨D - k, by linarith⟩, ⟨D - k, by linarith⟩, ⟨D - k - 1, by linarith⟩,
      ⟨D - k - 1, by linarith⟩]
  · rcases abs_choice (f u - f v) with e | e <;> rw [e] at h <;>
      constructor <;> constructor <;> rintro ⟨k, hk⟩
    exacts [⟨k - E, by linarith⟩, ⟨k + E, by linarith⟩, ⟨k - E, by linarith⟩, ⟨k + E, by linarith⟩,
      ⟨k + E, by linarith⟩, ⟨k - E, by linarith⟩, ⟨k + E, by linarith⟩, ⟨k - E, by linarith⟩]

/-- If `D` is even and `E` is odd, the class `A₁` is 2-colourable: colour `v` by the parity of
`(h v - g) / (2 * g)`. -/
theorem colorable_two_of_two_sums (hg : 0 < g)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    (hD : Even D) (hE : Odd E) : (G.induce {v | 2 * g ∣ 2 * f v - s₁ - g}).Colorable 2 := by
  choose k hk using fun v : {v | 2 * g ∣ 2 * f v - s₁ - g} => v.2
  have c : ∀ z, 2 * g * z = 0 → z = 0 := fun z hz =>
    (mul_eq_zero.1 hz).resolve_left (by positivity)
  refine (Coloring.mk (fun v => decide (Even (k v))) fun {u v} huv => ?_ :
    (G.induce {v | 2 * g ∣ 2 * f v - s₁ - g}).Coloring Bool).colorable
  have hu := hk u
  have hv := hk v
  obtain ⟨a, rfl⟩ := hD
  obtain ⟨b, rfl⟩ := hE
  have key : Even (k u) ↔ ¬ Even (k v) := by
    rw [Int.even_iff, Int.even_iff]
    rcases hG u v huv with h | h | h
    · have := c (k u + k v + 1) (by linarith)
      omega
    · have := c (k u + k v + 1 - (a + a)) (by linarith)
      omega
    · rcases abs_choice (f u - f v) with e | e <;> rw [e] at h
      · have := c (k u - k v - (2 * b + 1)) (by linarith)
        omega
      · have := c (k u - k v + (2 * b + 1)) (by linarith)
        omega
  intro e
  have := decide_eq_decide.1 e
  tauto

/-- Dividing `h`, or its reflection `g * D - h`, by `2 * g` maps a class into `coneModel D E`. -/
private lemma map_coneModel (hg : 0 < g)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    (hf : Function.Injective f) {A : Set V} (φ : A → ℤ)
    (hφ : (∀ v : A, 2 * f v - s₁ = 2 * g * φ v) ∨ ∀ v : A, g * D - (2 * f v - s₁) = 2 * g * φ v) :
    Function.Injective φ ∧ G.induce A ≤ (coneModel D E).comap φ := by
  have c : ∀ z, 2 * g * z = 0 → z = 0 := fun z hz =>
    (mul_eq_zero.1 hz).resolve_left (by positivity)
  have inj : Function.Injective φ := by
    intro u v e
    refine Subtype.ext (hf ?_)
    rcases hφ with hφ | hφ <;>
    · have hu := hφ u
      have hv := hφ v
      rw [e] at hu
      linarith
  refine ⟨inj, fun u v huv => ?_⟩
  rw [comap_adj, coneModel, fromRel_adj]
  refine ⟨inj.ne huv.ne, .inl ?_⟩
  rcases hG u v huv with h | h | h
  · rcases hφ with hφ | hφ
    · exact .inl (c _ (by linarith [hφ u, hφ v]))
    · exact .inr (.inl (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v]))))
  · rcases hφ with hφ | hφ
    · exact .inr (.inl (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v]))))
    · exact .inl (c _ (by linarith [hφ u, hφ v]))
  · have hE : 0 ≤ E := nonneg_of_mul_nonneg_right (h ▸ abs_nonneg _) hg
    refine .inr (.inr ((abs_eq hE).2 ?_))
    rcases abs_choice (f u - f v) with e | e <;> rw [e] at h <;> rcases hφ with hφ | hφ
    · exact .inl (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v])))
    · exact .inr (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v])))
    · exact .inr (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v])))
    · exact .inl (sub_eq_zero.1 (c _ (by linarith [hφ u, hφ v])))

/-- The class `A₀` maps injectively into `coneModel D E`, by `h / (2 * g)`. -/
theorem exists_map_coneModel_zero (hg : 0 < g)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    (hf : Function.Injective f) :
    ∃ φ : {v | 2 * g ∣ 2 * f v - s₁} → ℤ, Function.Injective φ ∧
      G.induce {v | 2 * g ∣ 2 * f v - s₁} ≤ (coneModel D E).comap φ := by
  choose k hk using fun v : {v | 2 * g ∣ 2 * f v - s₁} => v.2
  exact ⟨k, map_coneModel hg hG hf k (.inl hk)⟩

/-- If `D` is odd, the class `A₁` maps injectively into `coneModel D E`, by
`(g * D - h) / (2 * g)`. -/
theorem exists_map_coneModel_one (hg : 0 < g)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    (hf : Function.Injective f) (hD : Odd D) :
    ∃ φ : {v | 2 * g ∣ 2 * f v - s₁ - g} → ℤ, Function.Injective φ ∧
      G.induce {v | 2 * g ∣ 2 * f v - s₁ - g} ≤ (coneModel D E).comap φ := by
  choose k hk using fun v : {v | 2 * g ∣ 2 * f v - s₁ - g} => v.2
  obtain ⟨a, rfl⟩ := hD
  exact ⟨fun v => a - k v, map_coneModel hg hG hf _ (.inr fun v => by linarith [hk v])⟩

/-- **The self-paired classes reduce to one graph on `ℤ`.** The hypothesis `hM` says that every
graph on a finite set of integers with edges from `coneModel D E` is h-perfect. It is an assumption
here: it is proved only on paper, in TWO_SUMS.md, and not in Lean. -/
theorem hPerfect_selfPaired_of_coneModel [Finite V] (hg : 0 < g)
    (hG : ∀ u v, G.Adj u v → f u + f v = s₁ ∨ f u + f v = s₁ + g * D ∨ |f u - f v| = g * E)
    (hf : Function.Injective f) (hDE : Odd D ∨ Odd E)
    (hM : ∀ (S : Set ℤ) (H : SimpleGraph S), S.Finite → H ≤ (coneModel D E).induce S →
      HPerfect H) :
    HPerfect (G.induce {v | g ∣ 2 * f v - s₁}) := by
  -- transport along an injective map into the model
  have key : ∀ A : Set V, (∃ φ : A → ℤ, Function.Injective φ ∧
      G.induce A ≤ (coneModel D E).comap φ) → HPerfect (G.induce A) := by
    rintro A ⟨φ, hφ, hle⟩
    let e : A ↪ Set.range φ := (Equiv.ofInjective φ hφ).toEmbedding
    refine (hM (Set.range φ) ((G.induce A).map e) (Set.finite_range φ) ?_).of_embedding
      (Embedding.map e _)
    rintro _ _ ⟨-, x, y, hxy, rfl, rfl⟩
    exact hle hxy
  have h0 := key _ (exists_map_coneModel_zero hg hG hf)
  have h1 : HPerfect (G.induce {v | 2 * g ∣ 2 * f v - s₁ - g}) := by
    rcases Int.even_or_odd D with hD | hD
    · exact hPerfect_of_colorable_two (colorable_two_of_two_sums hg hG hD
        (hDE.resolve_left (Int.not_odd_iff_even.2 hD)))
    · exact key _ (exists_map_coneModel_one hg hG hf hD)
  let X : Set V := {v | g ∣ 2 * f v - s₁}
  let A : Set X := {x | 2 * g ∣ 2 * f x - s₁}
  let B : Set X := {x | 2 * g ∣ 2 * f x - s₁ - g}
  have disj : ∀ x, x ∈ A → x ∈ B → False := by
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have : g * (2 * (a - b) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  refine HPerfect.of_clique_cover (A := A) (B := B) ?_ ?_ ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := x.2
    rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
    · exact .inl ⟨a, by linarith⟩
    · exact .inr ⟨a, by linarith⟩
  · exact fun x hx => (disj x hx.1 hx.2).elim
  · exact fun x hx y hy e => disj y ((dvd_two_iff_of_two_sums hG e).1.1 hx.1) hy.1
  · let i : (G.induce X).induce A ↪g G.induce {v | 2 * g ∣ 2 * f v - s₁} :=
      { toFun := fun x => ⟨x.1, x.2⟩
        inj' := fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hab :))
        map_rel_iff' := Iff.rfl }
    exact h0.of_embedding i
  · let i : (G.induce X).induce B ↪g G.induce {v | 2 * g ∣ 2 * f v - s₁ - g} :=
      { toFun := fun x => ⟨x.1, x.2⟩
        inj' := fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hab :))
        map_rel_iff' := Iff.rfl }
    exact h1.of_embedding i

/-- Sums `s₁ = 0`, `s₂ = 6` and difference `d = 4`, so `g = 2`, `D = 3` and `E = 2`: the odd sites
map injectively into `coneModel 3 2`. -/
example : ∃ φ : {v : ℤ | 2 * 2 ∣ 2 * v - 0 - 2} → ℤ, Function.Injective φ ∧
    (SimpleGraph.fromRel fun m n : ℤ => m + n = 0 ∨ m + n = 6 ∨ |m - n| = 4).induce
      {v : ℤ | 2 * 2 ∣ 2 * v - 0 - 2} ≤ (coneModel 3 2).comap φ := by
  refine exists_map_coneModel_one (f := id) (by norm_num) ?_ Function.injective_id (by decide)
  rintro u v ⟨-, h⟩
  simpa [abs_sub_comm v u, add_comm v u] using h

end ErdosSwarm.Erdos530HPerfect
