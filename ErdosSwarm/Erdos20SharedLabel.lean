import ErdosSwarm.Erdos20LocalMaps

/-!
# From independent labels to a shared label

This proves the restriction of [OpenAI, *An exponential bound for sunflowers*,
Proposition 2.1](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026)
from a test of one whole column (the product of the rule tests in the paper).
There is no hypothesis about what the test does on a nonconstant injective
column. In a free family every nonconstant tuple has some column that kills it.
-/

namespace ErdosSwarm.Erdos20.Local

open Finset
open scoped Classical

variable {K S α : Type} {D E : S → Type} {k n N : ℕ}

def Constant {I L : Type} (a : I → L) : Prop := ∀ i j, a i = a j

def Admissible (a : Fin k → α) : Prop := Constant a ∨ Function.Injective a

/-- No k distinct rows have all columns admissible. -/
def Free (k : ℕ) (w : Fin N → Fin n → α) : Prop :=
  ¬ ∃ T : Set (Fin N), T.ncard = k ∧ ∀ j,
    (∀ a ∈ T, ∀ b ∈ T, w a j = w b j) ∨ Set.InjOn (fun a => w a j) T

/-- A repeated row would force every admissible column to be constant.
Otherwise the range of the tuple is a forbidden set of k rows. -/
theorem exists_bad_column {w : Fin N → Fin n → α} (hw : Function.Injective w)
    (hf : Free k w) {a : Fin k → Fin N} (ha : ¬ Constant a) :
    ∃ j, ¬ Admissible (fun i => w (a i) j) := by
  by_contra! h
  have inj : Function.Injective a := by
    intro i l e
    by_contra ne
    refine ha fun u v => hw (funext fun j => ?_)
    rcases h j with c | f
    · exact c u v
    · exact (ne (f (congrArg (fun b => w b j) e))).elim
  refine hf ⟨Set.range a, by simp [Set.ncard_range_of_injective inj], fun j => ?_⟩
  rcases h j with c | f
  · left
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact c u v
  · right
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ e
    exact congrArg a (f e)

variable [CommSemiring K] [Fintype S]

/-- Each group chooses a label independently. -/
noncomputable def grouped (K : Type) [CommSemiring K] (g : S → Fin k) (N : ℕ) :
    Tensor K (fun _ : S => Fin N) :=
  fun y => if ∀ s t, g s = g t → y s = y t then 1 else 0

/-- Every site has the same label. -/
noncomputable def shared (K : Type) [CommSemiring K] (S : Type) (N : ℕ) :
    Tensor K (fun _ : S => Fin N) :=
  fun y => if Constant y then 1 else 0

variable [∀ s, Fintype (D s)] {g : S → Fin k} {R : Tensor K D} {Q : Tensor K E}

/-- A site may read only the symbol assigned to its own group. -/
structure ColumnTest (g : S → Fin k) (R : Tensor K D) (Q : Tensor K E)
    (M : ∀ s, α → E s → D s → K) : Prop where
  returns : ∀ a : Fin k → α, Constant a → act (fun s => M s (a (g s))) R = Q
  kills : ∀ a : Fin k → α, ¬ Admissible a → act (fun s => M s (a (g s))) R = 0

/-- No price assumptions enter this restriction. -/
theorem ColumnTest.restricts {M : ∀ s, α → E s → D s → K} (test : ColumnTest g R Q M)
    (hg : Function.Surjective g) {w : Fin N → Fin n → α} (hw : Function.Injective w)
    (hf : Free k w) :
    Restricts (pair (grouped K g N) (copies n R)) (pair (shared K S N) (copies n Q)) := by
  refine ⟨control (fun s (l : Fin N) (j : Fin n) => M s (w l j)), ?_⟩
  funext y
  rw [act_control]
  let l : S → Fin N := fun s => (y s).1
  change grouped K g N l * (∏ j, act (fun s => M s (w (l s) j)) R
    (fun s => (y s).2 j)) = shared K S N l * (∏ j, Q (fun s => (y s).2 j))
  unfold grouped shared
  by_cases h : ∀ s t, g s = g t → l s = l t
  · obtain ⟨u, hu⟩ := hg.hasRightInverse
    let a : Fin k → Fin N := l ∘ u
    have e : l = fun s => a (g s) := funext fun s => h s (u (g s)) (hu _).symm
    rw [if_pos h]
    by_cases hc : Constant l
    · rw [if_pos hc, one_mul, one_mul]
      refine prod_congr rfl fun j _ => ?_
      rw [e, test.returns (fun i => w (a i) j) (fun i v =>
        congrArg (fun b => w b j) (hc (u i) (u v)))]
    · have ha : ¬ Constant a := fun con => hc (by rw [e]; exact fun s t => con _ _)
      obtain ⟨j, hj⟩ := exists_bad_column hw hf ha
      rw [if_neg hc, zero_mul, one_mul, e]
      refine prod_eq_zero (mem_univ j) ?_
      rw [test.kills _ hj]
      rfl
  · have hc : ¬ Constant l := fun c => h fun s t _ => c s t
    rw [if_neg h, if_neg hc, zero_mul, zero_mul]

end ErdosSwarm.Erdos20.Local
