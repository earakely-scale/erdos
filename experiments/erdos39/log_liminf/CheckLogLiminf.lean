import ErdosSwarm

/-! # Root-import checks for the logarithmic Sidon bounds in #1191 and #158 -/

open Filter Real Set ErdosSwarm.Erdos39 ErdosSwarm.Results

example : type_of% @_root_.Erdos1191.erdos_1191.variants.liminf_le :=
  @erdos_1191_variants_liminf_le

example : type_of% @_root_.Erdos158.erdos_158.variants.isSidon' :=
  @erdos_158_variants_isSidon'

example : type_of% @_root_.Erdos158.erdos_158.variants.isSidon :=
  @erdos_158_variants_isSidon

example {A : Set ℕ} (hInf : A.Infinite) (hA : IsSidon A) :
    ∃ c > (0 : ℝ), liminf (fun x : ℕ => ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal c :=
  erdos_1191_variants_liminf_le hInf hA

example {A : Set ℕ} (hInf : A.Infinite) (hA : IsSidon A) :
    liminf (fun x : ℕ => ENNReal.ofReal
      ((A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop < ⊤ :=
  erdos_158_variants_isSidon' hInf hA

example {A : Set ℕ} (hInf : A.Infinite) (hA : IsSidon A) :
    liminf (fun x : ℕ => (A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ)) atTop = 0 :=
  erdos_158_variants_isSidon hInf hA

example (A : Set ℕ) (hA : IsSidon A) :
    ∃ᶠ x : ℕ in atTop, (A ∩ Icc 1 x).ncard / sqrt x * sqrt (log x) ≤ 8 :=
  frequently_log_prefix_le_eight A hA

example (A : Set ℕ) (hA : IsSidon A) :
    ∃ᶠ x : ℕ in atTop, (A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ) * sqrt (log x) ≤ 8 :=
  frequently_log_Iio_le_eight A hA

-- At x = 1, the two conventions count different points even for the singleton {0}.
example : IsSidon ({0} : Set ℕ) := by simp [IsSidon]

example : (({0} : Set ℕ) ∩ Iio 1).ncard = 1 ∧ (({0} : Set ℕ) ∩ Icc 1 1).ncard = 0 := by
  simp

example : (((fun n : ℕ => 1 + n) '' ({0} : Set ℕ)) ∩ Icc 1 1).ncard = 1 := by
  rw [ncard_shift_one_inter_Icc]
  simp

#print axioms ErdosSwarm.Erdos39.frequently_log_prefix_le_eight
#print axioms ErdosSwarm.Erdos39.ncard_shift_one_inter_Icc
#print axioms ErdosSwarm.Erdos39.frequently_log_Iio_le_eight
#print axioms ErdosSwarm.Results.erdos_1191_variants_liminf_le
#print axioms ErdosSwarm.Results.erdos_158_variants_isSidon'
#print axioms ErdosSwarm.Results.erdos_158_variants_isSidon
