import ErdosSwarm

/-! # Root-import checks for persistent aliquot values among even nondeficient multiples -/

namespace CheckPersistentMultiples

open ErdosSwarm.Erdos955
open Erdos955 (s)

example {k d : ℕ} (hk : 1 < k) (hd : 0 < d) : k * s d < s (k * d) :=
  mul_s_lt_s_mul hk hd

example {A : Set ℕ}
    (hA : ∀ e : ℕ, 0 < e → Even e → e < s e → (A ∩ {n : ℕ | e ∣ n}).HasDensity 0)
    {d : ℕ} (hd : 0 < d) (he : Even d) (hs : d ≤ s d) :
    (A ∩ {n : ℕ | d ∣ n}).HasDensity 0 :=
  hasDensity_zero_inter_multiples_of_nondeficient hA hd he hs

example {d : ℕ} (hd : 0 < d) (he : Even d) (hs : d ≤ s d) :
    ((⋂ k : ℕ, Set.range (s^[k])) ∩ {n : ℕ | d ∣ n}).HasDensity 0 :=
  hasDensity_zero_persistentAliquotRange_inter_multiples hd he hs

example : ((⋂ k : ℕ, Set.range (s^[k])) ∩ {n : ℕ | 6 ∣ n}).HasDensity 0 :=
  hasDensity_zero_persistentAliquotRange_inter_multiples (by decide) (by decide) Erdos955.s_six.ge

example : ((⋂ k : ℕ, Set.range (s^[k])) ∩ {n : ℕ | 28 ∣ n}).HasDensity 0 :=
  hasDensity_zero_persistentAliquotRange_inter_multiples (by decide) (by decide)
    Erdos955.s_twenty_eight.ge

example : (47 / 210 : ℝ) ≤ (⋂ k : ℕ, Set.range (s^[k]))ᶜ.lowerDensity :=
  forty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange

#print axioms mul_s_lt_s_mul
#print axioms mul_s_le_s_mul
#print axioms hasDensity_zero_inter_multiples_of_nondeficient
#print axioms hasDensity_zero_persistentAliquotRange_inter_multiples
#print axioms forty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange

end CheckPersistentMultiples
