import ErdosSwarm

/-!
# Public signatures for the extremal function in Erdős #302
-/

example (f : ℕ → ℕ) (hf : ∀ N, Erdos302.IsMaxNoTripleCard N (f N)) (N : ℕ) : f N ≤ N :=
  ErdosSwarm.Erdos302Mono.maxNoTriple_le_self f hf N

example (f : ℕ → ℕ) (hf : ∀ N, Erdos302.IsMaxNoTripleCard N (f N)) : Monotone f :=
  ErdosSwarm.Erdos302Mono.monotone_maxNoTriple f hf

example (f : ℕ → ℕ) (hf : ∀ N, Erdos302.IsMaxNoTripleCard N (f N)) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  ErdosSwarm.Erdos302Mono.tendsto_maxNoTriple f hf
