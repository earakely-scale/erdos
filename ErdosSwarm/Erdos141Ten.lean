import FormalConjectures.ErdosProblems.«141»
import ErdosSwarm.PrimeCert
import ErdosSwarm.Erdos141Gaps
import ErdosSwarm.Erdos141Seven

/-!
# Ten consecutive primes in arithmetic progression

The ten primes `100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * j` for `j < 10` are consecutive primes. This is the first known
ten-term progression of consecutive primes, found in 1998 by Manfred Toplic's CP10 distributed search.
Every prefix of it of length `k ≥ 3` is a `k`-term progression of consecutive primes, which proves the
`first_cases` variant of Erdős Problem 141 (all `3 ≤ k ≤ 10`).

Each term is certified prime by a Pratt certificate (`ErdosSwarm.PrimeCert.prime_of_lucas`), with
nested certificates for the prime factors of `p - 1` above `10⁷`. The factorizations were found offline:
sympy/ECM for `j ≤ 8`; for `j = 9`, `p₉ - 1 = 2³ · 3 · 327757380757 · a · b` with the 41- and 39-digit primes
`a = 31260942106937851086988820434353782113597`, `b = 410716897908682995496769866714903337573`, whose
product (an 80-digit cofactor) was split by a self-written quadratic sieve (swarm thread of #141, entry 36720).
Lean checks only the resulting certificates, not how the factors were found.

Each of the 9 · 209 numbers between consecutive terms is certified composite by a witness checked with `decide +kernel`
(`ErdosSwarm.Erdos141Seven.gapOK`): a proper divisor below 1000, or `0`, meaning a failed base-2 Fermat
test (71 numbers). The shared lemma `ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps` then shows that
the terms are consecutive primes.
-/

namespace ErdosSwarm.Erdos141Ten

open Erdos141 ErdosSwarm.PrimeCert ErdosSwarm.Erdos141Seven

/-- An arithmetic progression of `L` primes `p + d * j` whose gaps contain no prime is an
arithmetic progression of `L` consecutive primes, in the sense of Erdős Problem 141. -/
theorem isAPAndPrime_of_gaps {p d L : ℕ} (hd : 0 < d) (hp : ∀ j < L, (p + d * j).Prime)
    (hgap : ∀ j k : ℕ, j + 1 < L → k < d - 1 → ¬ (p + d * j + 1 + k).Prime) :
    ({p + n • d | (n : ℕ) (_ : n < (L : ℕ∞))} : Set ℕ).IsAPAndPrimeProgressionOfLength L := by
  have hset : ({p + n • d | (n : ℕ) (_ : n < (L : ℕ∞))} : Set ℕ) =
      (fun n => p + n • d) '' ((Finset.range L : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  have hcard : ENat.card ({p + n • d | (n : ℕ) (_ : n < (L : ℕ∞))} : Set ℕ) = L := by
    rw [ENat.card_coe_set_eq, hset, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
    intro a _ b _ h
    simp only [smul_eq_mul, add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_right hd h
  refine ⟨⟨p, d, hcard, rfl⟩, Nat.count Nat.Prime p, hcard, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Erdos141Gaps.nth_prime_of_gaps hd hp hgap j (ENat.natCast_lt_natCast.mp hj),
    smul_eq_mul, Nat.mul_comm]

private theorem prime_37937261 : Nat.Prime 37937261 :=
  prime_of_lucas 37937261 2 [(2, 2), (5, 1), (179, 1), (10597, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6708178025567341 : Nat.Prime 6708178025567341 :=
  prime_of_lucas 6708178025567341 6 [(2, 2), (3, 1), (5, 1), (7, 1), (167, 1), (2521, 1), (37937261, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_37937261⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12231997963 : Nat.Prime 12231997963 :=
  prime_of_lucas 12231997963 2 [(2, 1), (3, 1), (6397, 1), (318691, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_146783975557 : Nat.Prime 146783975557 :=
  prime_of_lucas 146783975557 2 [(2, 2), (3, 1), (12231997963, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_12231997963⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_11197579487 : Nat.Prime 11197579487 :=
  prime_of_lucas 11197579487 5 [(2, 1), (23, 1), (131, 1), (1858211, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_43243117 : Nat.Prime 43243117 :=
  prime_of_lucas 43243117 2 [(2, 2), (3, 1), (7, 1), (587, 1), (877, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1975395304598545436017 : Nat.Prime 1975395304598545436017 :=
  prime_of_lucas 1975395304598545436017 10 [(2, 4), (3, 1), (440239, 1), (2161759, 1), (43243117, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_43243117⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1339318016517813805619527 : Nat.Prime 1339318016517813805619527 :=
  prime_of_lucas 1339318016517813805619527 5 [(2, 1), (3, 1), (113, 1), (1975395304598545436017, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1975395304598545436017⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8373094558265845827516770230329627536146799 : Nat.Prime 8373094558265845827516770230329627536146799 :=
  prime_of_lucas 8373094558265845827516770230329627536146799 7 [(2, 1), (5839, 1), (47809, 1), (11197579487, 1), (1339318016517813805619527, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_11197579487, prime_1339318016517813805619527⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_172065054976772107675581285529480503164616022973170886021 : Nat.Prime 172065054976772107675581285529480503164616022973170886021 :=
  prime_of_lucas 172065054976772107675581285529480503164616022973170886021 2 [(2, 2), (5, 1), (7, 1), (146783975557, 1), (8373094558265845827516770230329627536146799, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_146783975557, prime_8373094558265845827516770230329627536146799⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6297297448939257420492825692420433831955731153612194642748437393 : Nat.Prime 6297297448939257420492825692420433831955731153612194642748437393 :=
  prime_of_lucas 6297297448939257420492825692420433831955731153612194642748437393 5 [(2, 4), (7, 1), (31, 1), (83, 1), (127, 1), (172065054976772107675581285529480503164616022973170886021, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_172065054976772107675581285529480503164616022973170886021⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 3 [(2, 1), (3, 1), (11, 1), (409, 1), (9011, 1), (9829, 1), (6708178025567341, 1), (6297297448939257420492825692420433831955731153612194642748437393, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_6708178025567341, prime_6297297448939257420492825692420433831955731153612194642748437393⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5357493895483 : Nat.Prime 5357493895483 :=
  prime_of_lucas 5357493895483 3 [(2, 1), (3, 2), (116959, 1), (2544811, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14731071218372842851056069 : Nat.Prime 14731071218372842851056069 :=
  prime_of_lucas 14731071218372842851056069 2 [(2, 2), (169199, 1), (4062701, 1), (5357493895483, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_5357493895483⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9135179189 : Nat.Prime 9135179189 :=
  prime_of_lucas 9135179189 2 [(2, 2), (307, 1), (313, 1), (23767, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_164433225403 : Nat.Prime 164433225403 :=
  prime_of_lucas 164433225403 3 [(2, 1), (3, 2), (9135179189, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_9135179189⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_614789822365154359909 : Nat.Prime 614789822365154359909 :=
  prime_of_lucas 614789822365154359909 6 [(2, 2), (3, 1), (101, 1), (439, 1), (7027, 1), (164433225403, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_164433225403⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_553143617296955601932204753 : Nat.Prime 553143617296955601932204753 :=
  prime_of_lucas 553143617296955601932204753 3 [(2, 4), (53, 1), (1061, 1), (614789822365154359909, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_614789822365154359909⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_247956283 : Nat.Prime 247956283 :=
  prime_of_lucas 247956283 2 [(2, 1), (3, 3), (7, 1), (71, 1), (9239, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2109160373 : Nat.Prime 2109160373 :=
  prime_of_lucas 2109160373 2 [(2, 2), (11, 1), (29, 1), (1652947, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9052516320917 : Nat.Prime 9052516320917 :=
  prime_of_lucas 9052516320917 2 [(2, 2), (29, 1), (37, 1), (2109160373, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2109160373⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_36336800512160839 : Nat.Prime 36336800512160839 :=
  prime_of_lucas 36336800512160839 3 [(2, 1), (3, 2), (223, 1), (9052516320917, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_9052516320917⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_299051868215083704971 : Nat.Prime 299051868215083704971 :=
  prime_of_lucas 299051868215083704971 6 [(2, 1), (5, 1), (823, 1), (36336800512160839, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_36336800512160839⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_148303579333636000036955565587 : Nat.Prime 148303579333636000036955565587 :=
  prime_of_lucas 148303579333636000036955565587 2 [(2, 1), (247956283, 1), (299051868215083704971, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_247956283, prime_299051868215083704971⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19386837104810232468830979355794989 : Nat.Prime 19386837104810232468830979355794989 :=
  prime_of_lucas 19386837104810232468830979355794989 2 [(2, 2), (11, 1), (2971, 1), (148303579333636000036955565587, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_148303579333636000036955565587⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 7 [(2, 3), (3, 1), (17, 1), (1567, 1), (14731071218372842851056069, 1), (553143617296955601932204753, 1), (19386837104810232468830979355794989, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_14731071218372842851056069, prime_553143617296955601932204753, prime_19386837104810232468830979355794989⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_60703897 : Nat.Prime 60703897 :=
  prime_of_lucas 60703897 5 [(2, 3), (3, 1), (11, 1), (229939, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_329668739 : Nat.Prime 329668739 :=
  prime_of_lucas 329668739 2 [(2, 1), (7, 1), (79, 1), (347, 1), (859, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14648913693107146357 : Nat.Prime 14648913693107146357 :=
  prime_of_lucas 14648913693107146357 2 [(2, 2), (3, 1), (61, 1), (60703897, 1), (329668739, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_60703897, prime_329668739⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_81467999847607904321136377 : Nat.Prime 81467999847607904321136377 :=
  prime_of_lucas 81467999847607904321136377 3 [(2, 3), (695171, 1), (14648913693107146357, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_14648913693107146357⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_357852113 : Nat.Prime 357852113 :=
  prime_of_lucas 357852113 5 [(2, 4), (29, 1), (771233, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12882676069 : Nat.Prime 12882676069 :=
  prime_of_lucas 12882676069 2 [(2, 2), (3, 2), (357852113, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_357852113⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15427219380457 : Nat.Prime 15427219380457 :=
  prime_of_lucas 15427219380457 7 [(2, 3), (3, 1), (13, 1), (17, 1), (53, 1), (59, 1), (930157, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_60534853 : Nat.Prime 60534853 :=
  prime_of_lucas 60534853 2 [(2, 2), (3, 1), (7, 1), (720653, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4859376605767591 : Nat.Prime 4859376605767591 :=
  prime_of_lucas 4859376605767591 12 [(2, 1), (3, 1), (5, 1), (29, 1), (92269, 1), (60534853, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_60534853⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_58312519269211093 : Nat.Prime 58312519269211093 :=
  prime_of_lucas 58312519269211093 2 [(2, 2), (3, 1), (4859376605767591, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_4859376605767591⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_166537906346951949512555048980432872272371711730863 : Nat.Prime 166537906346951949512555048980432872272371711730863 :=
  prime_of_lucas 166537906346951949512555048980432872272371711730863 5 [(2, 1), (3, 1), (47, 1), (53, 1), (139, 1), (6917, 1), (12882676069, 1), (15427219380457, 1), (58312519269211093, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_12882676069, prime_15427219380457, prime_58312519269211093⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_297944641350014385275436610378443430138886610872100450151 : Nat.Prime 297944641350014385275436610378443430138886610872100450151 :=
  prime_of_lucas 297944641350014385275436610378443430138886610872100450151 21 [(2, 1), (3, 1), (5, 2), (11927, 1), (166537906346951949512555048980432872272371711730863, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_166537906346951949512555048980432872272371711730863⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 2 [(2, 1), (3, 2), (929, 1), (248827, 1), (81467999847607904321136377, 1), (297944641350014385275436610378443430138886610872100450151, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_81467999847607904321136377, prime_297944641350014385275436610378443430138886610872100450151⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1110031619 : Nat.Prime 1110031619 :=
  prime_of_lucas 1110031619 2 [(2, 1), (47, 1), (103, 1), (114649, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21651121 : Nat.Prime 21651121 :=
  prime_of_lucas 21651121 13 [(2, 4), (3, 2), (5, 1), (30071, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_46694521 : Nat.Prime 46694521 :=
  prime_of_lucas 46694521 14 [(2, 3), (3, 2), (5, 1), (129707, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6065932345248247 : Nat.Prime 6065932345248247 :=
  prime_of_lucas 6065932345248247 3 [(2, 1), (3, 1), (21651121, 1), (46694521, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_21651121, prime_46694521⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2854582189 : Nat.Prime 2854582189 :=
  prime_of_lucas 2854582189 2 [(2, 2), (3, 1), (7243, 1), (32843, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_804992177299 : Nat.Prime 804992177299 :=
  prime_of_lucas 804992177299 2 [(2, 1), (3, 1), (47, 1), (2854582189, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2854582189⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_106906181114016397 : Nat.Prime 106906181114016397 :=
  prime_of_lucas 106906181114016397 22 [(2, 2), (3, 2), (7, 1), (17, 1), (31, 1), (804992177299, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_804992177299⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_582536588861 : Nat.Prime 582536588861 :=
  prime_of_lucas 582536588861 2 [(2, 2), (5, 1), (617, 1), (1787, 1), (26417, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3495219533167 : Nat.Prime 3495219533167 :=
  prime_of_lucas 3495219533167 5 [(2, 1), (3, 1), (582536588861, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_582536588861⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_528124563007 : Nat.Prime 528124563007 :=
  prime_of_lucas 528124563007 5 [(2, 1), (3, 1), (23, 1), (31, 1), (37, 1), (89, 1), (37489, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2575135369222133 : Nat.Prime 2575135369222133 :=
  prime_of_lucas 2575135369222133 2 [(2, 2), (23, 1), (53, 1), (528124563007, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_528124563007⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23567721955657194776649723510218140673 : Nat.Prime 23567721955657194776649723510218140673 :=
  prime_of_lucas 23567721955657194776649723510218140673 3 [(2, 10), (937, 1), (2729, 1), (3495219533167, 1), (2575135369222133, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_3495219533167, prime_2575135369222133⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40687297931583212434454439521483153605327032354191178561100493 : Nat.Prime 40687297931583212434454439521483153605327032354191178561100493 :=
  prime_of_lucas 40687297931583212434454439521483153605327032354191178561100493 2 [(2, 2), (4037183, 1), (106906181114016397, 1), (23567721955657194776649723510218140673, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_106906181114016397, prime_23567721955657194776649723510218140673⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 2 [(2, 2), (3, 1), (31, 1), (991, 1), (1110031619, 1), (6065932345248247, 1), (40687297931583212434454439521483153605327032354191178561100493, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1110031619, prime_6065932345248247, prime_40687297931583212434454439521483153605327032354191178561100493⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_27565782029 : Nat.Prime 27565782029 :=
  prime_of_lucas 27565782029 2 [(2, 2), (55697, 1), (123731, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5022872233605666871 : Nat.Prime 5022872233605666871 :=
  prime_of_lucas 5022872233605666871 3 [(2, 1), (3, 1), (5, 1), (1093, 1), (5557, 1), (27565782029, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_27565782029⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_31569287 : Nat.Prime 31569287 :=
  prime_of_lucas 31569287 5 [(2, 1), (7, 1), (503, 1), (4483, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15982339 : Nat.Prime 15982339 :=
  prime_of_lucas 15982339 2 [(2, 1), (3, 1), (1499, 1), (1777, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16174127069 : Nat.Prime 16174127069 :=
  prime_of_lucas 16174127069 2 [(2, 2), (11, 1), (23, 1), (15982339, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_15982339⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_178448335245923551 : Nat.Prime 178448335245923551 :=
  prime_of_lucas 178448335245923551 6 [(2, 1), (3, 1), (5, 2), (73553, 1), (16174127069, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_16174127069⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6823638763 : Nat.Prime 6823638763 :=
  prime_of_lucas 6823638763 2 [(2, 1), (3, 1), (17203, 1), (66109, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_69955944598277 : Nat.Prime 69955944598277 :=
  prime_of_lucas 69955944598277 2 [(2, 2), (11, 1), (233, 1), (6823638763, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_6823638763⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_118505370149481239 : Nat.Prime 118505370149481239 :=
  prime_of_lucas 118505370149481239 11 [(2, 1), (7, 1), (11, 2), (69955944598277, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_69955944598277⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5160441010808557806518429 : Nat.Prime 5160441010808557806518429 :=
  prime_of_lucas 5160441010808557806518429 3 [(2, 2), (11, 1), (29, 1), (34127, 1), (118505370149481239, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_118505370149481239⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_72246174151319809291258007 : Nat.Prime 72246174151319809291258007 :=
  prime_of_lucas 72246174151319809291258007 5 [(2, 1), (7, 1), (5160441010808557806518429, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_5160441010808557806518429⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_232921665463855065155015814569 : Nat.Prime 232921665463855065155015814569 :=
  prime_of_lucas 232921665463855065155015814569 3 [(2, 3), (13, 1), (31, 1), (72246174151319809291258007, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_72246174151319809291258007⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_30463286638653519166134094991866993173323371437334932151335007280987 : Nat.Prime 30463286638653519166134094991866993173323371437334932151335007280987 :=
  prime_of_lucas 30463286638653519166134094991866993173323371437334932151335007280987 2 [(2, 1), (691, 1), (7057, 1), (2380463, 1), (31569287, 1), (178448335245923551, 1), (232921665463855065155015814569, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_31569287, prime_178448335245923551, prime_232921665463855065155015814569⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 3 [(2, 1), (3, 1), (23, 1), (4783, 1), (5022872233605666871, 1), (30463286638653519166134094991866993173323371437334932151335007280987, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_5022872233605666871, prime_30463286638653519166134094991866993173323371437334932151335007280987⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_30164033 : Nat.Prime 30164033 :=
  prime_of_lucas 30164033 3 [(2, 6), (471313, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_218447926987 : Nat.Prime 218447926987 :=
  prime_of_lucas 218447926987 2 [(2, 1), (3, 1), (17, 1), (71, 1), (30164033, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_30164033⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21437605762796233 : Nat.Prime 21437605762796233 :=
  prime_of_lucas 21437605762796233 5 [(2, 3), (3, 2), (29, 1), (47, 1), (218447926987, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_218447926987⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_55993568495231890452157 : Nat.Prime 55993568495231890452157 :=
  prime_of_lucas 55993568495231890452157 2 [(2, 2), (3, 1), (217661, 1), (21437605762796233, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_21437605762796233⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_102678983629 : Nat.Prime 102678983629 :=
  prime_of_lucas 102678983629 6 [(2, 2), (3, 1), (13, 1), (23, 1), (71, 1), (403061, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1039454884912343621 : Nat.Prime 1039454884912343621 :=
  prime_of_lucas 1039454884912343621 2 [(2, 2), (5, 1), (7, 1), (127, 1), (8951, 1), (49019, 1), (133241, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_282789059470568586463609095534188131 : Nat.Prime 282789059470568586463609095534188131 :=
  prime_of_lucas 282789059470568586463609095534188131 15 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1), (37, 1), (102678983629, 1), (1039454884912343621, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_102678983629, prime_1039454884912343621⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2567189623092244449323981439041677545536149 : Nat.Prime 2567189623092244449323981439041677545536149 :=
  prime_of_lucas 2567189623092244449323981439041677545536149 2 [(2, 2), (3, 1), (13, 1), (58193, 1), (282789059470568586463609095534188131, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_282789059470568586463609095534188131⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7605097443758365136139127684454071607399120106122204869 : Nat.Prime 7605097443758365136139127684454071607399120106122204869 :=
  prime_of_lucas 7605097443758365136139127684454071607399120106122204869 11 [(2, 2), (3, 1), (7, 1), (4931, 1), (7152083, 1), (2567189623092244449323981439041677545536149, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2567189623092244449323981439041677545536149⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_273555355051988393946924422809812955718146350217215709137931 : Nat.Prime 273555355051988393946924422809812955718146350217215709137931 :=
  prime_of_lucas 273555355051988393946924422809812955718146350217215709137931 3 [(2, 1), (3, 1), (5, 1), (11, 1), (109, 1), (7605097443758365136139127684454071607399120106122204869, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_7605097443758365136139127684454071607399120106122204869⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 7 [(2, 4), (3, 3), (97, 1), (157351, 1), (55993568495231890452157, 1), (273555355051988393946924422809812955718146350217215709137931, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_55993568495231890452157, prime_273555355051988393946924422809812955718146350217215709137931⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1058408119 : Nat.Prime 1058408119 :=
  prime_of_lucas 1058408119 3 [(2, 1), (3, 2), (173, 1), (339887, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1081539587 : Nat.Prime 1081539587 :=
  prime_of_lucas 1081539587 2 [(2, 1), (499, 1), (1083707, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_631331429277859 : Nat.Prime 631331429277859 :=
  prime_of_lucas 631331429277859 2 [(2, 1), (3, 1), (271, 1), (359, 1), (1081539587, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1081539587⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_183577111 : Nat.Prime 183577111 :=
  prime_of_lucas 183577111 3 [(2, 1), (3, 1), (5, 1), (499, 1), (12263, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1165527773351003 : Nat.Prime 1165527773351003 :=
  prime_of_lucas 1165527773351003 2 [(2, 1), (643, 1), (4937, 1), (183577111, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_183577111⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_238771427 : Nat.Prime 238771427 :=
  prime_of_lucas 238771427 2 [(2, 1), (17, 1), (757, 1), (9277, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_27598490420822947 : Nat.Prime 27598490420822947 :=
  prime_of_lucas 27598490420822947 2 [(2, 1), (3, 2), (19, 1), (337969, 1), (238771427, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_238771427⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_544896287951143 : Nat.Prime 544896287951143 :=
  prime_of_lucas 544896287951143 3 [(2, 1), (3, 1), (41, 1), (53, 1), (131, 1), (13309, 1), (23971, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1863545304792909061 : Nat.Prime 1863545304792909061 :=
  prime_of_lucas 1863545304792909061 6 [(2, 2), (3, 2), (5, 1), (19, 1), (544896287951143, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_544896287951143⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6053413019594444547884628917 : Nat.Prime 6053413019594444547884628917 :=
  prime_of_lucas 6053413019594444547884628917 2 [(2, 2), (311, 1), (2611199, 1), (1863545304792909061, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1863545304792909061⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_334130122469124376448502703576854973706716799 : Nat.Prime 334130122469124376448502703576854973706716799 :=
  prime_of_lucas 334130122469124376448502703576854973706716799 17 [(2, 1), (27598490420822947, 1), (6053413019594444547884628917, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_27598490420822947, prime_6053413019594444547884628917⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 3 [(2, 1), (3, 1), (13, 1), (4975823, 1), (1058408119, 1), (631331429277859, 1), (1165527773351003, 1), (334130122469124376448502703576854973706716799, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1058408119, prime_631331429277859, prime_1165527773351003, prime_334130122469124376448502703576854973706716799⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_79944847 : Nat.Prime 79944847 :=
  prime_of_lucas 79944847 5 [(2, 1), (3, 1), (17, 1), (31, 1), (131, 1), (193, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_319779389 : Nat.Prime 319779389 :=
  prime_of_lucas 319779389 2 [(2, 2), (79944847, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_79944847⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_37907731723 : Nat.Prime 37907731723 :=
  prime_of_lucas 37907731723 2 [(2, 1), (3, 1), (7, 2), (797, 1), (161779, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2653541220611 : Nat.Prime 2653541220611 :=
  prime_of_lucas 2653541220611 2 [(2, 1), (5, 1), (7, 1), (37907731723, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_37907731723⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_248692063469 : Nat.Prime 248692063469 :=
  prime_of_lucas 248692063469 2 [(2, 2), (19, 1), (31, 1), (5849, 1), (18047, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3585642171096043 : Nat.Prime 3585642171096043 :=
  prime_of_lucas 3585642171096043 3 [(2, 1), (3, 4), (89, 1), (248692063469, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_248692063469⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3339337037807 : Nat.Prime 3339337037807 :=
  prime_of_lucas 3339337037807 5 [(2, 1), (7, 1), (11, 1), (131, 1), (10301, 1), (16069, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14134419850597 : Nat.Prime 14134419850597 :=
  prime_of_lucas 14134419850597 2 [(2, 2), (3, 1), (101, 1), (23671, 1), (492673, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_974736250413007345943 : Nat.Prime 974736250413007345943 :=
  prime_of_lucas 974736250413007345943 7 [(2, 1), (7, 1), (577, 1), (8537, 1), (14134419850597, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_14134419850597⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1310045520555081872947393 : Nat.Prime 1310045520555081872947393 :=
  prime_of_lucas 1310045520555081872947393 10 [(2, 6), (3, 1), (7, 1), (974736250413007345943, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_974736250413007345943⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_472362132581542660756039516449996870043763098571 : Nat.Prime 472362132581542660756039516449996870043763098571 :=
  prime_of_lucas 472362132581542660756039516449996870043763098571 2 [(2, 1), (5, 1), (2309, 1), (4676323, 1), (3339337037807, 1), (1310045520555081872947393, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_3339337037807, prime_1310045520555081872947393⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_446092199703710200243488189611814726284358184224501445344992905869145850914339049 : Nat.Prime 446092199703710200243488189611814726284358184224501445344992905869145850914339049 :=
  prime_of_lucas 446092199703710200243488189611814726284358184224501445344992905869145850914339049 3 [(2, 3), (19, 1), (653, 1), (2653541220611, 1), (3585642171096043, 1), (472362132581542660756039516449996870043763098571, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2653541220611, prime_3585642171096043, prime_472362132581542660756039516449996870043763098571⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 7 [(2, 2), (3, 1), (59, 1), (319779389, 1), (446092199703710200243488189611814726284358184224501445344992905869145850914339049, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_319779389, prime_446092199703710200243488189611814726284358184224501445344992905869145850914339049⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_26360903 : Nat.Prime 26360903 :=
  prime_of_lucas 26360903 5 [(2, 1), (461, 1), (28591, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1625900707 : Nat.Prime 1625900707 :=
  prime_of_lucas 1625900707 5 [(2, 1), (3, 2), (17, 2), (312553, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_47053325621 : Nat.Prime 47053325621 :=
  prime_of_lucas 47053325621 2 [(2, 2), (5, 1), (7, 1), (353, 1), (952111, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16467721 : Nat.Prime 16467721 :=
  prime_of_lucas 16467721 11 [(2, 3), (3, 1), (5, 1), (109, 1), (1259, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_461096189 : Nat.Prime 461096189 :=
  prime_of_lucas 461096189 10 [(2, 2), (7, 1), (16467721, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_16467721⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19189553 : Nat.Prime 19189553 :=
  prime_of_lucas 19189553 3 [(2, 4), (751, 1), (1597, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3262224011 : Nat.Prime 3262224011 :=
  prime_of_lucas 3262224011 6 [(2, 1), (5, 1), (17, 1), (19189553, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_19189553⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_335730821 : Nat.Prime 335730821 :=
  prime_of_lucas 335730821 2 [(2, 2), (5, 1), (1087, 1), (15443, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_22829695829 : Nat.Prime 22829695829 :=
  prime_of_lucas 22829695829 2 [(2, 2), (17, 1), (335730821, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_335730821⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_90778245483882153483569567724259 : Nat.Prime 90778245483882153483569567724259 :=
  prime_of_lucas 90778245483882153483569567724259 3 [(2, 1), (3, 1), (7, 1), (13, 1), (37337, 1), (59791, 1), (3262224011, 1), (22829695829, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3262224011, prime_22829695829⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_165337136995061861490728657086431249608356451 : Nat.Prime 165337136995061861490728657086431249608356451 :=
  prime_of_lucas 165337136995061861490728657086431249608356451 2 [(2, 1), (5, 2), (79, 1), (461096189, 1), (90778245483882153483569567724259, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_461096189, prime_90778245483882153483569567724259⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_61471288489178400502227511463990027154771532183167217954139642300211427949197 : Nat.Prime 61471288489178400502227511463990027154771532183167217954139642300211427949197 :=
  prime_of_lucas 61471288489178400502227511463990027154771532183167217954139642300211427949197 2 [(2, 2), (3, 4), (569, 1), (26360903, 1), (1625900707, 1), (47053325621, 1), (165337136995061861490728657086431249608356451, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_26360903, prime_1625900707, prime_47053325621, prime_165337136995061861490728657086431249608356451⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 3 [(2, 1), (3, 2), (199, 1), (475141, 1), (965357, 1), (61471288489178400502227511463990027154771532183167217954139642300211427949197, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_61471288489178400502227511463990027154771532183167217954139642300211427949197⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_56784023 : Nat.Prime 56784023 :=
  prime_of_lucas 56784023 5 [(2, 1), (4703, 1), (6037, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_327757380757 : Nat.Prime 327757380757 :=
  prime_of_lucas 327757380757 14 [(2, 2), (3, 1), (13, 1), (37, 1), (56784023, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_56784023⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_18675439 : Nat.Prime 18675439 :=
  prime_of_lucas 18675439 3 [(2, 1), (3, 1), (881, 1), (3533, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_97169879 : Nat.Prime 97169879 :=
  prime_of_lucas 97169879 7 [(2, 1), (13, 1), (101, 1), (37003, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_353729277480602391317 : Nat.Prime 353729277480602391317 :=
  prime_of_lucas 353729277480602391317 2 [(2, 2), (13, 1), (601, 1), (1831, 1), (63617, 1), (97169879, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_97169879⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_265457494880237509401972762941993 : Nat.Prime 265457494880237509401972762941993 :=
  prime_of_lucas 265457494880237509401972762941993 3 [(2, 3), (5023, 1), (18675439, 1), (353729277480602391317, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_18675439, prime_353729277480602391317⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_410716897908682995496769866714903337573 : Nat.Prime 410716897908682995496769866714903337573 :=
  prime_of_lucas 410716897908682995496769866714903337573 2 [(2, 2), (17, 1), (61, 1), (373, 1), (265457494880237509401972762941993, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_265457494880237509401972762941993⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2695073261 : Nat.Prime 2695073261 :=
  prime_of_lucas 2695073261 3 [(2, 2), (5, 1), (11, 1), (149, 1), (82217, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5390146523 : Nat.Prime 5390146523 :=
  prime_of_lucas 5390146523 2 [(2, 1), (2695073261, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, prime_2695073261⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3308813021 : Nat.Prime 3308813021 :=
  prime_of_lucas 3308813021 3 [(2, 2), (5, 1), (17, 2), (43, 1), (13313, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_198528781261 : Nat.Prime 198528781261 :=
  prime_of_lucas 198528781261 7 [(2, 2), (3, 1), (5, 1), (3308813021, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, prime_3308813021⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4440908034265130232169 : Nat.Prime 4440908034265130232169 :=
  prime_of_lucas 4440908034265130232169 11 [(2, 3), (3, 1), (7, 1), (13, 1), (137, 1), (74761, 1), (198528781261, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_198528781261⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_31260942106937851086988820434353782113597 : Nat.Prime 31260942106937851086988820434353782113597 :=
  prime_of_lucas 31260942106937851086988820434353782113597 2 [(2, 2), (3, 2), (7, 1), (5182379, 1), (5390146523, 1), (4440908034265130232169, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_5390146523, prime_4440908034265130232169⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 :=
  prime_of_lucas 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 7 [(2, 3), (3, 1), (327757380757, 1), (410716897908682995496769866714903337573, 1), (31260942106937851086988820434353782113597, 1)] (by norm_num) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, prime_327757380757, prime_410716897908682995496769866714903337573, prime_31260942106937851086988820434353782113597⟩)
    (by decide +kernel) (by decide +kernel)

private def wits_0 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 61, 2, 3, 2, 17, 2, 13, 2, 3, 2, 137, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 73, 2, 3, 2, 5, 2, 19, 2, 3, 2, 41, 2, 11, 2, 3, 2, 7, 2, 29, 2, 3, 2, 103, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 43, 2, 71, 2, 3, 2, 67, 2, 17, 2, 3, 2, 139, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 151, 2, 3, 2, 59, 2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 89, 2, 0, 2, 3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 37, 2, 3, 2, 179, 2, 127, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 43, 2, 3, 2, 23, 2, 163, 2, 3, 2, 0, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 173, 2, 149, 2, 3, 2, 11, 2]

private theorem gap_0 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 0 + 1) wits_0 = true := by
  decide +kernel

private theorem len_0 : wits_0.length = 209 := by
  decide +kernel

private def wits_1 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 67, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 29, 2, 3, 2, 19, 2, 7, 2, 3, 2, 601, 2, 5, 2, 3, 2, 263, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 61, 2, 23, 2, 3, 2, 7, 2, 103, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 29, 2, 17, 2, 3, 2, 41, 2, 0, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2, 251, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 17, 2, 53, 2, 3, 2, 73, 2, 5, 2, 3, 2, 11, 2, 167, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 0, 2, 3, 2, 157, 2, 47, 2, 3, 2, 563, 2, 5, 2, 3, 2, 97, 2, 139, 2, 3, 2, 5, 2, 181, 2, 3, 2, 113, 2, 11, 2, 3, 2, 13, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 223, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 13, 2, 3, 2, 191, 2]

private theorem gap_1 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 1 + 1) wits_1 = true := by
  decide +kernel

private theorem len_1 : wits_1.length = 209 := by
  decide +kernel

private def wits_2 : List ℕ := [2, 3, 2, 367, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 79, 2, 3, 2, 487, 2, 0, 2, 3, 2, 23, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 0, 2, 41, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 73, 2, 3, 2, 0, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 149, 2, 19, 2, 3, 2, 0, 2, 71, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 107, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 241, 2, 739, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 97, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 193, 2, 0, 2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 613, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 67, 2, 3, 2, 61, 2]

private theorem gap_2 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 2 + 1) wits_2 = true := by
  decide +kernel

private theorem len_2 : wits_2.length = 209 := by
  decide +kernel

private def wits_3 : List ℕ := [2, 3, 2, 17, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 71, 2, 0, 2, 3, 2, 127, 2, 7, 2, 3, 2, 89, 2, 5, 2, 3, 2, 11, 2, 157, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 43, 2, 3, 2, 7, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 151, 2, 11, 2, 3, 2, 0, 2, 313, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 107, 2, 7, 2, 3, 2, 0, 2, 61, 2, 3, 2, 53, 2, 5, 2, 3, 2, 281, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 41, 2, 131, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 13, 2, 3, 2, 19, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 113, 2, 3, 2, 17, 2]

private theorem gap_3 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 3 + 1) wits_3 = true := by
  decide +kernel

private theorem len_3 : wits_3.length = 209 := by
  decide +kernel

private def wits_4 : List ℕ := [2, 3, 2, 109, 2, 5, 2, 3, 2, 137, 2, 937, 2, 3, 2, 5, 2, 227, 2, 3, 2, 23, 2, 179, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 103, 2, 3, 2, 67, 2, 173, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 269, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 19, 2, 47, 2, 3, 2, 139, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 0, 2, 3, 2, 97, 2, 7, 2, 3, 2, 37, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 29, 2, 397, 2, 3, 2, 61, 2, 5, 2, 3, 2, 11, 2, 101, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 151, 2, 3, 2, 47, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 11, 2, 3, 2, 431, 2]

private theorem gap_4 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 4 + 1) wits_4 = true := by
  decide +kernel

private theorem len_4 : wits_4.length = 209 := by
  decide +kernel

private def wits_5 : List ℕ := [2, 3, 2, 131, 2, 5, 2, 3, 2, 113, 2, 109, 2, 3, 2, 5, 2, 0, 2, 3, 2, 53, 2, 19, 2, 3, 2, 71, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 149, 2, 3, 2, 181, 2, 29, 2, 3, 2, 7, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 331, 2, 3, 2, 11, 2, 83, 2, 3, 2, 23, 2, 0, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 163, 2, 3, 2, 5, 2, 367, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 107, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 191, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, 101, 2, 5, 2, 3, 2, 73, 2, 17, 2, 3, 2, 5, 2, 31, 2, 3, 2, 179, 2, 0, 2, 3, 2, 79, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 173, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2]

private theorem gap_5 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 5 + 1) wits_5 = true := by
  decide +kernel

private theorem len_5 : wits_5.length = 209 := by
  decide +kernel

private def wits_6 : List ℕ := [2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 29, 2, 3, 2, 41, 2, 53, 2, 3, 2, 0, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3, 2, 47, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 227, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 31, 2, 167, 2, 3, 2, 17, 2, 13, 2, 3, 2, 239, 2, 5, 2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 107, 2, 5, 2, 3, 2, 53, 2, 0, 2, 3, 2, 5, 2, 137, 2, 3, 2, 7, 2, 31, 2, 3, 2, 0, 2, 59, 2, 3, 2, 23, 2, 5, 2, 3, 2, 127, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 631, 2, 3, 2, 257, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 181, 2, 3, 2, 503, 2]

private theorem gap_6 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 6 + 1) wits_6 = true := by
  decide +kernel

private theorem len_6 : wits_6.length = 209 := by
  decide +kernel

private def wits_7 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 61, 2, 3, 2, 5, 2, 47, 2, 3, 2, 19, 2, 0, 2, 3, 2, 109, 2, 7, 2, 3, 2, 71, 2, 5, 2, 3, 2, 29, 2, 113, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 19, 2, 3, 2, 97, 2, 5, 2, 3, 2, 311, 2, 7, 2, 3, 2, 5, 2, 317, 2, 3, 2, 17, 2, 89, 2, 3, 2, 13, 2, 0, 2, 3, 2, 191, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 131, 2, 3, 2, 47, 2, 7, 2, 3, 2, 0, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 53, 2, 3, 2, 5, 2, 101, 2, 3, 2, 7, 2, 157, 2, 3, 2, 151, 2, 17, 2, 3, 2, 37, 2, 5, 2, 3, 2, 43, 2, 83, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 73, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 137, 2, 127, 2, 3, 2, 167, 2]

private theorem gap_7 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 7 + 1) wits_7 = true := by
  decide +kernel

private theorem len_7 : wits_7.length = 209 := by
  decide +kernel

private def wits_8 : List ℕ := [2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 37, 2, 3, 2, 79, 2, 11, 2, 3, 2, 53, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 97, 2, 3, 2, 89, 2, 907, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 193, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 139, 2, 59, 2, 3, 2, 0, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 71, 2, 3, 2, 11, 2, 7, 2, 3, 2, 83, 2, 29, 2, 3, 2, 163, 2, 5, 2, 3, 2, 101, 2, 107, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 17, 2, 3, 2, 23, 2, 67, 2, 3, 2, 19, 2, 5, 2, 3, 2, 131, 2, 0, 2, 3, 2, 5, 2, 61, 2, 3, 2, 0, 2, 521, 2, 3, 2, 11, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 281, 2, 3, 2, 43, 2]

private theorem gap_8 : gapOK (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * 8 + 1) wits_8 = true := by
  decide +kernel

private theorem len_8 : wits_8.length = 209 := by
  decide +kernel

private theorem term_prime (j : ℕ) (hj : j < 10) : (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * j).Prime := by
  interval_cases j
  exacts [prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399, prime_100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609]

private theorem gap_composite (j k : ℕ) (hj : j < 9) (hk : k < 209) :
    ¬ (100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + 210 * j + 1 + k).Prime := by
  interval_cases j
  exacts [gapOK_sound _ _ gap_0 k (by rw [len_0]; exact hk), gapOK_sound _ _ gap_1 k (by rw [len_1]; exact hk), gapOK_sound _ _ gap_2 k (by rw [len_2]; exact hk), gapOK_sound _ _ gap_3 k (by rw [len_3]; exact hk), gapOK_sound _ _ gap_4 k (by rw [len_4]; exact hk), gapOK_sound _ _ gap_5 k (by rw [len_5]; exact hk), gapOK_sound _ _ gap_6 k (by rw [len_6]; exact hk), gapOK_sound _ _ gap_7 k (by rw [len_7]; exact hk), gapOK_sound _ _ gap_8 k (by rw [len_8]; exact hk)]

/-- The progression from 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 to 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 has common difference 210 and consists
of ten consecutive primes. -/
theorem ten_consecutive :
    ({100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609} : Set ℕ).IsAPAndPrimeProgressionOfLength 10 := by
  have hap : ({100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609} : Set ℕ).IsAPOfLengthWith
      10 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 210 := by
    constructor
    · norm_num [Set.encard_insert_of_notMem]
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop,
        nsmul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩, ⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩, ⟨8, by decide, rfl⟩, ⟨9, by decide, rfl⟩]
      · rintro ⟨j, hj, rfl⟩
        have : j < 10 := ENat.natCast_lt_natCast.mp hj
        interval_cases j <;> decide
  refine ⟨⟨100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, 210, hap⟩, Nat.count Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, hap.card, hap.eq.trans ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' : j < 10 := ENat.natCast_lt_natCast.mp hj
  rw [Erdos141Gaps.nth_prime_of_gaps (by norm_num) term_prime
    (fun j k hj hk => gap_composite j k (by omega) (by omega)) j hj']
  simp [Nat.mul_comm]

/-- There exists a length-ten arithmetic progression of consecutive primes. -/
theorem exists_ten : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 10 :=
  ⟨_, ten_consecutive⟩

/-- Every prefix of length `k ≤ 10` of the ten-term progression is a progression of `k`
consecutive primes. -/
theorem prefix_consecutive (k : ℕ) (hk : k ≤ 10) :
    ({100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + n • 210 | (n : ℕ) (_ : n < (k : ℕ∞))} : Set ℕ).IsAPAndPrimeProgressionOfLength k :=
  isAPAndPrime_of_gaps (by norm_num) (fun j hj => term_prime j (by omega))
    (fun j i hj hi => gap_composite j i (by omega) (by omega))

/-- Erdős Problem 141, `first_cases`: for every `3 ≤ k ≤ 10` there are `k` consecutive primes in
arithmetic progression (the first `k` terms of the ten-term progression). -/
theorem first_cases :
    ∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k := fun k _ hk =>
  ⟨_, prefix_consecutive k hk⟩

end ErdosSwarm.Erdos141Ten

