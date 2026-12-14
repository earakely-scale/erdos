module

public import FormalConjectures.ErdosProblems.«49»

/-!
# Erdős Problem 49, `primes_maximal`, for `N ≤ 1000`

Formal Conjectures asks (`erdos_49.variants.primes_maximal`, research open) whether
`f N = π N` for every `N ≥ 2`, where `f N` is the largest size of a set `A ⊆ {1, …, N}` on
which Euler's `φ` is strictly increasing. This file proves it for `2 ≤ N ≤ 1000`
(`primes_maximal_le`).

Method:
* Lower bound, for every `N`: the primes up to `N`, since `φ p = p - 1`.
* Upper bound: a patience-sorting certificate `cert`, a list of piles `(p, l)`. The pile `l` is
  strictly increasing, `φ` is non-increasing along it (`List.IsChain R l`), `p` is prime and
  `p ≤ max a 2` for every `a ∈ l`, and the representatives `p` are strictly increasing. Every
  `1 ≤ n ≤ 1000` lies in some pile. The kernel checks the totients using Euler's product over
  the prime factors and checks coverage using one bit per integer. A set on which `φ` is strictly
  increasing meets each pile at most once, so mapping each element to its pile's representative
  gives an injection into the primes `≤ N`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace ErdosSwarm.Erdos49Small

open Finset

/-- Euler's product over the distinct prime divisors of `n`. -/
def phiC (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)

theorem phiC_eq (n : ℕ) : phiC n = Nat.totient n :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

/-- Test primality using the least prime factor. -/
def isP (n : ℕ) : Bool := decide (2 ≤ n) && n.minFac == n

theorem isP_iff {n : ℕ} : isP n = true ↔ n.Prime := by
  simp [isP, Nat.prime_def_minFac]

/-- Consecutive elements of a pile: increasing in `n`, non-increasing in `φ`. -/
def R (a b : ℕ) : Prop := a < b ∧ phiC b ≤ phiC a

instance : DecidableRel R := fun a b => inferInstanceAs (Decidable (a < b ∧ phiC b ≤ phiC a))

instance : IsTrans ℕ R := ⟨fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩⟩

/-- The checks on one pile `(p, l)`. -/
def pileOK (q : ℕ × List ℕ) : Bool :=
  isP q.1 && q.2.all (fun a => decide (q.1 ≤ max a 2)) && decide (List.IsChain R q.2)

/-- The checks on a certificate, for `1 ≤ n ≤ B`. -/
def certOK (B : ℕ) (C : List (ℕ × List ℕ)) : Bool :=
  C.all pileOK && decide (List.IsChain (· < ·) (C.map Prod.fst)) &&
    (List.range' 1 B).all fun n => C.any fun q => q.2.contains n

/-- The pile of `a`, as found in `C`. -/
def pileOf (C : List (ℕ × List ℕ)) (a : ℕ) : ℕ × List ℕ :=
  (C.find? fun q => q.2.contains a).getD (0, [])

theorem pileOf_spec {B : ℕ} {C : List (ℕ × List ℕ)} (h : certOK B C = true) {a : ℕ}
    (ha1 : 1 ≤ a) (haB : a ≤ B) : pileOf C a ∈ C ∧ a ∈ (pileOf C a).2 := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range'_1] at h
  obtain ⟨q, hq, hqa⟩ := h.2 a ⟨ha1, by omega⟩
  have hs : (C.find? fun q => q.2.contains a).isSome := List.find?_isSome.2 ⟨q, hq, hqa⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [pileOf, hr, Option.getD_some]
  exact ⟨h1, by simpa using h2⟩

theorem upper {B : ℕ} {C : List (ℕ × List ℕ)} (h : certOK B C = true) {N : ℕ} (hN2 : 2 ≤ N)
    (hNB : N ≤ B) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hm : StrictMonoOn Nat.totient (A : Set ℕ)) : A.card ≤ Nat.primeCounting N := by
  have hC := h
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hpiles, hreps⟩, -⟩ := hC
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.1 (hA ha)
  have hspec : ∀ a ∈ A, pileOf C a ∈ C ∧ a ∈ (pileOf C a).2 := fun a ha =>
    pileOf_spec h (hmem a ha).1 ((hmem a ha).2.trans hNB)
  -- the representative of `a`'s pile is a prime `≤ N`
  have hrep : ∀ a ∈ A, (pileOf C a).1 ∈ Nat.primesBelow (N + 1) := by
    intro a ha
    obtain ⟨hq, haq⟩ := hspec a ha
    have hok := hpiles _ hq
    simp only [pileOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hp, hle⟩, -⟩ := hok
    have := hle a haq
    rw [Nat.mem_primesBelow]
    exact ⟨by have := (hmem a ha).2; omega, isP_iff.1 hp⟩
  have hinj : Set.InjOn (fun a => (pileOf C a).1) (A : Set ℕ) := by
    intro a ha b hb hab
    simp only at hab
    obtain ⟨hqa, haq⟩ := hspec a ha
    obtain ⟨hqb, hbq⟩ := hspec b hb
    have hnd : (C.map Prod.fst).Nodup :=
      (List.isChain_iff_pairwise.1 hreps).imp (fun h => Nat.ne_of_lt h)
    have hq : pileOf C a = pileOf C b := List.inj_on_of_nodup_map hnd hqa hqb hab
    rw [← hq] at hbq
    have hok := hpiles _ hqa
    simp only [pileOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hpw : (pileOf C a).2.Pairwise R := List.isChain_iff_pairwise.1 hok.2
    by_contra hne
    have hS : (pileOf C a).2.Pairwise (fun x y => ¬ (x ∈ A ∧ y ∈ A)) := by
      refine hpw.imp fun {x y} hxy hxyA => ?_
      obtain ⟨h1, h2⟩ := hxy
      have := hm (Finset.mem_coe.2 hxyA.1) (Finset.mem_coe.2 hxyA.2) h1
      rw [← phiC_eq, ← phiC_eq] at this
      omega
    have : Std.Symm (fun x y : ℕ => ¬ (x ∈ A ∧ y ∈ A)) :=
      ⟨fun _ _ h hc => h ⟨hc.2, hc.1⟩⟩
    exact hS.forall haq hbq hne ⟨ha, hb⟩
  calc A.card = (A.image fun a => (pileOf C a).1).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Nat.primesBelow (N + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
        exact hrep a ha
    _ = Nat.primeCounting N := Nat.primesBelow_card_eq_primeCounting' (N + 1)

theorem lower (N : ℕ) : Nat.primeCounting N ∈ {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k} := by
  refine ⟨Nat.primesBelow (N + 1), ?_, ?_, Nat.primesBelow_card_eq_primeCounting' (N + 1)⟩
  · intro p hp
    rw [Nat.mem_primesBelow] at hp
    exact Finset.mem_Icc.2 ⟨hp.2.one_le, by omega⟩
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Nat.mem_primesBelow] at hp hq
    rw [Nat.totient_prime hp.2, Nat.totient_prime hq.2]
    have := hp.2.two_le
    omega

def cert : List (ℕ × List ℕ) := [(2, [1,2]),
  (3, [3,4,6]),
  (5, [5,8,10,12]),
  (7, [7,9,14,18]),
  (11, [11,15,16,20,24,30]),
  (13, [13,21,22]),
  (17, [17,26,28,36,42]),
  (19, [19,27,32,34,40,48,60]),
  (23, [23,25,33,38,54]),
  (29, [29,35,39,44,50,66]),
  (31, [31,45,46]),
  (37, [37,51,52,56,70,72,78,84,90]),
  (41, [41,55,57,58]),
  (43, [43,49,62]),
  (47, [47,63,64,68,80,96,102,120]),
  (53, [53,65,69,74,76,108,114,126]),
  (59, [59,75,82,88,100,110,132,150]),
  (61, [61,77,81,86,98]),
  (67, [67,85,87,92,138]),
  (71, [71,93,94]),
  (73, [73,91,95,99,104,105,112,130,140,144,156,168,180,210]),
  (79, [79,106]),
  (83, [83,111,116,162]),
  (89, [89,115,117,118,174]),
  (97, [97,119,122,124,154,186,198]),
  (101, [101,123,128,136,160,170,192,204,240]),
  (103, [103,125,129,134]),
  (107, [107,135,142]),
  (109, [109,133,141,146,148,152,182,190,216,222,228,234,252,270]),
  (113, [113,121,147,158]),
  (127, [127,143,145,153,164,165,176,200,220,246,264,300,330]),
  (131, [131,155,159,166]),
  (137, [137,161,171,172,196,258,294]),
  (139, [139,175,177,178,184,230,276]),
  (149, [149,183,188,282]),
  (151, [151,185,189,194,195,208,224,238,260,280,288,306,312,336,360,390,420]),
  (157, [157,169,201,202,250]),
  (163, [163,187,205,206]),
  (167, [167,207,212,318]),
  (173, [173,203,213,214]),
  (179, [179,215,218,266,324,342,378]),
  (181, [181,209,217,219,225,226,232,242]),
  (191, [191,231,236,290,348]),
  (193, [193,221,235,237,244,248,286,308,310,350,354]),
  (197, [197,243,254,366,372,396,450,462]),
  (199, [199,245,249,255,256,272,320,340,384,408,480,510]),
  (211, [211,261,262]),
  (223, [223,247,259,265,267,268,322,402,414]),
  (227, [227,253,273,274]),
  (229, [229,275,278]),
  (233, [233,279,284,426]),
  (239, [239,285,292,296,304,315,364,370,380,432,438,444,456,468,504,540,546,570,630]),
  (241, [241,287,291,297,298]),
  (251, [251,295,302]),
  (257, [257,301,303,314,316,338,474]),
  (263, [263,305,309,326,328,352,374,400,410,440,492,528,600,660]),
  (269, [269,299,321,332,486]),
  (271, [271,325,327,333,334,498]),
  (277, [277,289,335,339,344,392,406,430,490,516,522,588]),
  (281, [281,319,329,345,346]),
  (283, [283,351,356,368,460,534,552,690]),
  (293, [293,323,355,357,358]),
  (307, [307,341,343,362,418,434,558,594]),
  (311, [311,363,375,376,470,564]),
  (313, [313,365,369,382]),
  (317, [317,371,381,385,386,388,416,442,448,476,520,560,576,582,612,624,672,714,720,780,840]),
  (331, [331,387,394]),
  (337, [337,377,393,398]),
  (347, [347,361,395,399,404,500,550,606,750]),
  (349, [349,405,412,618]),
  (353, [353,391,411,422,424,530,636]),
  (359, [359,413,415,417,423,428,642]),
  (367, [367,403,407,425,429,435,436,494,518,532,648,654,666,684,702,756,798,810]),
  (373, [373,427,441,446,484,506,726]),
  (379, [379,445,447,452,464,580,678,696,870]),
  (383, [383,453,454]),
  (389, [389,455,458]),
  (397, [397,437,459,465,466,472,590,708]),
  (401, [401,451,469,471,477,478]),
  (409, [409,475,482,488,495,496,525,572,574,610,616,620,650,700,732,738,744,770,792,858,900,924,930,990]),
  (419, [419,483,502]),
  (421, [421,473,485,489,507,508,602,762,774,882]),
  (431, [431,497,501,512,514,544,640,680,768,816,960]),
  (433, [433,481,505,513,524,786]),
  (439, [439,511,515,519,526]),
  (443, [443,531,536,598,644,670,804,828,966]),
  (449, [449,493,535,537,538]),
  (457, [457,539,542]),
  (461, [461,517,543,548,578,822]),
  (463, [463,545,549,554,556,658,834,846]),
  (467, [467,555,562,568,638,710,852]),
  (479, [479,553,561,566]),
  (487, [487,527,533,565,567,584,585,592,608,646,728,730,740,760,864,876,888,910,912,918,936]),
  (491, [491,573,586]),
  (499, [499,575,579,595,596,686]),
  (503, [503,581,591,604,682,894]),
  (509, [509,529,551,559,597,603,609,614,906]),
  (521, [521,583,605,615,622]),
  (523, [523,621,626,628,632,676,742,790,942,948,954]),
  (541, [541,589,623,625,627,634]),
  (547, [547,633,639,645,652,656,704,748,800,820,850,880,984]),
  (557, [557,611,635,637,651,662,664,830,972,978]),
  (563, [563,655,657,663,668,996]),
  (569, [569,665,674,688,735,754,784,812,860,980]),
  (571, [571,669,675,692,722]),
  (577, [577,629,679,681,693,694]),
  (587, [587,649,685,687,698,826]),
  (593, [593,695,699,705,706,712,736,782,890,920]),
  (599, [599,711,716]),
  (601, [601,671,707,715,717,718]),
  (607, [607,723,724,806,814,836,854,868,950]),
  (613, [613,721,725,729,734]),
  (617, [617,667,741,746,752,940]),
  (619, [619,745,747,758]),
  (631, [631,689,753,759,764]),
  (641, [641,697,749,755,765,766]),
  (643, [643,771,772,776,832,884,896,952,970]),
  (647, [647,775,777,778]),
  (653, [653,703,763,783,788]),
  (659, [659,785,789,794,796,874,938]),
  (661, [661,713,737,795,802,808,825,902,1000]),
  (673, [673,731,791,801,805,818,824]),
  (677, [677,807,819,838,848]),
  (683, [683,813,837,842,844,946,994]),
  (691, [691,815,831,855,856]),
  (701, [701,767,833,835,843,861,862]),
  (709, [709,781,845,849,866,872,945,962,988]),
  (719, [719,847,867,878]),
  (727, [727,779,793,803,865,873,885,886,968]),
  (733, [733,875,879,891,892]),
  (739, [739,799,895,897,898,904,928,986]),
  (743, [743,903,908]),
  (751, [751,905,909,914,916]),
  (757, [757,817,889,915,922]),
  (761, [761,921,926]),
  (769, [769,925,927,932,944]),
  (773, [773,931,933,934]),
  (787, [787,869,917,935,939,956]),
  (797, [797,851,871,951,957,958]),
  (809, [809,955,963,964,975,976,992]),
  (811, [811,965,969,974]),
  (821, [821,841,981,982]),
  (823, [823,913,959,985,987,998]),
  (827, [827,993,999]),
  (829, [829,893,973,995]),
  (839, [839,901]),
  (853, [853,899,923]),
  (857, [857]),
  (859, [859]),
  (863, [863]),
  (877, [877,949]),
  (881, [881,943,979]),
  (883, [883]),
  (887, [887]),
  (907, [907]),
  (911, [911]),
  (919, [919]),
  (929, [929,989]),
  (937, [937,961]),
  (941, [941]),
  (947, [947]),
  (953, [953]),
  (967, [967]),
  (971, [971]),
  (977, [977]),
  (983, [983]),
  (991, [991]),
  (997, [997])]

/-- Combine the bit masks of all entries in a list by bitwise OR. -/
private def bitUnion {α : Type*} (mask : α → ℕ) (l : List α) : ℕ :=
  l.foldr (fun x m => mask x ||| m) 0

private theorem testBit_bitUnion {α : Type*} (mask : α → ℕ) (l : List α) (n : ℕ) :
    (bitUnion mask l).testBit n = l.any (fun x => (mask x).testBit n) := by
  induction l with
  | nil => simp [bitUnion]
  | cons x xs ih =>
    change (mask x ||| bitUnion mask xs).testBit n = _
    rw [Nat.testBit_or, ih, List.any_cons]

/-- Each entry `x` sets bit `x`. Take the union within each pile and then across all piles. -/
private theorem cert_covers :
    (List.range' 1 1000).all (fun n => cert.any fun q => q.2.contains n) = true := by
  have h : (List.range' 1 1000).all
      (bitUnion (fun q : ℕ × List ℕ => bitUnion (fun x => 2 ^ x) q.2) cert).testBit = true := by
    decide +kernel
  rw [List.all_eq_true] at h ⊢
  intro n hn
  simpa only [testBit_bitUnion, Nat.testBit_two_pow, List.any_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, exists_prop, exists_eq_right] using h n hn

/-- The certificate passes its checks for `1 ≤ n ≤ 1000`. -/
theorem cert_ok : certOK 1000 cert = true := by
  unfold certOK
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert_covers⟩

/-- FC `erdos_49.variants.primes_maximal` with the extra hypothesis `N ≤ 1000`. -/
theorem primes_maximal_le :
    ∀ N : ℕ, 2 ≤ N → N ≤ 1000 → Erdos49.f N = Nat.primeCounting N := by
  intro N hN2 hNB
  apply IsGreatest.csSup_eq
  refine ⟨lower N, ?_⟩
  rintro k ⟨A, hA, hm, rfl⟩
  exact upper cert_ok hN2 hNB A hA hm

end ErdosSwarm.Erdos49Small
