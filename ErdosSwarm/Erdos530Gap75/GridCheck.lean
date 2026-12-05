import ErdosSwarm.Erdos530Gap78.GridCheck

/-!
# A kernel-evaluable test for the 74/75 grid certificate (brief A3b-2)

`experiments/erdos530/grid-certificate-75/row.json` certifies the `R = 32` coupled-shift
grid inequality of the 74/75 cover (`GridLower`, `Data.lean`) with 490 witnesses, each of
65 binned masses and a level, and 7,348 blocks (its `NOTES.md`, inequality (1) and the two
sections after it). `gridCheck75 r last PL PR ws blocks` is `verify.py`'s test of a list of
blocks of one entry of the allocation table, on natural numbers:

* `r` is the radius of the entry (`0` for a knot entry) and `last` its last profile position
  (the largest overlap `hi` of a knot entry, `r` for a radius entry);
* `PL`, `PR` hold the integer profiles of the 12 signed bands (heights in units of
  `1/16384`) in 16-bit digits, at the index `band * (last + 1) + position` (`prof75`); `PR`
  is the second profile of a radius entry;
* a witness is a pair `(Bn, L)`: the 65 binned masses (units of `1/4096`) are the 16-bit
  digits of `Bn`, the level is `L / 65536`;
* a block is `(a, b, c, d, w)`: outsider nodes `a ≤ i ≤ b`, distances `c ≤ l − i ≤ d` to the
  other end of the overlap, and the index `w` of its witness in `ws`.

For every block it tests the inequality of the note in the form
`need ≤ 50000000 · ∑ₛ S(Yₛ, zₛ)` with `S(y, z) = y² − (y − z)₊²`, where `need` collects the
terms of a witness that do not depend on the block (`need75`). With the note's letters, the
test is `500·(8·3099999·U·L − 10⁵·(Q + ∑ X²) + 10⁵·∑ S) > 16001·4·10⁵·U²`, `U = 65536`.

The arithmetic is the one of `Erdos530Gap78/GridCheck.lean`: packed vectors, values used
twice evaluated first (`forceN`), bare recursor loops (`sumR`, `minR`, `maxR`), and no
`match` on a numeral inside a loop (the bands are found by truncated subtractions, the two
kernels by table look-ups). The interval extrema are plain loops: over the whole certificate
they take about 17 million steps.

`gridCheck75_spec` is the statement for the bridge: a passing test gives `BlockOK75` for
every block of the list, an inequality between sums of the plain functions `x75`, `y75`,
`zS75` (no packed vector of the evaluation appears in it; `y75_le`, `minR_le`, `le_maxR`
unpack the interval extrema).

`emit_lean.py --check` in the certificate's folder replays all 7,348 blocks with exactly this
arithmetic and finds every numerator equal to `verify.py`'s (a computation, not Lean).
`GridCheckSample.lean` has the kernel's evaluation on two small shards. The passage from
`BlockOK75` to `GridLower` (the bridge, brief A3b-3), the data shards with the coverage of
all pairs (brief A3b-4) and the link between `PL`, `PR` and the table `alloc32` are not in
this file.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset ErdosSwarm.Erdos530Gap428.Packed
open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq sumR sumR_eq minR minR_le minR_le_top
  minR_congr dig16 dig32 dig16_eq dig32_eq pack32 pack32_eq)

/-! ## Loops and digits -/

/-- The largest of `0, f 0, …, f (n - 1)` (`a + (b - a)` is `max a b`). -/
def maxR (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k ih => forceN ih fun a => Nat.add a (Nat.sub (f k) a)) n

theorem maxR_succ (f : ℕ → ℕ) (n : ℕ) :
    maxR f (n + 1) = maxR f n + (f n - maxR f n) := rfl

theorem le_maxR (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) : f k ≤ maxR f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · have := ih h
      omega
    · omega

theorem maxR_le (f : ℕ → ℕ) {n B : ℕ} (h : ∀ k < n, f k ≤ B) : maxR f n ≤ B := by
  induction n with
  | zero => exact Nat.zero_le B
  | succ n ih =>
    rw [maxR_succ]
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h n (by omega)
    omega

/-- The 64-bit digit of `x` at index `j`, by a shift and a mask. -/
def dig64 (x j : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 64 j)) 18446744073709551615

theorem dig64_eq (x j : ℕ) : dig64 x j = digit 64 x j := by
  show (x >>> (64 * j)) &&& (2 ^ 64 - 1) = _
  rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- The packing of `f 0, …, f (n - 1)` into 64-bit digits. -/
def pack64 (f : ℕ → ℕ) (n : ℕ) : ℕ := sumR (fun k => Nat.shiftLeft (f k) (Nat.mul 64 k)) n

theorem pack64_eq (f : ℕ → ℕ) (n : ℕ) : pack64 f n = ev 64 f n := by
  rw [pack64, sumR_eq, ev]
  refine sum_congr rfl fun k _ => ?_
  show f k <<< (64 * k) = _
  rw [Nat.shiftLeft_eq]

/-- `min x last`, by two truncated subtractions. -/
def clip75 (last x : ℕ) : ℕ := Nat.sub x (Nat.sub x last)

theorem clip75_eq (last x : ℕ) : clip75 last x = min x last := by
  show x - (x - last) = _
  omega

/-! ## The kernel

With `D = 1600·lcm(1², …, 7²) = 282240000`, the grid weight is `W(t/16) = ker75 |t| / D`:
the narrow tent gives `4` at `t = 0` and the seven broad tents give `kerB75`. -/

/-- `D·(W(d/16) − 4·1_{d = 0})`: the seven broad tents `a_h·(16h − d)₊`,
`a_h = c_h·D/(1600h²)`, `c = (4, 2, 7, 10, 5, 37, 10)`. -/
def kerB75 (d : ℕ) : ℕ :=
  705600 * (16 - d) + 88200 * (32 - d) + 137200 * (48 - d) + 110250 * (64 - d) +
    35280 * (80 - d) + 181300 * (96 - d) + 36000 * (112 - d)

/-- The values `kerB75 d`, `d < 112`, in 32-bit digits. -/
def kerBTable : ℕ :=
  0x8ca0000119400001a5e0000232800002bf2000034bc00003d860000465000004f1a000057e4000060ae000069780000724200007b0c000083d600008ca00000c1ad4000f6ba80012bc7c00160d5000195e24001caef8001fffcc002350a00026a1740029f248002d431c003093f00033e4c400373598003a866c003dd7400041b1e400458c880049672c004d41d000511c740054f7180058d1bc005cac6000608704006461a800683c4c006c16f0006ff1940073cc380077a6dc007b818000810ace0086941c008c1d6a0091a6b800973006009cb95400a242a200a7cbf000ad553e00b2de8c00b867da00bdf12800c37a7600c903c400ce8d1200d4166000dbb79e00e358dc00eafa1a00f29b5800fa3c960101ddd401097f12011120500118c18e012062cc0128040a012fa54801374686013ee7c401468902014e2a400157240601601dcc0169179201721158017b0b1e018404e4018cfeaa0195f870019ef23601a7ebfc01b0e5c201b9df8801c2d94e01cbd31401d4ccda01ddc6a001f184a6020542ac021900b2022cbeb802407cbe02543ac40267f8ca027bb6d0028f74d602a332dc02b6f0e202caaee802de6cee02f22af40305e8fa0319a700

/-- `kerB75` read from `kerBTable`. -/
def kerBT (d : ℕ) : ℕ := dig32 kerBTable d

theorem kerB75_eq_zero {d : ℕ} (hd : 112 ≤ d) : kerB75 d = 0 := by
  unfold kerB75
  omega

theorem kerBT_eq (d : ℕ) : kerBT d = kerB75 d := by
  rcases Nat.lt_or_ge d 112 with h | h
  · have key : ∀ d < 112, kerBT d = kerB75 d := by decide +kernel
    exact key d h
  · rw [kerB75_eq_zero h, kerBT, dig32_eq]
    exact digit_eq_zero (n := 112) (show kerBTable < 2 ^ (32 * 112) by decide +kernel) h

/-- `D·W(d/16)` at the grid distance `d`. -/
def ker75 (d : ℕ) : ℕ := Nat.add (kerBT d) (Nat.mul 1128960000 (Nat.sub 1 d))

theorem ker75_eq (d : ℕ) : ker75 d = kerB75 d + 1128960000 * (1 - d) := by
  rw [← kerBT_eq]
  rfl

/-- The values `kerB75 |t|`, `-111 ≤ t ≤ 111`, in 64-bit digits at the index `t + 111`. -/
def kerP : ℕ :=
  0x8ca00000000000011940000000000001a5e00000000000023280000000000002bf200000000000034bc0000000000003d8600000000000046500000000000004f1a00000000000057e400000000000060ae000000000000697800000000000072420000000000007b0c00000000000083d60000000000008ca0000000000000c1ad400000000000f6ba8000000000012bc7c0000000000160d500000000000195e2400000000001caef800000000001fffcc00000000002350a0000000000026a174000000000029f24800000000002d431c00000000003093f0000000000033e4c4000000000037359800000000003a866c00000000003dd740000000000041b1e40000000000458c88000000000049672c00000000004d41d00000000000511c74000000000054f718000000000058d1bc00000000005cac60000000000060870400000000006461a80000000000683c4c00000000006c16f000000000006ff194000000000073cc38000000000077a6dc00000000007b81800000000000810ace000000000086941c00000000008c1d6a000000000091a6b8000000000097300600000000009cb9540000000000a242a20000000000a7cbf00000000000ad553e0000000000b2de8c0000000000b867da0000000000bdf1280000000000c37a760000000000c903c40000000000ce8d120000000000d416600000000000dbb79e0000000000e358dc0000000000eafa1a0000000000f29b580000000000fa3c96000000000101ddd40000000001097f120000000001112050000000000118c18e00000000012062cc000000000128040a00000000012fa548000000000137468600000000013ee7c4000000000146890200000000014e2a4000000000015724060000000001601dcc0000000001691792000000000172115800000000017b0b1e00000000018404e400000000018cfeaa000000000195f87000000000019ef2360000000001a7ebfc0000000001b0e5c20000000001b9df880000000001c2d94e0000000001cbd3140000000001d4ccda0000000001ddc6a00000000001f184a600000000020542ac00000000021900b200000000022cbeb80000000002407cbe0000000002543ac4000000000267f8ca00000000027bb6d000000000028f74d60000000002a332dc0000000002b6f0e20000000002caaee80000000002de6cee0000000002f22af4000000000305e8fa000000000319a700000000000305e8fa0000000002f22af40000000002de6cee0000000002caaee80000000002b6f0e20000000002a332dc00000000028f74d600000000027bb6d0000000000267f8ca0000000002543ac40000000002407cbe00000000022cbeb800000000021900b200000000020542ac0000000001f184a60000000001ddc6a00000000001d4ccda0000000001cbd3140000000001c2d94e0000000001b9df880000000001b0e5c20000000001a7ebfc00000000019ef236000000000195f87000000000018cfeaa00000000018404e400000000017b0b1e000000000172115800000000016917920000000001601dcc000000000157240600000000014e2a40000000000146890200000000013ee7c4000000000137468600000000012fa548000000000128040a00000000012062cc000000000118c18e00000000011120500000000001097f12000000000101ddd40000000000fa3c960000000000f29b580000000000eafa1a0000000000e358dc0000000000dbb79e0000000000d416600000000000ce8d120000000000c903c40000000000c37a760000000000bdf1280000000000b867da0000000000b2de8c0000000000ad553e0000000000a7cbf00000000000a242a200000000009cb9540000000000973006000000000091a6b800000000008c1d6a000000000086941c0000000000810ace00000000007b8180000000000077a6dc000000000073cc3800000000006ff19400000000006c16f00000000000683c4c00000000006461a8000000000060870400000000005cac60000000000058d1bc000000000054f7180000000000511c7400000000004d41d0000000000049672c0000000000458c88000000000041b1e400000000003dd74000000000003a866c0000000000373598000000000033e4c400000000003093f000000000002d431c000000000029f248000000000026a17400000000002350a000000000001fffcc00000000001caef80000000000195e240000000000160d50000000000012bc7c00000000000f6ba800000000000c1ad4000000000008ca000000000000083d60000000000007b0c0000000000007242000000000000697800000000000060ae00000000000057e40000000000004f1a00000000000046500000000000003d8600000000000034bc0000000000002bf200000000000023280000000000001a5e000000000000119400000000000008ca0

theorem digit_kerP : ∀ m < 223, digit 64 kerP m = kerB75 ((m - 111) + (111 - m)) := by
  decide +kernel

theorem kerP_lt : kerP < 2 ^ (64 * 223) := by decide +kernel

/-! ## A witness

The broad potential of a witness is one product of two packed numbers: the 64-bit digits of
`massP Bn * kerP` are the convolution of the masses with the broad kernel
(`Erdos530Gap428.Packed.ev_mul_ev`; no digit overflows, every sum is below `2⁴⁸`). -/

/-- The mass at the node `j ≤ 512`, in units of `1/4096`: the bin `⌊j/8⌋`. -/
def mass75 (Bn j : ℕ) : ℕ := digit 16 Bn (j / 8)

/-- `4096·D·(Mv)_j` for the mass vector `v` of the witness, `M = G − 4·Id`. -/
def broad75 (Bn j : ℕ) : ℕ :=
  ∑ k ∈ range 513, mass75 Bn k * kerB75 ((j - k) + (k - j))

/-- `X_j = (L − ⌊U·(Mv)_j⌋)₊`, `U = 65536`. -/
def x75 (Bn L j : ℕ) : ℕ := L - 16 * broad75 Bn j / 282240000

/-- `Q + ∑ X²`, with `Q = ⌈4U²·vᵀMv⌉`. -/
def pen75 (Bn L : ℕ) : ℕ :=
  (1024 * ∑ j ∈ range 513, mass75 Bn j * broad75 Bn j + 282239999) / 282240000 +
    ∑ j ∈ range 513, x75 Bn L j ^ 2

/-- What the savings of a block must reach: the block passes when
`need75 ≤ 50000000·∑ S`, which is `16001·4·10⁵·U² < 500·(8·3099999·U·L − 10⁵·(Q + ∑ X²) +
10⁵·∑ S)` (`27489508681318400000 = 16001·4·10⁵·U²`, `812646137856000 = 500·8·3099999·U`). -/
def need75 (Bn L : ℕ) : ℕ :=
  27489508681318400000 + 50000000 * pen75 Bn L + 1 - 812646137856000 * L

/-- The packed masses, 513 digits of 64 bits. -/
def massP (Bn : ℕ) : ℕ := pack64 (fun j => dig16 Bn (Nat.div j 8)) 513

/-- The packed `4096·D·(Mv)`: the digit of 64 bits at the index `j + 111` is `broad75 Bn j`. -/
def broadP (MP : ℕ) : ℕ := Nat.mul MP kerP

/-- The packed `X`, 513 digits of 32 bits, from the packed broad potential. -/
def xP (BR L : ℕ) : ℕ :=
  pack32 (fun j => Nat.sub L (Nat.div (Nat.mul 16 (dig64 BR (Nat.add j 111))) 282240000)) 513

/-- `need75` from the packed vectors. -/
def needP (L MP BR X : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add 27489508681318400000 (Nat.mul 50000000 (Nat.add
      (Nat.div (Nat.add (Nat.mul 1024
        (sumR (fun j => Nat.mul (dig64 MP j) (dig64 BR (Nat.add j 111))) 513)) 282239999)
        282240000)
      (sumR (fun j => Nat.pow (dig32 X j) 2) 513)))) 1)
    (Nat.mul 812646137856000 L)

/-- Evaluate the packed `X` and `need75` of every witness, test `0 < L < 2U`, and pass the
list of pairs `(X, need)` on. -/
def prepared75 : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], k => k []
  | (Bn, L) :: ws, k =>
    Nat.blt 0 L && (Nat.blt L 131072 &&
      forceN (massP Bn) fun MP => forceN (broadP MP) fun BR => forceN (xP BR L) fun X =>
      forceN (needP L MP BR X) fun need =>
        prepared75 ws fun ps => k ((X, need) :: ps))

/-! ## The shares of a block

Offsets are indexed by `s = t + lo` with `lo = min 111 a`, so `t = s − lo` runs through
`[-111, 111] ∩ [-a, 512 − b]` for `s < n`. -/

/-- The signed band of the offset `t = s − lo`: `2k` for `t ≤ 0` and `2k + 1` for `t > 0`,
where `k` counts the band starts `12, 24, 40, 56, 80` that are at most `|t|`. -/
def band75 (lo s : ℕ) : ℕ :=
  forceN (Nat.add (Nat.sub s lo) (Nat.sub lo s)) fun d =>
    Nat.add (Nat.mul 2 (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.sub 1 (Nat.sub 12 d)) (Nat.sub 1 (Nat.sub 24 d))) (Nat.sub 1 (Nat.sub 40 d)))
      (Nat.sub 1 (Nat.sub 56 d))) (Nat.sub 1 (Nat.sub 80 d))))
      (Nat.sub 1 (Nat.sub 1 (Nat.sub s lo)))

/-- The profile ordinate of a band at a position, from the packed profiles. -/
def prof75 (P stride band pos : ℕ) : ℕ := dig16 P (Nat.add (Nat.mul band stride) pos)

/-- A lower bound for the first height `P_l(i, t)·16384` over the block, in one band: the
least ordinate over the positions `[a, b]`; for a radius entry the least over the pieces
that can occur (first profile if `a < r`, second profile on the distances `[c, d]` if
`c < r`, the common ordinate if `b ≥ r` and `d ≥ r`). -/
def own75 (r last stride PL PR a b c d band : ℕ) : ℕ :=
  bif Nat.beq r 0 then
    minR (fun q => prof75 PL stride band (clip75 last (Nat.add a q))) (Nat.add (Nat.sub b a) 1)
  else
    forceN (bif Nat.blt a r then
        minR (fun q => prof75 PL stride band (clip75 last (Nat.add a q)))
          (Nat.add (Nat.sub b a) 1)
      else 4294967295) fun m1 =>
    forceN (bif Nat.blt c r then
        minR (fun q => prof75 PR stride band (clip75 last (Nat.add c q)))
          (Nat.add (Nat.sub d c) 1)
      else 4294967295) fun m2 =>
    forceN (bif Nat.ble r b && Nat.ble r d then prof75 PL stride band last
      else 4294967295) fun m3 =>
    forceN (Nat.sub m1 (Nat.sub m1 m2)) fun m => Nat.sub m (Nat.sub m m3)

/-- An upper bound for the subtracted height `P_l(l − j, t)·16384` over the block at the
offset index `s`: the largest ordinate over the positions `[c − t, d − t]` (clipped to the
profile); for a radius entry the largest over the pieces that can occur (the second profile
on `[a + t, b + t]`, the common ordinate). -/
def partner75 (r last stride PL PR lo a b c d band s : ℕ) : ℕ :=
  bif Nat.beq r 0 then
    maxR (fun q => prof75 PL stride band
      (clip75 last (Nat.sub (Nat.add (Nat.add c lo) q) s))) (Nat.add (Nat.sub d c) 1)
  else
    forceN (bif Nat.ble (Nat.add r s) (Nat.add c lo) then 0 else
      maxR (fun q => prof75 PL stride band
        (clip75 last (Nat.sub (Nat.add (Nat.add c lo) q) s))) (Nat.add (Nat.sub d c) 1))
      fun lm =>
    forceN (bif Nat.ble (Nat.add r s) (Nat.add c lo) || Nat.blt (Nat.add a s) (Nat.add r lo)
      then maxR (fun q => prof75 PR stride band
        (clip75 last (Nat.sub (Nat.add (Nat.add a s) q) lo))) (Nat.add (Nat.sub b a) 1)
      else 0) fun rm =>
    forceN (Nat.add lm (Nat.sub rm lm)) fun p =>
      bif Nat.ble (Nat.add r s) (Nat.add d lo) && Nat.ble (Nat.add r lo) (Nat.add b s) then
        Nat.add p (Nat.sub (prof75 PL stride band last) p)
      else p

/-- The lower numerator `m_t` of the share in units of `1/32768` at the offset index `s`:
`32768` if every seed node at this offset is outside the overlap (`t > d`), otherwise
`16384 + own − partner`, with `own` read from the packed vector `O` of the 12 bands. -/
def coef75 (r last stride PL PR lo a b c d O s : ℕ) : ℕ :=
  bif Nat.blt (Nat.add d lo) s then 32768
  else forceN (band75 lo s) fun band =>
    Nat.sub (Nat.add 16384 (dig32 O band)) (partner75 r last stride PL PR lo a b c d band s)

/-- The lower bound `z_t` for `U·Z` at the offset index `s`:
`⌊2·6997·K_t·m_t / (1000·D)⌋`. -/
def z75 (r last stride PL PR lo a b c d O s : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul 13994 (ker75 (Nat.add (Nat.sub s lo) (Nat.sub lo s))))
    (coef75 r last stride PL PR lo a b c d O s)) 282240000000

/-- The saving `S(y, z) = y² − (y − z)₊²`. -/
def save75 (y z : ℕ) : ℕ :=
  forceN y fun y => forceN (Nat.sub y z) fun res => Nat.sub (Nat.mul y y) (Nat.mul res res)

theorem save75_eq (y z : ℕ) : save75 y z = y * y - (y - z) * (y - z) := rfl

/-! ## The test -/

/-- The entry `i` of a list of pairs (`(0, 0)` beyond its end). -/
def nth75 : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | p :: _, 0 => p
  | _ :: ps, i + 1 => nth75 ps i

/-- The packed `Y`, `n` digits of 32 bits: `Y_s = min_{a ≤ i ≤ b} X_{i + t}`. -/
def yP (a b lo n X : ℕ) : ℕ :=
  pack32 (fun s => minR (fun q => dig32 X (Nat.add (Nat.add (Nat.sub a lo) s) q))
    (Nat.add (Nat.sub b a) 1)) n

/-- The packed lower bounds of the first height in the 12 bands. -/
def ownP (r last stride PL PR a b c d : ℕ) : ℕ :=
  pack32 (fun band => own75 r last stride PL PR a b c d band) 12

/-- The test of one block with the packed `X` and the `need` of its witness. -/
def blockOK75 (r last stride PL PR X need a b c d : ℕ) : Bool :=
  Nat.ble a b && (Nat.ble b 512 && (Nat.ble c d && (Nat.ble d 512 &&
    forceN (Nat.sub a (Nat.sub a 111)) fun lo =>
    forceN (Nat.add (Nat.add lo (Nat.sub (Nat.sub 512 b) (Nat.sub (Nat.sub 512 b) 111))) 1)
      fun n =>
    forceN (yP a b lo n X) fun Y =>
    forceN (ownP r last stride PL PR a b c d) fun O =>
      Nat.ble need (Nat.mul 50000000
        (sumR (fun s => save75 (dig32 Y s) (z75 r last stride PL PR lo a b c d O s)) n)))))

/-- Every block of the list passes with the witness it names. -/
def blocksOK75 (r last stride PL PR nw : ℕ) (prep : List (ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, b, c, d, w) :: rest =>
    Nat.blt w nw &&
      ((forceN (nth75 prep w).1 fun X => forceN (nth75 prep w).2 fun need =>
          blockOK75 r last stride PL PR X need a b c d) &&
        blocksOK75 r last stride PL PR nw prep rest)

/-- The test of a list of blocks of one entry of the allocation table (radius `r`, or `0`;
last profile position `last`; packed profiles `PL`, `PR`) with the witnesses `ws` (pairs of
packed binned masses and level). A block is `(a, b, c, d, w)`: outsider nodes `[a, b]`,
distances `[c, d]` to the other end of the overlap, witness `ws[w]`. -/
def gridCheck75 (r last PL PR : ℕ) (ws : List (ℕ × ℕ))
    (blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  forceN (Nat.add last 1) fun stride => forceN PL fun PL => forceN PR fun PR =>
    forceN ws.length fun nw =>
      prepared75 ws fun prep => blocksOK75 r last stride PL PR nw prep blocks

/-! ## What a passing block says

The statement that the bridge (brief A3b-3) starts from, on the mathematical quantities
`x75`, `need75` and the profile reads `own75`, `partner75`; it does not mention the packed
vectors `X`, `Y`, `O` of the evaluation. -/

/-- The number of offsets left of the outsider, `min 111 a`. -/
def lo75 (a : ℕ) : ℕ := a - (a - 111)

/-- The number of offsets, `min 111 a + min 111 (512 − b) + 1`. -/
def cnt75 (a b : ℕ) : ℕ := lo75 a + ((512 - b) - ((512 - b) - 111)) + 1

theorem lo75_eq (a : ℕ) : lo75 a = min 111 a := by
  unfold lo75
  omega

theorem cnt75_eq (a b : ℕ) : cnt75 a b = min 111 a + min 111 (512 - b) + 1 := by
  unfold cnt75 lo75
  omega

/-- `Y_s = min_{a ≤ i ≤ b} X_{i + t}` at the offset `t = s − lo75 a`. -/
def y75 (Bn L a b s : ℕ) : ℕ :=
  minR (fun q => x75 Bn L (a - lo75 a + s + q)) (b - a + 1)

/-- The lower numerator `m_t` of the share at the offset index `s`, from the profiles. -/
def coefS75 (r last PL PR a b c d s : ℕ) : ℕ :=
  if d + lo75 a < s then 32768
  else 16384 + own75 r last (last + 1) PL PR a b c d (band75 (lo75 a) s) -
    partner75 r last (last + 1) PL PR (lo75 a) a b c d (band75 (lo75 a) s) s

/-- The lower bound `z_t = ⌊2·6997·K_t·m_t / (1000·D)⌋` for `U·Z` at the offset index `s`. -/
def zS75 (r last PL PR a b c d s : ℕ) : ℕ :=
  13994 * ker75 ((s - lo75 a) + (lo75 a - s)) * coefS75 r last PL PR a b c d s / 282240000000

/-- What `gridCheck75` tests for the block `(a, b, c, d)` with the witness `(Bn, L)`. -/
def BlockOK75 (r last PL PR Bn L a b c d : ℕ) : Prop :=
  a ≤ b ∧ b ≤ 512 ∧ c ≤ d ∧ d ≤ 512 ∧ 0 < L ∧ L < 131072 ∧
    need75 Bn L ≤ 50000000 * ∑ s ∈ range (cnt75 a b),
      (y75 Bn L a b s ^ 2 - (y75 Bn L a b s - zS75 r last PL PR a b c d s) ^ 2)

/-! ## Decoding the packed evaluation of a witness -/

theorem massP_eq (Bn : ℕ) : massP Bn = ev 64 (mass75 Bn) 513 := by
  rw [massP, pack64_eq]
  exact ev_congr fun k _ => dig16_eq _ _

theorem dig64_massP (Bn : ℕ) {j : ℕ} (hj : j < 513) : dig64 (massP Bn) j = mass75 Bn j := by
  rw [dig64_eq, massP_eq,
    digit_ev (f := mass75 Bn) (fun k _ => lt_trans (digit_lt 16 Bn (k / 8)) (by norm_num)) hj]

/-- The masses as a sequence that vanishes beyond the node `512`. -/
def massSeq (Bn k : ℕ) : ℕ := if k < 513 then mass75 Bn k else 0

/-- The broad kernel as a sequence: `kerB75 |m − 111|` for `m < 223`, zero beyond. -/
def kerSeq (m : ℕ) : ℕ := if m < 223 then kerB75 ((m - 111) + (111 - m)) else 0

theorem kerB75_le (d : ℕ) : kerB75 d ≤ 52012800 := by
  unfold kerB75
  omega

theorem kerP_eq : kerP = ev 64 kerSeq 223 := by
  rw [← ev_digit kerP_lt]
  exact ev_congr fun k hk => by rw [digit_kerP k hk, kerSeq, if_pos hk]

theorem kerSeq_eq {j k : ℕ} (hk : k ≤ j + 111) :
    kerSeq (j + 111 - k) = kerB75 ((j - k) + (k - j)) := by
  unfold kerSeq
  split_ifs with h
  · congr 1
    omega
  · rw [kerB75_eq_zero (by omega)]

theorem broadP_eq (Bn : ℕ) :
    broadP (massP Bn) = ev 64 (conv (massSeq Bn) kerSeq) 736 := by
  have h1 : massP Bn = ev 64 (massSeq Bn) 513 := by
    rw [massP_eq]
    exact ev_congr fun k hk => by rw [massSeq, if_pos hk]
  show massP Bn * kerP = _
  rw [h1, kerP_eq]
  exact ev_mul_ev 64 (fun k hk => if_neg (by omega)) (fun k hk => if_neg (by omega)) le_rfl

theorem conv_lt (Bn t : ℕ) (ht : t < 736) : conv (massSeq Bn) kerSeq t < 2 ^ 64 := by
  have hf : ∀ k, massSeq Bn k ≤ 2 ^ 16 := fun k => by
    unfold massSeq
    split_ifs
    · exact (digit_lt 16 Bn (k / 8)).le
    · exact Nat.zero_le _
  have hg : ∀ k, kerSeq k ≤ 52012800 := fun k => by
    unfold kerSeq
    split_ifs
    · exact kerB75_le _
    · exact Nat.zero_le _
  calc conv (massSeq Bn) kerSeq t ≤ (t + 1) * (2 ^ 16 * 52012800) := conv_le hf hg t
    _ ≤ 736 * (2 ^ 16 * 52012800) := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ 64 := by norm_num

theorem conv_broad (Bn : ℕ) {j : ℕ} (hj : j < 513) :
    conv (massSeq Bn) kerSeq (j + 111) = broad75 Bn j := by
  rw [conv_eq_sum_range, broad75]
  have h1 : ∑ k ∈ range (j + 111 + 1), massSeq Bn k * kerSeq (j + 111 - k) =
      ∑ k ∈ range 624, massSeq Bn k * kerB75 ((j - k) + (k - j)) := by
    rw [sum_congr rfl fun k hk => by
      rw [kerSeq_eq (by have := mem_range.mp hk; omega)]]
    refine sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · have := mem_range.mp hk
      exact mem_range.mpr (by omega)
    · have := mem_range.not.mp hk
      rw [kerB75_eq_zero (by omega), mul_zero]
  have h2 : ∑ k ∈ range 513, mass75 Bn k * kerB75 ((j - k) + (k - j)) =
      ∑ k ∈ range 624, massSeq Bn k * kerB75 ((j - k) + (k - j)) := by
    rw [sum_congr rfl fun k hk => by
      rw [show mass75 Bn k = massSeq Bn k from (if_pos (mem_range.mp hk)).symm]]
    refine sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · have := mem_range.mp hk
      exact mem_range.mpr (by omega)
    · rw [massSeq, if_neg (mem_range.not.mp hk), zero_mul]
  rw [h1, h2]

/-- The digits of the packed broad potential. -/
theorem dig64_broadP (Bn : ℕ) {j : ℕ} (hj : j < 513) :
    dig64 (broadP (massP Bn)) (j + 111) = broad75 Bn j := by
  rw [dig64_eq, broadP_eq, digit_ev (fun k hk => conv_lt Bn k hk) (by omega), conv_broad Bn hj]

theorem x75_le (Bn L j : ℕ) : x75 Bn L j ≤ L := Nat.sub_le _ _

/-- The digits of the packed `X`. -/
theorem dig32_xP (Bn : ℕ) {L : ℕ} (hL : L < 131072) {j : ℕ} (hj : j < 513) :
    dig32 (xP (broadP (massP Bn)) L) j = x75 Bn L j := by
  have e : xP (broadP (massP Bn)) L = ev 32 (x75 Bn L) 513 := by
    rw [xP, pack32_eq]
    refine ev_congr fun k hk => ?_
    show L - 16 * dig64 (broadP (massP Bn)) (k + 111) / 282240000 = x75 Bn L k
    rw [dig64_broadP Bn hk]
    rfl
  rw [dig32_eq, e,
    digit_ev (fun k _ => lt_of_le_of_lt (x75_le Bn L k) (lt_trans hL (by norm_num))) hj]

/-- The evaluated `need` is `need75`. -/
theorem needP_eq (Bn : ℕ) {L : ℕ} (hL : L < 131072) :
    needP L (massP Bn) (broadP (massP Bn)) (xP (broadP (massP Bn)) L) = need75 Bn L := by
  have h1 : sumR (fun j => Nat.mul (dig64 (massP Bn) j)
      (dig64 (broadP (massP Bn)) (Nat.add j 111))) 513 =
      ∑ j ∈ range 513, mass75 Bn j * broad75 Bn j := by
    rw [sumR_eq]
    refine sum_congr rfl fun j hj => ?_
    show dig64 (massP Bn) j * dig64 (broadP (massP Bn)) (j + 111) = _
    rw [dig64_broadP Bn (mem_range.mp hj), dig64_massP Bn (mem_range.mp hj)]
  have h2 : sumR (fun j => Nat.pow (dig32 (xP (broadP (massP Bn)) L) j) 2) 513 =
      ∑ j ∈ range 513, x75 Bn L j ^ 2 := by
    rw [sumR_eq]
    refine sum_congr rfl fun j hj => ?_
    show dig32 (xP (broadP (massP Bn)) L) j ^ 2 = _
    rw [dig32_xP Bn hL (mem_range.mp hj)]
  unfold needP
  rw [h1, h2]
  rfl

/-- The digits of the packed `Y` of a block. -/
theorem dig32_yP (Bn : ℕ) {L : ℕ} (hL : L < 131072) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 512)
    {s : ℕ} (hs : s < cnt75 a b) :
    dig32 (yP a b (lo75 a) (cnt75 a b) (xP (broadP (massP Bn)) L)) s = y75 Bn L a b s := by
  have e : yP a b (lo75 a) (cnt75 a b) (xP (broadP (massP Bn)) L) =
      ev 32 (y75 Bn L a b) (cnt75 a b) := by
    rw [yP, pack32_eq]
    refine ev_congr fun k hk => ?_
    show minR (fun q => dig32 (xP (broadP (massP Bn)) L) (a - lo75 a + k + q)) (b - a + 1) =
      minR (fun q => x75 Bn L (a - lo75 a + k + q)) (b - a + 1)
    refine minR_congr fun q hq => dig32_xP Bn hL ?_
    unfold cnt75 lo75 at hk
    unfold lo75
    omega
  rw [dig32_eq, e, digit_ev (f := y75 Bn L a b)
    (fun k _ => lt_of_le_of_lt (minR_le_top _ _) (by norm_num)) hs]

/-! ## Decoding the evaluation of a block -/

theorem band75_lt (lo s : ℕ) : band75 lo s < 12 := by
  show 2 * ((1 - (12 - ((s - lo) + (lo - s)))) + (1 - (24 - ((s - lo) + (lo - s)))) +
    (1 - (40 - ((s - lo) + (lo - s)))) + (1 - (56 - ((s - lo) + (lo - s)))) +
    (1 - (80 - ((s - lo) + (lo - s))))) + (1 - (1 - (s - lo))) < 12
  omega

theorem own75_le_top (r last stride PL PR a b c d band : ℕ) :
    own75 r last stride PL PR a b c d band ≤ 4294967295 := by
  unfold own75
  cases Nat.beq r 0
  · simp only [cond_false, forceN_eq]
    refine (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ?_)
    cases Nat.blt a r
    · exact le_rfl
    · simp only [cond_true]
      exact minR_le_top _ _
  · simp only [cond_true]
    exact minR_le_top _ _

theorem dig32_ownP (r last stride PL PR a b c d : ℕ) {band : ℕ} (h : band < 12) :
    dig32 (ownP r last stride PL PR a b c d) band = own75 r last stride PL PR a b c d band := by
  rw [dig32_eq, ownP, pack32_eq,
    digit_ev (f := fun band => own75 r last stride PL PR a b c d band)
      (fun k _ => lt_of_le_of_lt (own75_le_top r last stride PL PR a b c d k) (by norm_num)) h]

/-- The evaluated coefficient is the one of the statement. -/
theorem coef75_eq (r last PL PR a b c d s : ℕ) :
    coef75 r last (last + 1) PL PR (lo75 a) a b c d
        (ownP r last (last + 1) PL PR a b c d) s = coefS75 r last PL PR a b c d s := by
  unfold coef75 coefS75
  by_cases h : d + lo75 a < s
  · have hb : Nat.blt (Nat.add d (lo75 a)) s = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, hb]
    rfl
  · have hb : Nat.blt (Nat.add d (lo75 a)) s = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, hb]
    simp only [cond_false, forceN_eq]
    rw [dig32_ownP _ _ _ _ _ _ _ _ _ (band75_lt _ _)]
    rfl

theorem z75_eq (r last PL PR a b c d s : ℕ) :
    z75 r last (last + 1) PL PR (lo75 a) a b c d
        (ownP r last (last + 1) PL PR a b c d) s = zS75 r last PL PR a b c d s := by
  unfold z75 zS75
  rw [coef75_eq]
  rfl

/-- The nested evaluation of a block, on variables (so that no packed vector is unfolded). -/
theorem force_block {α : Type} (x1 : ℕ) (f2 : ℕ → ℕ) (f3 : ℕ → ℕ → ℕ) (x4 : ℕ)
    (k : ℕ → ℕ → ℕ → ℕ → α) :
    (forceN x1 fun lo => forceN (f2 lo) fun n => forceN (f3 lo n) fun Y =>
      forceN x4 fun O => k lo n Y O) = k x1 (f2 x1) (f3 x1 (f2 x1)) x4 := rfl

/-- The test of a block with the packed `X` of the witness `(Bn, L)` is the inequality of
`BlockOK75`. -/
theorem blockOK75_iff (r last PL PR Bn : ℕ) {L : ℕ} (hL : L < 131072) (need a b c d : ℕ) :
    blockOK75 r last (last + 1) PL PR (xP (broadP (massP Bn)) L) need a b c d = true ↔
      a ≤ b ∧ b ≤ 512 ∧ c ≤ d ∧ d ≤ 512 ∧ need ≤ 50000000 * ∑ s ∈ range (cnt75 a b),
        (y75 Bn L a b s ^ 2 - (y75 Bn L a b s - zS75 r last PL PR a b c d s) ^ 2) := by
  have key : a ≤ b → b ≤ 512 →
      sumR (fun s => save75 (dig32 (yP a b (lo75 a) (cnt75 a b) (xP (broadP (massP Bn)) L)) s)
        (z75 r last (last + 1) PL PR (lo75 a) a b c d
          (ownP r last (last + 1) PL PR a b c d) s)) (cnt75 a b) =
      ∑ s ∈ range (cnt75 a b),
        (y75 Bn L a b s ^ 2 - (y75 Bn L a b s - zS75 r last PL PR a b c d s) ^ 2) := by
    intro hab hb
    rw [sumR_eq]
    refine sum_congr rfl fun s hs => ?_
    rw [dig32_yP Bn hL hab hb (mem_range.mp hs), z75_eq, save75_eq, sq, sq]
  have e : blockOK75 r last (last + 1) PL PR (xP (broadP (massP Bn)) L) need a b c d =
      (Nat.ble a b && (Nat.ble b 512 && (Nat.ble c d && (Nat.ble d 512 &&
        Nat.ble need (Nat.mul 50000000 (sumR (fun s =>
          save75 (dig32 (yP a b (lo75 a) (cnt75 a b) (xP (broadP (massP Bn)) L)) s)
            (z75 r last (last + 1) PL PR (lo75 a) a b c d
              (ownP r last (last + 1) PL PR a b c d) s)) (cnt75 a b))))))) := by
    unfold blockOK75
    exact congrArg (fun z => Nat.ble a b && (Nat.ble b 512 && (Nat.ble c d &&
        (Nat.ble d 512 && z))))
      (force_block (Nat.sub a (Nat.sub a 111))
        (fun lo => Nat.add (Nat.add lo (Nat.sub (Nat.sub 512 b) (Nat.sub (Nat.sub 512 b) 111))) 1)
        (fun lo n => yP a b lo n (xP (broadP (massP Bn)) L))
        (ownP r last (last + 1) PL PR a b c d)
        (fun lo n Y O => Nat.ble need (Nat.mul 50000000 (sumR (fun s =>
          save75 (dig32 Y s) (z75 r last (last + 1) PL PR lo a b c d O s)) n))))
  rw [e]
  have hm : ∀ x : ℕ, Nat.mul 50000000 x = 50000000 * x := fun _ => rfl
  simp only [Bool.and_eq_true, Nat.ble_eq, hm]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by rwa [key h1 h2] at h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by rwa [key h1 h2]⟩

/-! ## The specification of the test -/

/-- The pairs `(X, need)` that `prepared75` passes on. -/
def prepList (ws : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ws.map fun p => (xP (broadP (massP p.1)) p.2, need75 p.1 p.2)

theorem prepList_cons (Bn L : ℕ) (ws : List (ℕ × ℕ)) :
    prepList ((Bn, L) :: ws) = (xP (broadP (massP Bn)) L, need75 Bn L) :: prepList ws := rfl

theorem prepared75_cons (Bn L : ℕ) (ws : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool) :
    prepared75 ((Bn, L) :: ws) k = (Nat.blt 0 L && (Nat.blt L 131072 &&
      forceN (massP Bn) fun MP => forceN (broadP MP) fun BR => forceN (xP BR L) fun X =>
      forceN (needP L MP BR X) fun need =>
        prepared75 ws fun ps => k ((X, need) :: ps))) := rfl

/-- The nested evaluation of a witness, on variables (so that no packed vector is
unfolded). -/
theorem force_prep {α : Type} (x1 : ℕ) (f2 : ℕ → ℕ) (f3 : ℕ → ℕ) (f4 : ℕ → ℕ → ℕ → ℕ)
    (k : ℕ → ℕ → α) :
    (forceN x1 fun a => forceN (f2 a) fun b => forceN (f3 b) fun c => forceN (f4 a b c) fun d =>
      k c d) = k (f3 (f2 x1)) (f4 x1 (f2 x1) (f3 (f2 x1))) := rfl

theorem prepared75_step (Bn L : ℕ) (ws : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool)
    (h : prepared75 ((Bn, L) :: ws) k = true) :
    0 < L ∧ L < 131072 ∧
      prepared75 ws (fun ps => k ((xP (broadP (massP Bn)) L, need75 Bn L) :: ps)) = true := by
  rw [prepared75_cons] at h
  have e := force_prep (α := Bool) (massP Bn) broadP (fun BR => xP BR L)
    (fun MP BR X => needP L MP BR X) (fun X need => prepared75 ws fun ps => k ((X, need) :: ps))
  rw [e] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  have hL := h.2.1
  rw [needP_eq Bn hL] at h
  exact h

theorem prepared75_spec (ws : List (ℕ × ℕ)) : ∀ k : List (ℕ × ℕ) → Bool,
    prepared75 ws k = true →
      (∀ p ∈ ws, 0 < p.2 ∧ p.2 < 131072) ∧ k (prepList ws) = true := by
  induction ws with
  | nil => exact fun k h => ⟨fun _ hp => absurd hp List.not_mem_nil, h⟩
  | cons p ws ih =>
    obtain ⟨Bn, L⟩ := p
    intro k h
    have hs := prepared75_step Bn L ws k h
    have ih' := ih _ hs.2.2
    rw [prepList_cons]
    refine ⟨fun p hp => ?_, ih'.2⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hs.1, hs.2.1⟩
    · exact ih'.1 p hp

theorem nth75_zero (q : ℕ × ℕ) (ps : List (ℕ × ℕ)) : nth75 (q :: ps) 0 = q := rfl

theorem nth75_succ (q : ℕ × ℕ) (ps : List (ℕ × ℕ)) (w : ℕ) :
    nth75 (q :: ps) (w + 1) = nth75 ps w := rfl

theorem nth75_prepList (ws : List (ℕ × ℕ)) : ∀ w : ℕ, w < ws.length →
    ∃ Bn L, (Bn, L) ∈ ws ∧
      nth75 (prepList ws) w = (xP (broadP (massP Bn)) L, need75 Bn L) := by
  induction ws with
  | nil => exact fun w h => absurd h (Nat.not_lt_zero _)
  | cons p ws ih =>
    obtain ⟨Bn, L⟩ := p
    intro w h
    rw [prepList_cons]
    cases w with
    | zero =>
      rw [nth75_zero]
      exact ⟨Bn, L, List.mem_cons_self, rfl⟩
    | succ w =>
      rw [nth75_succ]
      obtain ⟨Bn', L', hq, e⟩ := ih w (Nat.lt_of_succ_lt_succ h)
      exact ⟨Bn', L', List.mem_cons_of_mem _ hq, e⟩

theorem blocksOK75_cons (r last stride PL PR nw : ℕ) (prep : List (ℕ × ℕ)) (a b c d w : ℕ)
    (rest : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    blocksOK75 r last stride PL PR nw prep ((a, b, c, d, w) :: rest) =
      (Nat.blt w nw &&
        ((forceN (nth75 prep w).1 fun X => forceN (nth75 prep w).2 fun need =>
            blockOK75 r last stride PL PR X need a b c d) &&
          blocksOK75 r last stride PL PR nw prep rest)) := rfl

theorem force_two {α : Type} (x1 x2 : ℕ) (k : ℕ → ℕ → α) :
    (forceN x1 fun a => forceN x2 fun b => k a b) = k x1 x2 := rfl

theorem blocksOK75_step (r last stride PL PR nw : ℕ) (prep : List (ℕ × ℕ)) (a b c d w : ℕ)
    (rest : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : blocksOK75 r last stride PL PR nw prep ((a, b, c, d, w) :: rest) = true) :
    w < nw ∧
      blockOK75 r last stride PL PR (nth75 prep w).1 (nth75 prep w).2 a b c d = true ∧
      blocksOK75 r last stride PL PR nw prep rest = true := by
  rw [blocksOK75_cons] at h
  have e := force_two (α := Bool) (nth75 prep w).1 (nth75 prep w).2
    (fun X need => blockOK75 r last stride PL PR X need a b c d)
  rw [e] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  exact h

theorem blocksOK75_spec (r last PL PR : ℕ) (ws : List (ℕ × ℕ))
    (hws : ∀ p ∈ ws, 0 < p.2 ∧ p.2 < 131072) (blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : blocksOK75 r last (last + 1) PL PR ws.length (prepList ws) blocks = true)
    {a b c d w : ℕ} (hm : (a, b, c, d, w) ∈ blocks) :
    ∃ Bn L, (Bn, L) ∈ ws ∧ BlockOK75 r last PL PR Bn L a b c d := by
  induction blocks with
  | nil => exact absurd hm List.not_mem_nil
  | cons blk rest ih =>
    obtain ⟨a', b', c', d', w'⟩ := blk
    have hs := blocksOK75_step _ _ _ _ _ _ _ _ _ _ _ _ _ h
    rcases List.mem_cons.mp hm with e | hm'
    · cases e
      have hb := hs.2.1
      obtain ⟨Bn, L, hp, e⟩ := nth75_prepList ws w hs.1
      have e1 : (nth75 (prepList ws) w).1 = xP (broadP (massP Bn)) L := by rw [e]
      have e2 : (nth75 (prepList ws) w).2 = need75 Bn L := by rw [e]
      rw [e1, e2] at hb
      have hL : 0 < L ∧ L < 131072 := hws (Bn, L) hp
      have h5 := (blockOK75_iff r last PL PR Bn hL.2 (need75 Bn L) a b c d).mp hb
      exact ⟨Bn, L, hp, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, hL.1, hL.2, h5.2.2.2.2⟩
    · exact ih hs.2.2 hm'

/-- **The specification of `gridCheck75`.** If the test passes, every block of the list
satisfies `BlockOK75` with one of the witnesses of the list. -/
theorem gridCheck75_spec {r last PL PR : ℕ} {ws : List (ℕ × ℕ)}
    {blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (h : gridCheck75 r last PL PR ws blocks = true)
    {a b c d w : ℕ} (hm : (a, b, c, d, w) ∈ blocks) :
    ∃ Bn L, (Bn, L) ∈ ws ∧ BlockOK75 r last PL PR Bn L a b c d := by
  have h' : prepared75 ws
      (fun prep => blocksOK75 r last (last + 1) PL PR ws.length prep blocks) = true := h
  obtain ⟨hws, hb⟩ := prepared75_spec ws _ h'
  exact blocksOK75_spec r last PL PR ws hws blocks hb hm

/-- `Y_s` is at most `X` at every node `i + t`, `a ≤ i ≤ b`, of the block. -/
theorem y75_le (Bn L : ℕ) {a b : ℕ} (s : ℕ) {i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    y75 Bn L a b s ≤ x75 Bn L (i - lo75 a + s) := by
  have h := minR_le (fun q => x75 Bn L (a - lo75 a + s + q)) (n := b - a + 1) (k := i - a)
    (by omega)
  have e : a - lo75 a + s + (i - a) = i - lo75 a + s := by
    have := lo75_eq a
    omega
  rw [← e]
  exact h

end ErdosSwarm.Erdos530Gap75
