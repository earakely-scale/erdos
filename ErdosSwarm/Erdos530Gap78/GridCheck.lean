import ErdosSwarm.Erdos530Gap428.Packed

/-!
# A kernel-evaluable test for one centre interval of the 77/78 grid certificate (brief A3b-1)

`experiments/erdos530/grid-certificate-78/row.json` certifies the `R = 32` grid inequality of
the 77/78 cover with box witnesses (its `NOTES.md`, inequalities (1)–(3)). One entry of
`row.json` is a centre interval `[first, last]`, a few witnesses (111 box heights and a level)
and, for each orientation, a list of pairs `[end, witness]` that cuts the inward peak
distances `0, …, 217` into consecutive blocks. `gridCheck78 first last ws left right` is
`verify.py`'s test of such an entry on natural numbers:

* a witness is a pair `(H, L)`: the heights are the 16-bit digits of `H`, the level is
  `L / 6144000`;
* `left` and `right` are the lists of pairs `(end, witness index)`.

For every block it tests inequality (3) of the note in the form
`20000000 · ∑ₛ (Yₛ − zₛ)₊² < budget`, where the budget of a witness collects the terms that
do not depend on the peak (`budget78`). The node scores are floored to multiples of `2⁻²⁴`
(`z78`). All arithmetic is on binary numbers: vectors are packed with 32-bit digits
(`Erdos530Gap428.Packed`), each intermediate value is evaluated once (`forceN`), and sums are
bare recursor loops, so `decide +kernel` evaluates an entry in a second or two.

The definitions `boxSum78`, `x78`, `y78`, `z78`, `budget78` are the mathematical content;
`gridCheck78` evaluates them through packed numbers. The last section decodes that
evaluation for one witness and one orientation (`budgetP_eq`, `blockOK78_iff`,
`peaksOK78_spec`); reading the witness list of an entry (`prepared78`) and the passage to
inequality (3) for real mass vectors are the bridge, brief A3b-2.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap428.Packed

/-! ## Loops for the kernel

The kernel evaluates closed natural-number terms on binary representations, but it shares no
work between copies of a term and pays for every unfolding. So the loops below are bare
recursors, a value used twice is evaluated first (`forceN`), and the innermost functions call
`Nat.add`, `Nat.mul`, … directly instead of the notation. -/

/-- Evaluate `x`, then pass its value on: the recursor fires once the kernel has the numeral
of `x + 1`, and hands the numeral of `x` to `k`. -/
def forceN {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k m) (Nat.add x 1)

theorem forceN_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceN x k = k x := rfl

/-- `f 0 + … + f (n - 1)`. -/
def sumR (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add (f k) ih) n

theorem sumR_eq (f : ℕ → ℕ) (n : ℕ) : sumR f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact Nat.add_comm (f n) (sumR f n)

/-- The least of `2³² − 1, f 0, …, f (n - 1)` (`a - (a - b)` is `min a b`). -/
def minR (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 4294967295
    (fun k ih => forceN ih fun a => Nat.sub a (Nat.sub a (f k))) n

theorem minR_succ (f : ℕ → ℕ) (n : ℕ) :
    minR f (n + 1) = minR f n - (minR f n - f n) := rfl

theorem minR_le_top (f : ℕ → ℕ) (n : ℕ) : minR f n ≤ 4294967295 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [minR_succ]; omega

theorem minR_le (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) : minR f n ≤ f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [minR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · have := ih h
      omega
    · omega

/-- The 16-bit digit of `x` at index `j`, by a shift and a mask. -/
def dig16 (x j : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 16 j)) 65535

/-- The 32-bit digit of `x` at index `j`, by a shift and a mask. -/
def dig32 (x j : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 32 j)) 4294967295

theorem dig16_eq (x j : ℕ) : dig16 x j = digit 16 x j := by
  show (x >>> (16 * j)) &&& (2 ^ 16 - 1) = _
  rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem dig32_eq (x j : ℕ) : dig32 x j = digit 32 x j := by
  show (x >>> (32 * j)) &&& (2 ^ 32 - 1) = _
  rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- The packing of `f 0, …, f (n - 1)` into 32-bit digits. -/
def pack32 (f : ℕ → ℕ) (n : ℕ) : ℕ := sumR (fun k => Nat.shiftLeft (f k) (Nat.mul 32 k)) n

theorem pack32_eq (f : ℕ → ℕ) (n : ℕ) : pack32 f n = ev 32 f n := by
  rw [pack32, sumR_eq, ev]
  refine sum_congr rfl fun k _ => ?_
  show f k <<< (32 * k) = _
  rw [Nat.shiftLeft_eq]

/-! ## The integer data of the row -/

/-- The profile heights in thousandths (`Erdos530Gap78.profileHeights`). -/
def heights78 (q : ℕ) : ℕ :=
  match q with
  | 0 => 1000 | 1 => 650 | 2 => 463 | 3 => 330 | 4 => 228
  | 5 => 146 | 6 => 77 | 7 => 16 | _ => 0

/-- `12000·profile(m/24)`. -/
def node78 (m : ℕ) : ℕ :=
  heights78 (m / 12) * (12 - m % 12) + heights78 (m / 12 + 1) * (m % 12)

/-- The values `node78 (r - 2)`, `r < 100`, in 16-bit digits. -/
def envTable : ℕ :=
  0x100020003000400050006000700080009000a000b000c000fd013a017701b401f1022e026b02a802e50322035f039c03e10426046b04b004f5053a057f05c40609064e069306d8072a077c07ce0820087208c40916096809ba0a0c0a5e0ab00b160b7c0be20c480cae0d140d7a0de00e460eac0f120f780ffd10821107118c12111296131b13a0142514aa152f15b4166f172a17e518a0195b1a161ad11b8c1c471d021dbd1e781fd62134229223f0254e26ac280a29682ac62c242d822ee02ee02ee0

/-- `12000·e_r`, the left profile at `max(0, r − 2)/24`, read from `envTable`. -/
def env78 (r : ℕ) : ℕ := dig16 envTable r

theorem heights78_eq_zero {q : ℕ} (hq : 8 ≤ q) : heights78 q = 0 := by
  unfold heights78
  split <;> omega

theorem node78_eq_zero {m : ℕ} (hm : 96 ≤ m) : node78 m = 0 := by
  unfold node78
  rw [heights78_eq_zero (by omega), heights78_eq_zero (by omega)]
  simp

theorem env78_eq (r : ℕ) : env78 r = node78 (r - 2) := by
  rcases Nat.lt_or_ge r 100 with h | h
  · have key : ∀ r < 100, env78 r = node78 (r - 2) := by decide +kernel
    exact key r h
  · rw [node78_eq_zero (by omega), env78, dig16_eq]
    exact digit_eq_zero (n := 100) (show envTable < 2 ^ (16 * 100) by decide +kernel) h

/-- `6000·W(d/24)` at the grid distance `d`: the tent `7·(120 − d)₊` and the spike at `0`. -/
def ker78 (d : ℕ) : ℕ := Nat.add (Nat.mul 7 (Nat.sub 120 d)) (Nat.mul 43200 (Nat.sub 1 d))

theorem ker78_eq (d : ℕ) : ker78 d = 7 * (120 - d) + 43200 * (1 - d) := rfl

/-- The coefficient `c` of a block of peaks, `24000` times the bracket of `nodeScore`, at the
offset index `s` (offset `t = s − lo`): centre interval with `f = 12000·min fLow`, inward peak
distances `p ∈ [l, h]`. If every image is exterior (`h + σt < 0`) it is `24000`; otherwise it
is `12000 + f − 12000·e(max(0, l + σt))`. -/
def coef78 (lo f l h : ℕ) (right : Bool) (s : ℕ) : ℕ :=
  match right with
  | true => bif Nat.blt (Nat.add h s) lo then 24000
      else Nat.sub (Nat.add 12000 f) (env78 (Nat.sub (Nat.add l s) lo))
  | false => bif Nat.blt (Nat.add h lo) s then 24000
      else Nat.sub (Nat.add 12000 f) (env78 (Nat.sub (Nat.add l lo) s))

theorem coef78_true (lo f l h s : ℕ) : coef78 lo f l h true s =
    if h + s < lo then 24000 else 12000 + f - node78 (l + s - lo - 2) := by
  rw [← env78_eq]
  by_cases hc : h + s < lo
  · rw [if_pos hc]
    have : Nat.blt (Nat.add h s) lo = true := by rw [Nat.blt_eq]; exact hc
    simp only [coef78, this, cond_true]
  · rw [if_neg hc]
    have : Nat.blt (Nat.add h s) lo = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact hc
    simp only [coef78, this, cond_false]
    rfl

theorem coef78_false (lo f l h s : ℕ) : coef78 lo f l h false s =
    if h + lo < s then 24000 else 12000 + f - node78 (l + lo - s - 2) := by
  rw [← env78_eq]
  by_cases hc : h + lo < s
  · rw [if_pos hc]
    have : Nat.blt (Nat.add h lo) s = true := by rw [Nat.blt_eq]; exact hc
    simp only [coef78, this, cond_true]
  · rw [if_neg hc]
    have : Nat.blt (Nat.add h lo) s = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact hc
    simp only [coef78, this, cond_false]
    rfl

/-- The lower bound `z` for `6144000·Z` at the offset index `s`: the node score
`(7999/1000)·(K/6000)·(c/24000)` floored to a multiple of `2⁻²⁴`, times `6144000`, floored
(`134200950784 = 7999·2²⁴`, `144000000000 = 1000·6000·24000`). -/
def z78 (lo f l h : ℕ) (right : Bool) (s : ℕ) : ℕ :=
  Nat.div (Nat.mul 6144000 (Nat.div (Nat.mul (Nat.mul 134200950784
    (ker78 (Nat.add (Nat.sub s lo) (Nat.sub lo s)))) (coef78 lo f l h right s)) 144000000000))
    16777216

theorem z78_eq (lo f l h : ℕ) (right : Bool) (s : ℕ) : z78 lo f l h right s =
    6144000 * (7999 * 2 ^ 24 * ker78 ((s - lo) + (lo - s)) * coef78 lo f l h right s /
      (1000 * 6000 * 24000)) / 2 ^ 24 := rfl

/-- The sum of the 15 heights `H_q, …, H_{q+14}` (`H_v = digit 16 H v`). -/
def knot78 (H q : ℕ) : ℕ := ∑ v ∈ range 15, digit 16 H (q + v)

/-- The box sum `∑_{k = j}^{j + 119} H_{⌊k/8⌋}`, written with the 15-term sums. -/
def boxSum78 (H j : ℕ) : ℕ := (8 - j % 8) * knot78 H (j / 8) + j % 8 * knot78 H (j / 8 + 1)

/-- `X_j = (L − 7·boxSum_j)₊`. -/
def x78 (H L j : ℕ) : ℕ := L - 7 * boxSum78 H j

/-- `Y_s`, a lower bound for `X_{i + t}` at every centre `i ∈ [first, last]` (`t = s − lo`). -/
def y78 (first last lo H L s : ℕ) : ℕ :=
  minR (fun q => x78 H L (first - lo + s + q)) (last - first + 1)

/-- The part of inequality (3) that does not depend on the peak, for a witness `(H, L)` and
`n` offsets: `200·(2·3099999·43200·1024·L + 10⁵·∑ Y²) − 6403·D − 200·10⁵·(7·43200·E + ∑ X²)`
with `E = 8·∑ H²` and `D = 10⁵·6000·43200·1024²` (truncated subtraction). -/
def budget78 (first last lo n H L : ℕ) : ℕ :=
  400 * 3099999 * 43200 * 1024 * L + 20000000 * ∑ s ∈ range n, y78 first last lo H L s ^ 2 -
    (6403 * (100000 * 6000 * 43200 * 1024 ^ 2) +
      20000000 * (7 * 43200 * (8 * ∑ v ∈ range 111, digit 16 H v ^ 2) +
        ∑ j ∈ range 769, x78 H L j ^ 2))

/-! ## The test -/

/-- The test of one block: `200·10⁵·∑ₛ (Yₛ − zₛ)₊² < budget`, with `Y` packed in 32-bit
digits. -/
def blockOK78 (Y bud lo n f l h : ℕ) (right : Bool) : Bool :=
  Nat.blt (Nat.mul 20000000
    (sumR (fun s => Nat.pow (Nat.sub (dig32 Y s) (z78 lo f l h right s)) 2) n)) bud

/-- The entry `i` of a list of pairs (`(0, 0)` beyond its end). -/
def nth78 : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | p :: _, 0 => p
  | _ :: ps, i + 1 => nth78 ps i

/-- The blocks of one orientation: they are consecutive from `start`, end at `217`, and each
passes `blockOK78` with the packed `Y` and the budget of its witness. -/
def peaksOK78 (prep : List (ℕ × ℕ)) (lo n f : ℕ) (right : Bool) :
    List (ℕ × ℕ) → ℕ → Bool
  | [], start => Nat.beq start 218
  | (e, idx) :: rest, start =>
    Nat.ble start e && (Nat.ble e 217 &&
      ((forceN (nth78 prep idx).1 fun Y => forceN (nth78 prep idx).2 fun bud =>
          blockOK78 Y bud lo n f start e right) &&
        forceN (e + 1) fun start => peaksOK78 prep lo n f right rest start))

/-- The packed 15-term sums of the heights, 98 digits of 32 bits. -/
def knotsP (H : ℕ) : ℕ := pack32 (fun q => sumR (fun v => dig16 H (q + v)) 15) 98

/-- The packed `X`, 769 digits of 32 bits, from the packed 15-term sums. -/
def xP (KN L : ℕ) : ℕ :=
  pack32 (fun j => L - 7 * ((8 - j % 8) * dig32 KN (j / 8) + j % 8 * dig32 KN (j / 8 + 1))) 769

/-- The packed `Y`, `n` digits of 32 bits, from the packed `X`. -/
def yP (first last lo n X : ℕ) : ℕ :=
  pack32 (fun s => minR (fun q => dig32 X (first - lo + s + q)) (last - first + 1)) n

/-- The budget from the packed vectors. -/
def budgetP (n H L X Y : ℕ) : ℕ :=
  400 * 3099999 * 43200 * 1024 * L + 20000000 * sumR (fun s => dig32 Y s ^ 2) n -
    (6403 * (100000 * 6000 * 43200 * 1024 ^ 2) +
      20000000 * (7 * 43200 * (8 * sumR (fun v => dig16 H v ^ 2) 111) +
        sumR (fun j => dig32 X j ^ 2) 769))

/-- Evaluate the packed `Y` and the budget of every witness, test `0 < L < 2·6144000`, and
pass the list of pairs `(Y, budget)` on. -/
def prepared78 (first last lo n : ℕ) :
    List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], k => k []
  | (H, L) :: ws, k =>
    Nat.blt 0 L && (Nat.blt L 12288000 &&
      forceN H fun H => forceN (knotsP H) fun KN => forceN (xP KN L) fun X =>
      forceN (yP first last lo n X) fun Y => forceN (budgetP n H L X Y) fun bud =>
        prepared78 first last lo n ws fun ps => k ((Y, bud) :: ps))

/-- The test of one centre interval `[first, last]` of `row.json` with its witnesses `ws`
(pairs of packed heights and level) and its blocks `left`, `right` (pairs of the last inward
peak distance of the block and the index of its witness). The offsets are `t = s − lo` for
`s < n`, that is `[-119, 119] ∩ [-first, 768 − last]`, and `f = 12000·profile((last + 1)/24)`
is `12000` times the least `fLow` on the interval. -/
def gridCheck78 (first last : ℕ) (ws left right : List (ℕ × ℕ)) : Bool :=
  Nat.ble first last && (Nat.ble last 384 &&
    forceN (first - (first - 119)) fun lo =>
    forceN (lo + ((768 - last) - ((768 - last) - 119)) + 1) fun n =>
    forceN (node78 (last + 1)) fun f =>
      prepared78 first last lo n ws fun prep =>
        peaksOK78 prep lo n f false left 0 && peaksOK78 prep lo n f true right 0)

/-! ## Decoding the packed evaluation

The steps from a successful test to the inequality on `y78`, `z78`, `budget78`: the packed
vectors have the stated digits (`dig32_knotsP`, `dig32_xP`, `dig32_yP`), so the evaluated
budget is `budget78` (`budgetP_eq`) and a block's test is the inequality (`blockOK78_iff`);
the blocks of an orientation cover `0, …, 217` (`peaksOK78_spec`). -/

/-- The number of offsets left of the centre, `min 119 first`. -/
def lo78 (first : ℕ) : ℕ := first - (first - 119)

/-- The number of offsets, `min 119 first + min 119 (768 − last) + 1`. -/
def cnt78 (first last : ℕ) : ℕ := lo78 first + ((768 - last) - ((768 - last) - 119)) + 1

theorem lo78_eq (first : ℕ) : lo78 first = min 119 first := by
  unfold lo78
  omega

theorem cnt78_eq (first last : ℕ) :
    cnt78 first last = min 119 first + min 119 (768 - last) + 1 := by
  unfold cnt78 lo78
  omega

theorem minR_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, f k = g k) : minR f n = minR g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [minR_succ, minR_succ, ih fun k hk => h k (by omega), h n (by omega)]

/-- `Y_s ≤ X_{i + t}` for every centre `i` of the interval (`t = s − lo`). -/
theorem y78_le {first last lo i : ℕ} (hlo : lo ≤ first) (hi : first ≤ i) (hil : i ≤ last)
    (H L s : ℕ) : y78 first last lo H L s ≤ x78 H L (i - lo + s) := by
  have e : first - lo + s + (i - first) = i - lo + s := by omega
  calc y78 first last lo H L s ≤ x78 H L (first - lo + s + (i - first)) :=
        minR_le (fun q => x78 H L (first - lo + s + q)) (n := last - first + 1)
          (k := i - first) (by omega)
    _ = x78 H L (i - lo + s) := by rw [e]

theorem knot78_lt (H q : ℕ) : knot78 H q < 2 ^ 32 := by
  unfold knot78
  calc ∑ v ∈ range 15, digit 16 H (q + v) ≤ ∑ v ∈ range 15, 2 ^ 16 :=
        sum_le_sum fun v _ => (digit_lt 16 H _).le
    _ < 2 ^ 32 := by rw [sum_const, card_range]; norm_num

theorem x78_le (H L j : ℕ) : x78 H L j ≤ L := Nat.sub_le _ _

theorem dig32_knotsP (H : ℕ) {q : ℕ} (hq : q < 98) : dig32 (knotsP H) q = knot78 H q := by
  have e : knotsP H = ev 32 (knot78 H) 98 := by
    rw [knotsP, pack32_eq]
    refine ev_congr fun k _ => ?_
    show sumR (fun v => dig16 H (k + v)) 15 = knot78 H k
    rw [sumR_eq, knot78]
    exact sum_congr rfl fun v _ => dig16_eq _ _
  rw [dig32_eq, e, digit_ev (fun k _ => knot78_lt H k) hq]

theorem dig32_xP (H : ℕ) {L : ℕ} (hL : L < 12288000) {j : ℕ} (hj : j < 769) :
    dig32 (xP (knotsP H) L) j = x78 H L j := by
  have e : xP (knotsP H) L = ev 32 (x78 H L) 769 := by
    rw [xP, pack32_eq]
    refine ev_congr fun k hk => ?_
    show L - 7 * ((8 - k % 8) * dig32 (knotsP H) (k / 8) +
      k % 8 * dig32 (knotsP H) (k / 8 + 1)) = x78 H L k
    rw [dig32_knotsP H (show k / 8 < 98 by omega),
      dig32_knotsP H (show k / 8 + 1 < 98 by omega)]
    rfl
  rw [dig32_eq, e,
    digit_ev (fun k _ => lt_of_le_of_lt (x78_le H L k) (lt_trans hL (by norm_num))) hj]

theorem dig32_yP {first last : ℕ} (hfl : first ≤ last) (hl : last ≤ 384) (H : ℕ) {L : ℕ}
    (hL : L < 12288000) {s : ℕ} (hs : s < cnt78 first last) :
    dig32 (yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L)) s =
      y78 first last (lo78 first) H L s := by
  have e : yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L) =
      ev 32 (y78 first last (lo78 first) H L) (cnt78 first last) := by
    rw [yP, pack32_eq]
    refine ev_congr fun k hk => ?_
    show minR (fun q => dig32 (xP (knotsP H) L) (first - lo78 first + k + q))
        (last - first + 1) =
      minR (fun q => x78 H L (first - lo78 first + k + q)) (last - first + 1)
    refine minR_congr fun q hq => dig32_xP H hL ?_
    unfold cnt78 lo78 at hk
    unfold lo78
    omega
  have hlt : ∀ k < cnt78 first last, y78 first last (lo78 first) H L k < 2 ^ 32 :=
    fun k _ => lt_of_le_of_lt (minR_le_top _ _) (by norm_num)
  rw [dig32_eq, e, digit_ev hlt hs]

theorem budgetP_eq {first last : ℕ} (hfl : first ≤ last) (hl : last ≤ 384) (H : ℕ) {L : ℕ}
    (hL : L < 12288000) :
    budgetP (cnt78 first last) H L (xP (knotsP H) L)
        (yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L)) =
      budget78 first last (lo78 first) (cnt78 first last) H L := by
  have h1 : ∑ s ∈ range (cnt78 first last),
      dig32 (yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L)) s ^ 2 =
      ∑ s ∈ range (cnt78 first last), y78 first last (lo78 first) H L s ^ 2 :=
    sum_congr rfl fun s hs => by rw [dig32_yP hfl hl H hL (mem_range.mp hs)]
  have h2 : ∑ v ∈ range 111, dig16 H v ^ 2 = ∑ v ∈ range 111, digit 16 H v ^ 2 :=
    sum_congr rfl fun v _ => by rw [dig16_eq]
  have h3 : ∑ j ∈ range 769, dig32 (xP (knotsP H) L) j ^ 2 =
      ∑ j ∈ range 769, x78 H L j ^ 2 :=
    sum_congr rfl fun j hj => by rw [dig32_xP H hL (mem_range.mp hj)]
  rw [budgetP, sumR_eq, sumR_eq, sumR_eq, h1, h2, h3]
  rfl

theorem blockOK78_iff {first last : ℕ} (hfl : first ≤ last) (hl : last ≤ 384) (H : ℕ) {L : ℕ}
    (hL : L < 12288000) (bud f l h : ℕ) (right : Bool) :
    blockOK78 (yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L)) bud
        (lo78 first) (cnt78 first last) f l h right = true ↔
      20000000 * ∑ s ∈ range (cnt78 first last),
        (y78 first last (lo78 first) H L s - z78 (lo78 first) f l h right s) ^ 2 < bud := by
  have h1 : sumR (fun s => Nat.pow (Nat.sub
      (dig32 (yP first last (lo78 first) (cnt78 first last) (xP (knotsP H) L)) s)
      (z78 (lo78 first) f l h right s)) 2) (cnt78 first last) =
      ∑ s ∈ range (cnt78 first last),
        (y78 first last (lo78 first) H L s - z78 (lo78 first) f l h right s) ^ 2 := by
    rw [sumR_eq]
    exact sum_congr rfl fun s hs =>
      congrArg (fun y => (y - z78 (lo78 first) f l h right s) ^ 2)
        (dig32_yP hfl hl H hL (mem_range.mp hs))
  unfold blockOK78
  rw [h1]
  exact Iff.of_eq Nat.blt_eq

theorem nth78_mem (l : List (ℕ × ℕ)) (i : ℕ) : nth78 l i = (0, 0) ∨ nth78 l i ∈ l := by
  induction l generalizing i with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    cases i with
    | zero => exact Or.inr List.mem_cons_self
    | succ i =>
      rcases ih i with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The blocks of one orientation cover every inward peak distance from `start` to `217`. -/
theorem peaksOK78_spec (prep : List (ℕ × ℕ)) (lo n f : ℕ) (right : Bool) :
    ∀ (blocks : List (ℕ × ℕ)) (start : ℕ),
      peaksOK78 prep lo n f right blocks start = true →
      ∀ p, start ≤ p → p ≤ 217 → ∃ l e idx, l ≤ p ∧ p ≤ e ∧ e ≤ 217 ∧
        blockOK78 (nth78 prep idx).1 (nth78 prep idx).2 lo n f l e right = true := by
  intro blocks
  induction blocks with
  | nil =>
    intro start h p hp hp'
    have : start = 218 := Nat.eq_of_beq_eq_true h
    omega
  | cons b rest ih =>
    obtain ⟨e, idx⟩ := b
    intro start h p hp hp'
    simp only [peaksOK78, forceN_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h2' : e ≤ 217 := Nat.le_of_ble_eq_true h2
    rcases Nat.lt_or_ge e p with hlt | hge
    · exact ih (e + 1) h4 p hlt hp'
    · exact ⟨start, e, idx, hp, hge, h2', h3⟩

end ErdosSwarm.Erdos530Gap78
