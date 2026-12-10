import ErdosSwarm.Erdos530Gap93.CombinedDecoder
import ErdosSwarm.Erdos530Gap94.PositiveDiff

/-!
# The final bit-plane products of the 93/100 integer cost (G1b′, Erdős #530)

After the five final windows, `CombinedDecoder.integerCost` has the packed potential `broad`,
eight times the packed local row `loc8 = 8 * loc` and the packed charges `c`, all in `n + 1`
lanes of `96` bits, with `one = ones (n + 1)`. It forms

* `short = positiveDiff one (unit * one) (broad + 8 * loc) (2^17 - 1)`, lane by lane the
  truncated deficit `65536 - 8 * loc_j - broad_j`;
* `e = products one c (broad + 5 * one) (2^20 - 1) 19`, the lane products `c_j * (broad_j + 5)`;
* `s = products one short short (2^17 - 1) 17`, the lane squares `short_j ^ 2`;

and returns `(287 * e + 1024 * s) % (2^96 - 1)`. Folding the base-`2^96` digits modulo
`2^96 - 1` adds the lanes, and nothing wraps for `n ≤ 1536`.

* `final_cost_eq`: for `n ≤ 1536` and lanes `c_j ≤ 5 * 65536`, `broad_j ≤ 235840` and
  `loc_j ≤ 2^20 - 1`, that residue is exactly
  `∑ j ≤ n, (287 * c_j * (broad_j + 5) + 1024 * (65536 - 8 * loc_j - broad_j)^2)`
  with truncated subtraction.
* `integerCost_eq`: the same value is what `integerCost` returns once its five-unit guard
  passes, for any table whose final windows produce such a `broad`.

The charges need no lane count: `products` reads `c` only through `one`. The window and lookup
tables are not evaluated here.
-/

namespace ErdosSwarm.Erdos530Gap93.FinalCost

open Finset ErdosSwarm.Erdos530Gap428.Packed ErdosSwarm.Erdos530Gap94.GridCheck
  ErdosSwarm.Erdos530Gap94.GridSound

/-- The packed constant `k * one` has lanes `k` on `[0, n]`. -/
theorem lane_const_ones {n k : ℕ} (hk : k < 2 ^ 96) :
    k * ones (n + 1) < 2 ^ (96 * (n + 1)) ∧
      ∀ j, lane (k * ones (n + 1)) j = if j < n + 1 then k else 0 := by
  obtain ⟨hlt, hl⟩ := lane_mul_const k (ones_lt (n + 1)) fun j _ => by
    rw [lane_ones]; split_ifs; omega
  exact ⟨hlt, fun j => by rw [hl, lane_ones]; split_ifs <;> simp⟩

/-- The packed sum `broad + 8 * loc` and its lanes. -/
theorem lane_window_sum {n broad loc : ℕ} (hb : broad < 2 ^ (96 * (n + 1)))
    (hl : loc < 2 ^ (96 * (n + 1))) (hbl : ∀ j, lane broad j ≤ 235840)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) :
    broad + 8 * loc < 2 ^ (96 * (n + 1)) ∧
      ∀ j, lane (broad + 8 * loc) j = lane broad j + 8 * lane loc j := by
  obtain ⟨h8, h8l⟩ := lane_mul_const 8 hl fun j _ => by have := hll j; omega
  obtain ⟨hlt, hsl⟩ := lane_add hb h8 fun j _ => by
    rw [h8l]; have := hll j; have := hbl j; omega
  exact ⟨hlt, fun j => by rw [hsl, h8l]⟩

/-- The truncated deficit `short`, lane by lane. -/
theorem lane_short {n broad loc : ℕ} (hb : broad < 2 ^ (96 * (n + 1)))
    (hl : loc < 2 ^ (96 * (n + 1))) (hbl : ∀ j, lane broad j ≤ 235840)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) (j : ℕ) :
    lane (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1)) j =
      if j < n + 1 then 65536 - 8 * lane loc j - lane broad j else 0 := by
  obtain ⟨hu, hul⟩ := lane_const_ones (n := n) (k := unit) (by norm_num [unit])
  obtain ⟨hs, hsl⟩ := lane_window_sum hb hl hbl hll
  rw [lane_positiveDiff hu hs
    (fun k hk => by rw [hul, if_pos hk]; norm_num [unit])
    (fun k _ => by rw [hsl]; have := hll k; have := hbl k; omega) (by norm_num)
    (fun k hk => by rw [hul, if_pos hk, hsl]; norm_num [unit]; omega)]
  split_ifs with hj
  · rw [hul, if_pos hj, hsl, unit]; omega
  · rfl

/-- The residue returned by `integerCost`, as an exact sum over the nodes. -/
theorem final_cost_eq {n c broad loc : ℕ} (hn : n ≤ 1536)
    (hb : broad < 2 ^ (96 * (n + 1))) (hl : loc < 2 ^ (96 * (n + 1)))
    (hcl : ∀ j, lane c j ≤ 5 * 65536) (hbl : ∀ j, lane broad j ≤ 235840)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) :
    (287 * products (ones (n + 1)) c (broad + 5 * ones (n + 1)) (2 ^ 20 - 1) 19 +
        1024 * products (ones (n + 1))
          (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1))
          (positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1))
          (2 ^ 17 - 1) 17) % (2 ^ 96 - 1) =
      ∑ j ∈ range (n + 1),
        (287 * lane c j * (lane broad j + 5) + 1024 * (65536 - 8 * lane loc j - lane broad j) ^ 2) := by
  set short := positiveDiff (ones (n + 1)) (unit * ones (n + 1)) (broad + 8 * loc) (2 ^ 17 - 1)
    with hshort
  obtain ⟨h5, h5l⟩ := lane_const_ones (n := n) (k := 5) (by norm_num)
  obtain ⟨hy, hyl⟩ := lane_add hb h5 fun j _ => by
    rw [h5l]; have := hbl j; split_ifs; omega
  have hyl' (j : ℕ) : lane (broad + 5 * ones (n + 1)) j ≤ 235845 := by
    rw [hyl, h5l]; have := hbl j; split_ifs <;> omega
  have hS : Small n 17 short := small_positiveDiff (by norm_num) _ _
  rw [products_ev (by norm_num) (by norm_num) hy
      (fun j => lt_of_le_of_lt (hcl j) (by norm_num))
      (fun j => lt_of_le_of_lt (hyl' j) (by norm_num)),
    products_ev (by norm_num) (by norm_num) hS.1 hS.2 hS.2,
    ← ev_const_mul, ← ev_const_mul, ← ev_add, show (2 : ℕ) ^ 96 - 1 = radix - 1 from rfl,
    ev_mod_radix]
  have hterm : ∀ j ∈ range (n + 1),
      287 * (lane c j * lane (broad + 5 * ones (n + 1)) j) + 1024 * (lane short j * lane short j) =
        287 * lane c j * (lane broad j + 5) +
          1024 * (65536 - 8 * lane loc j - lane broad j) ^ 2 := fun j hj => by
    have hj' := mem_range.mp hj
    rw [hyl, h5l, if_pos hj', hshort, lane_short hb hl hbl hll, if_pos hj']
    ring
  rw [sum_congr rfl hterm]
  refine Nat.mod_eq_of_lt ?_
  calc ∑ j ∈ range (n + 1), (287 * lane c j * (lane broad j + 5) +
        1024 * (65536 - 8 * lane loc j - lane broad j) ^ 2)
      ≤ ∑ j ∈ range (n + 1), (287 * (5 * 65536) * (235840 + 5) + 1024 * 65536 ^ 2) :=
        sum_le_sum fun j _ => by
          have := hcl j; have := hbl j
          gcongr
          omega
    _ = (n + 1) * (287 * (5 * 65536) * (235840 + 5) + 1024 * 65536 ^ 2) := by
        rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 1537 * (287 * (5 * 65536) * (235840 + 5) + 1024 * 65536 ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
    _ < radix - 1 := by norm_num [radix]

open CombinedDecoder in
/-- `integerCost` past its five-unit guard: whatever tables produce the final windows, if their
sum `broad` has `n + 1` lanes, each at most `235840`, the cost is the exact node sum. -/
theorem integerCost_eq {n c loc mask : ℕ} (tb : Tables) (hn : n ≤ 1536)
    (hguard : allGE (ones (n + 1)) (5 * unit * ones (n + 1)) c = true)
    (hb : tb.finalTents.foldl (fun acc t => acc + window mask (ones (n + 1)) c t) 0 <
      2 ^ (96 * (n + 1)))
    (hbl : ∀ j, lane (tb.finalTents.foldl (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j
      ≤ 235840)
    (hl : loc < 2 ^ (96 * (n + 1))) (hcl : ∀ j, lane c j ≤ 5 * 65536)
    (hll : ∀ j, lane loc j ≤ 2 ^ 20 - 1) :
    integerCost tb mask (ones (n + 1)) (8 * loc) c =
      ∑ j ∈ range (n + 1),
        (287 * lane c j * (lane (tb.finalTents.foldl
            (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j + 5) +
          1024 * (65536 - 8 * lane loc j - lane (tb.finalTents.foldl
            (fun acc t => acc + window mask (ones (n + 1)) c t) 0) j) ^ 2) := by
  rw [integerCost, if_pos hguard]
  simp only [ErdosSwarm.Erdos530Gap78.forceN_eq]
  exact final_cost_eq hn hb hl hcl hbl hll

end ErdosSwarm.Erdos530Gap93.FinalCost
