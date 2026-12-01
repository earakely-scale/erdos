# Sidon sets in Z_n: extending OEIS A260999

Task t-fb3d3ac151. Let a(n) be the largest size of a set S ⊆ Z_n whose unordered sums a+b (a ≤ b, doubling allowed) are pairwise distinct mod n.
Status: **computation**. Nothing here is Lean-checked. The lemmas below are proved on paper, and the table values are proved by exhaustive computation under those lemmas.

## Files

- `zn_sidon.c`: exhaustive search. `./zn_sidon N1 N2 [D]` prints one line per n with `n a(n) [witness] U=… k=K:none(nodes=…)`. Each `none` entry is a completed exhaustive search showing that no Sidon K-set exists. The canonicity test (L4) runs on prefixes of size ≤ D. The default, D = 1, disables it in effect, since the test only starts at size 3. The runs use D = 6, which is fastest; deeper tests cost more per node than they save.
- `zn_sidon_v1.c`: the first version, which produced `run_85.log` (`./zn_sidon_v1 85 127`; its node counts are reproduced exactly). It replaces L4 with the reflection bound **L4'**: T ↦ 1−T is a normalised image (b = 1, u = −1). The third-smallest element of 1−T is n+1−max T, so we may keep whichever of T, 1−T has the smaller third element, and every later element then satisfies x ≤ n+1−x₂. L4' and L4 are different symmetry breakings, so agreement between the two codes on n = 85..127 is an independent recheck.
- `run.sh START STEP END`: calls `zn_sidon n n 6` for each n in the range.
- `small.log`: n = 3..84 (new code, D = 6). `run_85.log`: n = 85..127 from the **first version** of the code. That version broke symmetry with a reflection bound instead of the canonicity test, so it is an independent search. `run_odd.log` and `run_even.log`: n ≥ 85 (new code, D = 6, two parallel streams with a 23-minute limit; a stream stops partway through an n, and that n is then simply absent).
- `verify.py LOG…`: pure Python and independent of the C code. It (1) checks every witness by forming all unordered sums, (2) checks that overlapping logs agree, and (3) recomputes a(n) from scratch for 3 ≤ n ≤ BRUTE_N (default 45). The recomputation uses only the translation normalisation 0 ∈ S and a plain DFS.
- `constructions.py LOG…`: compares the table with the Singer, Bose and Ruzsa sizes at their moduli.

## Lemmas (paper proofs) behind the search

**L1 (sums ⇔ differences).** S is Sidon in the sum sense iff the k(k−1) ordered differences a−b (a ≠ b in S) are pairwise distinct (they are automatically nonzero).
*Proof.* a+b = c+d ⇔ a−c = d−b. Suppose a sum collision has {a,b} ≠ {c,d}. Then a ≠ c (if a = c then b = d), so (a,c) and (d,b) are ordered pairs of distinct elements. They are different pairs, since a = d and c = b would give {a,b} = {c,d}. So a difference repeats. Conversely, a−c = d−b with (a,c) ≠ (d,b) and a ≠ c gives a+b = c+d. If {a,b} = {c,d}, then either a = c (excluded) or a = d and b = c, which makes the pairs (a,c) and (d,b) equal (excluded). ∎
Consequence: k(k−1) ≤ n−1, i.e. a(n) ≤ U(n) := max{k : k(k−1) ≤ n−1}.

**L2 (affine invariance).** For every b ∈ Z_n and unit u, the map x ↦ u(x−b) is a bijection of Z_n that preserves the Sidon property and the size of a set, because it maps a+b=c+d to an equivalent equation. These maps form a group.

**L3 (normalisation).** Z_n has n−φ(n)−1 nonzero non-units. If k(k−1) > n−φ(n)−1, then by L1 every Sidon k-set S has a difference u = a−b that is a unit. The set u⁻¹(S−b) is then a Sidon k-set containing 0 and 1. If k(k−1) ≤ n−φ(n)−1, the program also runs **mode B**: it searches all sets with 0 ∈ S (translation) in which every difference is a non-unit. Every Sidon k-set either has a unit difference (covered by the {0,1} search) or has none (covered by mode B after translation). Mode B is flagged `,B` in the logs.

**L4 (canonical representative).** Call T *normalised* if 0,1 ∈ T. For a Sidon set with a unit difference, let T* be the lexicographically least sorted tuple among all of its normalised images under the maps of L2. This set of images is nonempty and finite. Because the maps form a group, the normalised images of T* are exactly the normalised images of the original set, so T* is ≤lex each of its own normalised images.
The search builds T* in increasing order, so each prefix P consists of the |P| smallest elements of T*. Take a,b ∈ P with u = a−b a unit, and let K be the sorted image u⁻¹(P−b). K is a subset of the full image I = u⁻¹(T*−b), so the i-th smallest element of I is at most K_i. Suppose K <lex P, with first difference at index j. Then I ≤ K holds elementwise up to j, which forces I <lex T* and contradicts the choice of T*. So **pruning a prefix with K <lex P never removes T*** (`notcanon()`; it is applied for prefixes of size ≤ D).

**L5 (forbidden set).** Let S be a prefix with ordered difference set D. A new y keeps S∪{y} Sidon iff y ∉ S+D and 2y ∉ S+S, where S+S includes s+s.
*Proof.* The new differences are ±(y−s). Such a difference can collide with an old one (y ∈ S+D). It can collide with another new difference: y−s = s'−y ⇔ 2y = s+s', or y−s = −(y−s) ⇔ 2y = 2s. Finally y−s = y−s' forces s = s'. ∎
On adding x, the program updates the forbidden set by S'+D' = (S+D) ∪ (x+D) ∪ (S'+N), where N is the set of new differences, and adds every half of x+t for t ∈ S'. The branch bound "number of allowed candidates above the last element ≥ number still needed" is a necessary condition, since candidates are only ever removed.

Together, L1–L5 imply that a `k=K:none` line proves there is no Sidon K-set in Z_n. Each witness is checked independently by verify.py. The program tries k = U(n), U(n)−1, … downward, so each line contains an exhaustive proof for every k above the printed value and a witness for the printed value.

## Results

Proved by exhaustive computation, under lemmas L1–L5, for **3 ≤ n ≤ 155**. Witnesses and exhaustive logs are in the files listed above. Mode B never ran: every `k=K:none` line carries no `,B` flag, so each exhaustive proof is covered by L3's counting argument.

New range (n : a(n)), n = 85..155:

| 85:9 | 86:9 | 87:9 | 88:9 | 89:9 | 90:9 | 91:10 | 92:9 | 93:9 | 94:9 |
| 95:9 | 96:9 | 97:9 | 98:9 | 99:9 | 100:9 | 101:9 | 102:9 | 103:9 | 104:9 |
| 105:9 | 106:9 | 107:10 | 108:10 | 109:10 | 110:10 | 111:10 | 112:10 | 113:10 | 114:10 |
| 115:10 | 116:10 | 117:10 | 118:10 | 119:10 | 120:11 | 121:10 | 122:10 | 123:10 | 124:10 |
| 125:10 | 126:10 | 127:10 | 128:10 | 129:10 | 130:10 | 131:10 | 132:10 | 133:12 | 134:10 |
| 135:11 | 136:11 | 137:11 | 138:11 | 139:11 | 140:11 | 141:11 | 142:11 | 143:11 | 144:11 |
| 145:11 | 146:11 | 147:11 | 148:11 | 149:11 | 150:11 | 151:11 | 152:11 | 153:11 | 154:11 |
| 155:11 |

The values run 9 on 85–90, 10 at 91 (Singer, q = 9), 9 on 92–106, 10 on 107–119, 11 at 120 (Bose, q = 11), 10 on 121–132, 12 at 133 (Singer, q = 11), 10 at 134 (proved: neither 12 nor 11 exists), and 11 on 135–155.

**Checks.**
- `python3 verify.py small.log run_85.log run_odd.log run_even.log` validated all 153 witnesses. It found the two codes in agreement on 85..127, where L4 and L4' are independent symmetry breakings, and pure-Python brute force in agreement for 3 ≤ n ≤ 45. Output: "witnesses ok and logs consistent for 153 values of n / brute force agrees for 3 <= n <= 45".
- `constructions.py` found that the table equals the construction size at every Singer, Bose and Ruzsa modulus in range: Singer at 7, 13, 21, 31, 57, 73, 91, 133; Bose at 3, 8, 15, 24, 48, 63, 80, 120; Ruzsa at 6, 20, 42, 110. **No difference occurs for n ≤ 155.** At Singer moduli this is forced, since a(n) = U(n) there.
- I could not compare with the 84 OEIS terms themselves, because the sandbox has no network. A reviewer should diff `small.log` column 2 against b260999.txt; note that `small.log` starts at n = 3.

**Caveats.** The modular Golomb ruler tables of Buratti–Stinson and Gordon reportedly determine these values up to n = 255, so the terms are new to the OEIS entry, not new mathematics. I have not checked them against those papers. The run time of an exhaustive search for k = 12 grows about 1.2× per step in n (≈ 50–60 s at n = 155 on one core). Continuing to n ≈ 170 is feasible. Beyond that (k = 13, 14, … up to 255) needs stronger pruning, for example incremental canonicity, or orbit enumeration over the multiplier group.

**Rerun.**
~~~sh
gcc -O3 -march=native -o zn_sidon zn_sidon.c
./zn_sidon 3 84 6 > small.log
./run.sh 85 2 155 > run_odd.log; ./run.sh 86 2 155 > run_even.log   # about 23 min each on one core; n=154 and 155 take about 1 min each
gcc -O3 -march=native -o zn_sidon_v1 zn_sidon_v1.c; ./zn_sidon_v1 85 127 > run_85.log
python3 verify.py small.log run_85.log run_odd.log run_even.log
python3 constructions.py small.log run_85.log run_odd.log run_even.log
~~~

