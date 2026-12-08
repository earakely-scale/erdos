# A compact integer certificate for the Erdős #530 endpoint grid

In the plan for \(\ell(N)<(47/50)\sqrt N\) from \(2^{448}\), this certificate covers **all 428,376 pairs in `Erdos530Gap94.BaseRows`**. Each has a nonnegative integer charge vector at scale \(D=65,536\), with a strict margin in the energy and common-shift inequality. At every clipped boundary the vector has the prescribed unit-charge shoulder. The 794,852-byte JSON file includes every block's length, center interval and refinement count. Its SHA-256 is `a2992b0a0010612ed1209387865bfacc1a36022faa6484d6fb9fcc3499beacbb`. G1b still needs to connect the packed Boolean checks to the Lean predicates `IntegerRow` and `Shoulder`. G1c can then assemble `base_rows` from the finite partition. [Plan and predicates](../../../ErdosSwarm/Erdos530Gap94/Plan.lean) · [G1 briefs](../../../ErdosSwarm/Erdos530Gap94/PLAN.md) · [Certificate data](rows.json)

## Coverage and strict margins

Write \(a=i\), \(b=n-i\) with \(a\le b\le1860\) and \(n\ge320\). At each multiple of four the direct blocks partition the consecutive centers from \(\max(0,n-1859)\) through \(\lfloor n/2\rfloor\). This covers exactly the cases with \(b<1860\). For \(b=1860\), a separate singleton for each \(0\le a\le1860\) has the required cut at \(a+930\). The final singleton also has the cut at \(a-930\). The verifier checks the entire partition, the charge and transfer distance at all 373 nodes of every shoulder, and the following totals. [Exact verifier](verify.py)

| Cases | Witnesses | Pairs |
|---|---:|---:|
| Direct blocks with \(b<1860\) | 38,829 | 426,515 |
| Clipped boundary on the stride | 466 | 466 |
| Clipped boundary off the stride | 1,395 | 1,395 |
| **Required finite domain** | **40,690** | **428,376** |
| Additional shorter cut witnesses | 1,161 | |

The starting plan used shorter cuts to leave 152,230 interior stride pairs. Here five left arms (130, 131, 133, 213 and 317) admit a right cut at length 1,100 in place of 1,160. This leaves 152,155 interior pairs. The generator partitions these ranges and the complementary ranges separately. The direct verification covers both, so it also supplies all the large clipped cases without invoking a stretching lemma. The shorter cut catalog remains available in `rays` and `both`. [Earlier cut experiment](../plan-94/measure_grid.py) · [Generator](generate.py)

The verifier clears denominators using the original kernel and computes the exact price at a **common shift** of both endpoint pulses. All 1,201 records whose two correlation supports overlap pass. The table gives the surplus above the required gain \(243/1000\). A block surplus bounds every center in the block.

| Witness | Exact surplus |
|---|---:|
| Least overall, \(n=388,\ i=50,51\) | \(168604152789321114049/1889565436012915832389632000\) |
| Earlier tight block, \(n=356,\ i=40,\ldots,43\) | \(5225526021067809830687/944782718006457916194816000\) |
| Least clipped boundary, \(n=1917,\ i=57\) | \(5145784921840216250131/472391359003228958097408000\) |
| Shorter double cut, \(n=2320,\ i=1160\) | \(647743409734480394761250513/58104137157397161845981184000\) |

At the global minimum the surplus is about \(8.923\times10^{-8}\). At the earlier tight block the decoder takes 32 iterations. Every other record takes at most 16. The verifier also sums the literal formula for each of the 715 shift indices at each of the four centers in this tight block. [Exact verifier](verify.py)

## Reconstructing the charges

The generator takes the leftmost 289 charges and the middle 577 charges of the earlier \((1860,1860)\) witness. These supply the end and center profiles. The right end uses the reflected end profile. For an interval \([u,v]\) of centers with midpoint \(m=\lfloor(u+v)/2\rfloor<192\), one merged left-and-center profile replaces those two profiles. It comes from the earlier witness with arms \((t,1860)\), where \(t=16\lfloor m/16\rfloor\), and contains its first \(t+289\) charges. The 14 stored profiles have 5,390 entries. Start at \(D\) at every node, add the deviation of each supported profile from \(D\), then project onto the nonnegative integers. [Decoder](rows.py) · [Original witnesses](../upper-slope/grid.py)

Let \(K=16\cdot186^2\), write \((Kc)_j=\sum_k \mathrm{kn}(|j-k|)c_k\), and set \(f_j=\max(|j-u|,|j-v|)\). Use the local lower bound

\[
 L_j=160D\,\mathrm{kn}(f_j)
 +\left\lfloor\frac{160D(81-v)_+^2}{82^2}\right\rfloor\mathrm{bn}(f_j).
\]

One iteration adds \(\lfloor(KD-(Kc)_j-L_j+2^{18})/2^{19}\rfloor\) to each charge and projects onto the nonnegative integers. At each requested cut, reset the charges within 372 nodes to \(D\). For the resulting deficit \(d_j=(KD-(Kc)_j-L_j)_+\), increase the charge by \(\lceil d_j\lceil 2^{40}/175026\rceil/2^{40}\rceil\). The kernel diagonal is 175,026, so this increase covers the deficit even before counting increases at other nodes. The independent verifier recomputes the full potential by direct convolution and tests the original cross-multiplied inequality, using the farther endpoint for the positive center terms. [Integer tests in the paper](../upper-slope/NOTES.md) · [Decoder](rows.py) · [Verifier](verify.py)

## Packed arithmetic for Lean

Each base-\(R\) digit, \(R=2^{96}\), holds one node or one shift. Multiplying the charge polynomial by the 371-digit kernel yields all node potentials. To compare two vectors of digits below \(2^{95}\), add a guard bit to each digit of the minuend before subtraction. Every guard survives exactly when every comparison succeeds. Bit selection also multiplies two vectors entry by entry. For the energy, select the 19 charge bits against the potential digits and sum the resulting digits modulo \(R-1\). The total energy is at most \(3721K(4D)^2<2^{67}\), so its residue is its value. These operations use Lean kernel reduction on natural numbers. [Packed checker](Packed.lean)

For the price, let \(B_j=\mathrm{bn}(\mathrm{dist}(j,[u,v]))\), \(P=K\cdot82^2\), and \(H_t=\mathrm{envelope}(n,t-2)\) for \(0\le t\le n+2\). Use brackets for the packed polynomial of a vector. The computed polynomial is

\[
 P[Bc][H]+256D[B^2][H^2],
\]

where the entries of each bracket are multiplied or squared individually. Symmetry \(H_t=H_{n+2-t}\) makes coefficient \(2n+2-s\) the price numerator at the exact shift index \(s\) in `IntegerRow`. The endpoint pulses are disjoint at each individual node for \(n\ge320\). Different nodes can see different endpoints at the same shift, and their contributions meet in the same coefficient.

If \(p_s\) is this coefficient, the independently verified surplus is

\[
 \frac{n}{320}-\frac{\sum_j c_j(Kc)_j}{320 K D^2}
 -\frac{\max_s p_s}{D P^2}-\frac{243}{1000}>0.
\]

At most 168 terms contribute to a coefficient. Using \(B_j\le869\), \(c_j\le4D\) and \(H_t\le82^2\) gives an upper bound of \(168(P\cdot869\cdot4D\cdot82^2+256D\cdot869^2\cdot82^4)<2^{80}\). The comparison budget is below \(2^{84}\). In the decoder each proposal digit fits in 22 bits, the deficit is at most \(KD<2^{36}\), and its dyadic reciprocal product fits in 59 bits. The final charge bound is checked before the energy and shift tests. These digit bounds give the no-carry conditions for the G1b soundness proof. [Packed checker](Packed.lean) · [Finite specification](../../../ErdosSwarm/Erdos530Gap94/Plan.lean)

## Kernel replay and reproduction

Lean 4.33.1 checked all **41,851** records in **17 min 35 s wall time** (1,054.83 s), including 21 process startups on the shared machine. The sum of the Lean profiler's type-checking times was 940.1 s (15 min 40 s). The slowest 2,048-record file took 104.58 s wall time, and peak process memory was 4,889,868 KiB. Each of the 327 closed Boolean theorems passed with `decide +kernel`, `-j1` and warnings treated as errors. Every `#print axioms` listed only `propext`. [Per-file measurements](kernel-times.tsv)

The full data decode to 71,227,697 charge coordinates, including the additional shorter cuts. The single-file version emitted by the benchmark is 595,822 bytes, including all the data, definitions and theorem statements. Each 36-bit record specifies \(n\), the lower center, the block width minus one, the iteration count and the midpoint cut mode. The kernel reconstructs the charges from the profiles for each record. [Emitter](benchmark.py) · [Packed checker](Packed.lean)

Run from the repository root with the pinned Lean toolchain, Python 3.10 or later, and NumPy. In a fresh review checkout, `scripts/check.sh` links the operator's built Lake packages and builds the imported Lean modules. Regeneration reproduces the certificate byte for byte. The commands also check the mathematical inequalities, inspect one case and replay every Boolean theorem in batches of at most 2,048 records per Lean file.

```sh
scripts/check.sh
rowdir=experiments/erdos530/grid-certificate-94
scratch=$(mktemp -d)
python3 -B "$rowdir/generate.py" --output "$scratch/rows.json"
cmp "$rowdir/rows.json" "$scratch/rows.json"
python3 -B "$rowdir/verify.py" --data "$scratch/rows.json"
python3 -B "$rowdir/verify.py" --case 1917 57 --output "$scratch/off-stride.json"
python3 -B "$rowdir/benchmark.py" "$scratch/replay" --per-file 2048
for file in "$scratch"/replay/Rows*.lean; do
  lake env lean -j1 -DwarningAsError=true "$file" || exit 1
done
```

For an elementwise cross-check, the following fixture compares every reconstructed charge, every potential, the energy and every packed price coefficient against Python integers. It passed for \((n,i)=(356,40),(388,50),(1917,57),(3720,1860)\), covering the two tight blocks, an off-stride right cut, and the two cuts on the longest row. [Comparison fixture](Compare.lean.in)

```sh
python3 -B "$rowdir/benchmark.py" "$scratch/Compare.lean" --compare 356 40
lake env lean -j1 -DwarningAsError=true "$scratch/Compare.lean"
```

The upper-bound background is Phal and Gemini's random-host result. The local lower-bound sources include Bailleul–Riblet, the October 2026 sidon-palomar report (the earliest \(2/(3\sqrt3)\) proof found in the archive), and Park. Literature checking for this computation was limited to the supplied offline archive. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
