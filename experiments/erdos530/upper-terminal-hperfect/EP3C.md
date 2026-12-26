# EP3C — a paper proof of EP3's certificate $w\cdot x>\alpha_w$ for every type (Erdős #530, BOUND P9c, t-4043da80f3)

Follow-up to [EP3.md](EP3.md) §1 and §3 "Lifting", item 2. [Script](ep3c.py) · [Log](ep3c.log) · [Log, lengths ≤ 9](ep3c_l9.log)

**Question.** EP3 §1 builds a point $x\in H(G)$ (value $1/3$ off a heavy set $Z$, $2/3$ on $Z$) for every triangle-free odd-$K_4$ subdivision $G$, except the C4 type in which both matching paths have length 1. $w$ is the sum of the rows tight at $x$. EP3 proves $w\cdot x>\alpha_w$ on paper only for the all-odd type. For the star and C4 types it relies on per-member exact computation, or on the Barahona–Mahjoub / Gerards–Shepherd theorem, which it recalls without deriving.

**Answer.**
- **[paper proof]** $\alpha_w=w\cdot x-1$ for **every** triangle-free odd-$K_4$ subdivision of all three types (all-odd, star, C4) and every path-length vector, the C4 exception aside. One argument covers all three types (§2), and it contains EP3's all-odd argument as a special case. So every such $G$ is not h-perfect, with no appeal to Barahona–Mahjoub / Gerards–Shepherd.
- **[exact computation]** `ep3c.py` asserts the hypothesis of the lemma, $w\cdot x>\alpha_w$ via `cover.alpha_dp`, and a gap of exactly 1, on every type and every length vector with all six lengths $\le7$. That is 14,310 graphs plus 243 C4 exceptions. A second log does the same for lengths $\le9$: 65,328 graphs plus 768 exceptions.
- **Consequence for EP3 §4:** EP3 §3's "Lifting" item 2 is now a paper proof. EP2 §5 item 1 (the induced embedding for every odd $k$) is closed on paper by [EP4.md](EP4.md) §2 and §4. Together they give EP3 §4's all-odd-$k$ claim, $\nu_{\rm nhp}=1$ and $\tau_{\rm nhp}\ge(k-1)/2$ at $\Delta=4$, $B=13k$, for the two-pair hosts, as a **[paper proof]** (§4).

Lean: [Erdos530OddK4Cert.lean](../../../ErdosSwarm/Erdos530OddK4Cert.lean) checks the certificate ($w(S)<w\cdot x$ for every stable $S$, with all edge and face rows holding at $x$) for all path lengths $\ge2$. [Erdos530OddK4NotHPerfect.lean](../../../ErdosSwarm/Erdos530OddK4NotHPerfect.lean) checks that $x$ satisfies the row of every odd cycle and every clique, without classifying the odd cycles, so these subdivisions, and all graphs containing one as an induced subgraph, are not h-perfect. Paths of length 1, that the faces are the only odd cycles, and the link from `HasOddK4` to an induced subdivision stay on paper.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. Setup and notation (from EP3 §1)

$G$ is a triangle-free subdivision of $K_4$ with branch vertices $a,b,c,d$. $P_{uv}$ is the path joining $u$ and $v$, and $\ell_{uv}$ is its length. All four faces $F_{uvt}=P_{uv}\cup P_{vt}\cup P_{ut}$ are odd. $H(G)$ has the edge rows and the four face rows (EP3 §1).

$Z=B\cup(\text{greedy interiors})$, where $B=\emptyset$ for all-odd, $B=\{a\}$ for star at $a$ (the three even paths are those at $a$), and $B=\{a,d\}$ for C4 with odd matching $\{ad,bc\}$ and $\ell_{ad}\ge3$. If $\ell_{ad}=1$ and $\ell_{bc}\ge3$, rename the matching paths. If both have length 1 we are in the exception. The greedy fill is `ep3.heavy_set`. On $P_{uv}$ with $e=|B\cap\{u,v\}|$ heavy ends, it takes every second interior vertex, starting next to $u$ (or one step later if $u$ is heavy) and stopping before a heavy $v$. That gives $\lceil(\ell-1-e)/2\rceil$ interior heavies, as in EP3 §1. EP3 §1 proves [paper proof] that $Z$ is stable and that all four face rows are tight at $x$.

Call an edge **tight** if exactly one end is in $Z$ ($x_u+x_v=1$), and **light** if neither end is ($x_u+x_v=2/3$). These are the only two kinds, since $Z$ is stable. $w$ is the sum of the tight edge rows and the four face rows. Each of those rows is tight at $x$, so $w\cdot x=\sum_{\text{tight rows } r}\mathrm{rhs}_r$, an integer.

## 2. The proof [paper proof]

**Lemma 1 (one light edge per path).** Every one of the six paths contains exactly one light edge.

*Proof.* A heavy interior vertex covers 2 edges of its path, a heavy end covers 1, and no edge is covered twice ($Z$ stable). So $P_{uv}$ has $2\lceil(\ell-1-e)/2\rceil+e$ tight edges and
$$\lambda_{uv}=\ell-e-2\lceil(\ell-1-e)/2\rceil=\begin{cases}1,&\ell+e\text{ odd},\\0,&\ell+e\text{ even}\end{cases}$$
light edges. (For $\ell-1-e<0$ the slice is empty, and the formula still holds: $\ell=1,e=1$ gives $0$. The case $\ell=1,e=2$ cannot occur because $B$ is stable.) In every type, $\ell_{uv}+|B\cap\{u,v\}|$ is odd on all six paths:

| type | paths | $\ell$ | $e$ | $\ell+e$ |
|---|---|---|---|---|
| all-odd | all six | odd | 0 | odd |
| star at $a$ | $ab,ac,ad$ | even | 1 | odd |
| star at $a$ | $bc,bd,cd$ | odd | 0 | odd |
| C4, $B=\{a,d\}$ | $ab,ac,bd,cd$ | even | 1 | odd |
| C4 | $ad$ | odd, $\ge3$ | 2 | odd |
| C4 | $bc$ | odd | 0 | odd |

So $\lambda_{uv}=1$ everywhere. ∎ (`ep3c.py` asserts this on every case, for EP3's $Z$ and for the $Z$ inside `ep3.certify`'s certificate; the two coincide on every enumerated case.)

**Lemma 2 (tight sets).** For a stable set $S$, $w(S)=\sum_{\text{tight rows } r}|S\cap r|\le w\cdot x$. Equality holds iff (i) every tight edge has exactly one end in $S$ and (ii) $|S\cap F|=(|F|-1)/2$ on every face.

*Proof.* Each edge row has $|S\cap r|\le1$, and each face row has $|S\cap F|\le(|F|-1)/2$ because $F$ is an odd cycle. Sum these over the tight rows. ∎

**Gaps.** On an odd cycle $F$, call an edge with no end in $S$ a *gap*. Each $S$-vertex of $F$ covers two edges of $F$, and no edge is covered twice, so $|S\cap F|=(|F|-\#\text{gaps})/2$. Condition (ii) therefore says: **every face has exactly one gap.** Under (i) no tight edge is a gap, so the gaps of $F$ are among its three light edges, one on each of its three paths (Lemma 1).

**The four claws.** Delete the six light edges. On $P_{uv}$, the part before its light edge stays attached to $u$ and the part after it stays attached to $v$. So the rest, the graph $T$ of tight edges, splits into exactly four trees $C_a,C_b,C_c,C_d$, with $C_v$ containing $v$ and one initial segment of each of its three paths. Every edge of $T$ is tight, so it has exactly one end in $Z$, and $Z\cap C_v$ is one side of the bipartition of the tree $C_v$. The light edge of $P_{uv}$ joins a non-$Z$ vertex of $C_u$ to a non-$Z$ vertex of $C_v$.

**Theorem.** $\alpha_w=w\cdot x-1$. In particular $w\cdot x>\alpha_w$, $x\in H(G)\setminus\mathrm{STAB}(G)$, and $G$ is not h-perfect.

*Upper bound.* Suppose a stable $S$ satisfies (i) and (ii). By (i), on every edge of the connected tree $C_v$ exactly one end lies in $S$. So $S\cap C_v$ is a whole side of the bipartition: either $Z\cap C_v$ (call $v$ **H**) or $C_v\setminus Z$ (call $v$ **L**). This uses the tight edge rows of all six paths. A light edge's ends are outside $Z$, so its end in $C_v$ lies in $S$ iff $v$ is L. Then:
- **At most one branch vertex is L.** Any two branch vertices $u,v$ are joined by $P_{uv}$, whose light edge would have both ends in $S$.
- **The light edge of $P_{uv}$ is a gap iff $u$ and $v$ are both H.**
- Take a face $F_{uvt}$ whose three branch vertices are all H. That is the face avoiding the L vertex, or every face if there is none. All three of its light edges are gaps, contradicting (ii). This uses the face row of that face.

So no stable $S$ attains equality in Lemma 2. Since $w(S)$ and $w\cdot x$ are integers, $\alpha_w\le w\cdot x-1$.

*Lower bound.* Fix a branch vertex $t$ and put $S=(C_t\setminus Z)\cup\bigcup_{v\ne t}(Z\cap C_v)$.
- $S$ is stable. Inside each tree it is one side of the bipartition. The only edges between trees are light edges, which join two different trees, and a light-edge end lies in $S$ only inside $C_t$.
- (i) holds, since every tight edge lies in a tree.
- The three faces through $t$ each have exactly one gap: the light edge of the path opposite $t$, whose ends are both H. The face avoiding $t$ has three gaps, so $|S\cap F|=(|F|-3)/2$ there, one short.
- So $w(S)=w\cdot x-1$. ∎

**Case check by type** (the reviewer's list). The argument never uses the type beyond Lemma 1. A violating face exists for each of the five possible H/L patterns:

| L vertex | faces with exactly one gap | face with 3 gaps |
|---|---|---|
| none | — | all four |
| $a$ | $abc,abd,acd$ | $bcd$ |
| $b$ | $abc,abd,bcd$ | $acd$ |
| $c$ | $abc,acd,bcd$ | $abd$ |
| $d$ | $abd,acd,bcd$ | $abc$ |

- **Star at $a$:** the faces through $a$ are $abc,abd,acd$, and the face avoiding $a$ is $bcd$.
- **C4 with $B=\{a,d\}$:** the faces are $abc,bcd,abd,acd$.

For every pattern, some face of each type has three gaps. Where the light edges sit depends on the type and on the direction in which `heavy_set` fills each path. For example, on a star path at $a$ the light edge is the last edge if $a$ is the lower label and the second-to-last if $a$ is the higher one. The argument never uses where they sit. For the all-odd type, every light edge is the last edge of its path ($B=\emptyset$), and the argument reduces to EP3 §1's.

**The exception.** C4 with both matching paths of length 1. Here neither matching pair can serve as the prescribed $B$: $\{a,d\}$ and $\{b,c\}$ are both edges, so EP3 §1's construction does not apply. Stable sets $Z$ with the right face counts can still exist. Example: path lengths $(2,2,1,1,2,2)$ in the script's order $ab,ac,ad,bc,bd,cd$. The midpoints of $ab$ and $cd$ form a stable $Z$, and each of the four faces has length 5 and contains exactly one of them. But for this $Z$, $w\cdot x=\alpha_w=12$ (checked over all 256 subsets), so it gives no certificate. `ep3c.py` asserts that `ep3.certify` returns `None` on every enumerated exception vector. This note proves nothing about the exception family. One member of it, `G?LTMO`, is h-perfect (COVER §4, `realize.clip`), so for that graph no certificate can exist; whether the other members are h-perfect is not claimed here.

**Lean:** [`Erdos530CycleCross`](../../../ErdosSwarm/Erdos530CycleCross.lean) proves that if the vertex classes of a graph induce a forest and any two classes are joined by at most one edge, then every cycle has at least 3 edges between classes, so its row holds at $x$. Applying it to $G$, with the four trees above as classes, is still a paper step.

## 3. Exact check [exact computation]

`ep3c.py [LMAX]` enumerates every vector $(\ell_{01},\ell_{02},\ell_{03},\ell_{12},\ell_{13},\ell_{23})\in[1,\mathrm{LMAX}]^6$ whose four faces are odd and of length $\ge5$, building each graph with `ep3.abstract`. Branch labels are not reduced up to symmetry. On each graph it asserts:
- outside the exception: for both EP3 §1's $Z$ and `ep3.certify`'s $Z$, that $Z$ is stable, that all face rows are tight, and that each path has exactly one light edge (Lemma 1);
- that $w$ matches `ep3.certify`'s, that $w\cdot x>\alpha_w$ with $\alpha_w$ from `cover.alpha_dp`, and that $w\cdot x-\alpha_w=1$ (the Theorem);
- that a brute-force search over all stable sets gives the same $\alpha_w$ whenever $n\le16$;
- in the exception, that `ep3.certify` returns `None`.

| LMAX | all-odd | star | C4 | C4 exception | brute-force α | wall | peak RSS |
|---|---|---|---|---|---|---|---|
| 7 ([log](ep3c.log)) | 3,861 | 6,804 | 3,645 | 243 | 1,603 | 14.9 s | 61 MB |
| 9 ([log](ep3c_l9.log)) | 15,152 | 31,744 | 18,432 | 768 | 1,741 | 1 min 04 s | 62 MB |

## 4. What this leaves open for EP3 §4

- EP3 §3's "Lifting" item 2 ($w\cdot x>\alpha_w$ for long C4-type members) is now a **[paper proof]**: the Theorem covers every type and every length. In particular this covers the lifted column members, which EP3 §3 places in the C4 type with long matching paths.
- EP3 §4's all-$k$ statement ($\nu_{\rm nhp}=1$, $\tau_{\rm nhp}\ge(k-1)/2$ on two-pair hosts at $\Delta=4$) also needed EP2 §5 item 1, the embedding of the column members as induced subgraphs of the host for every odd $k$. [EP4.md](EP4.md) §2 and §4 prove that embedding for every odd $k\ge3$ (with $B=13k$) and lift EP3 §3's counting to the host, leaving only this step. With the Theorem above, EP3 §4's claim is a **[paper proof]** for every odd $k\ge3$ at $\Delta=4$, $B=13k$, for those two-pair hosts. Whether such hosts arise as terminal graphs stays **[open]** (EP2 §6).
- Barahona–Mahjoub / Gerards–Shepherd are no longer needed anywhere in EP3.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B ep3c.py > ep3c.log        # lengths <= 7
python3 -B ep3c.py 9 > ep3c_l9.log   # lengths <= 9
```

- **Cost:** the wall times and peak RSS in the table above were measured with `/usr/bin/time -v`.
- **Reproducibility:** a second run of the LMAX = 7 log matched byte for byte (`cmp`).
- **Dependencies:** it imports `ep3.py` (and through it `ep`, `ep2`, `cover`, `realize`, `census`) unchanged, so scipy must be importable. It writes no files.
- **Determinism:** the output is deterministic. Timings go to stderr only, and the script refuses to run without assertions.
