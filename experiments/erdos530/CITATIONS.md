# Sources for the Erdős #530 lower bounds

The report *Affine compression and largest Sidon subsets* credits “Research session with Codex” and is dated 3 October 2026. The first sidon-palomar commit is dated 4 October. Theorem 1.1 proves $c_0=2/(3\sqrt3)$ for integers and uniformly in real dimension. This is the earliest full asymptotic proof with Lean source in the offline collection. The verification record dated 4 October lists both ambient settings. The July PatoLocos write-up already reported the same coefficient, with a finite Lean check. Park's independent proof is dated 25 November. [October report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Lean statements](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/Main.lean) · [October verification record](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/comparator-local-verification.json) · [July write-up](https://github.com/PatoLocos/Erdos530) · [Park](https://doi.org/10.5281/zenodo.24528338)

The report's Proposition 9.1 doubles one selected fibre per distinct gap. Its Proposition 10.5 gives the alteration coefficient $\tfrac34(2/C)^{1/3}$ under $E(A)\le CN^{5/2}$. Averaging fibre gains over compressions gives $c_0+1/(9\sqrt3+6C)$ for every fixed $C>0$. Theorem 5.3 of the report already gives the gain from positive progression density. The swarm deduces that density from $E(A)\ge\eta N^3$ or bounded doubling, and extracts larger explicit subsets in Freiman's $3k-4$ range. These restricted gains are paper results. A uniform gain over $c_0$ in the intervening energy range remains open. [Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1275-L1335) · [Proposition 10.5](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1890-L1969) · [Theorem 5.3](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L470-L544)

## Changes by file

| File | Sentence added or revised |
|---|---|
| [NOTE.md](NOTE.md) | The sidon-palomar report of 3 October 2026 proves $2/(3\sqrt3)$ for integers and uniformly for finite subsets of $\mathbb R^d$. |
| [NOTES.md](NOTES.md) | The October 2026 sidon-palomar report proves 2/(3√3) for integers and uniformly in real dimension. |
| [paper/note.tex](paper/note.tex) and [paper/note.pdf](paper/note.pdf) | The sidon-palomar report of 3 October proves $2/(3\sqrt3)$ for integers and uniformly in real dimension. |
| [paper/gap.tex](paper/gap.tex) and [paper/gap.pdf](paper/gap.pdf) | The October 2026 sidon-palomar report gives $2/(3\sqrt3)$ for integers and uniformly in real dimension. |
| [paper/references.bib](paper/references.bib) | “Research report and proof audit, 3 October 2026.” The entry links the report and its Lean formalization. |
| [lower-low-energy/NOTES.md](lower-low-energy/NOTES.md) | Averaging the latter over affine compressions in `differences.md` gives the gain for every fixed $C$. |
| [lower-low-energy/differences.md](lower-low-energy/differences.md#comparing-the-two-energy-bounds) | Proposition 9.1 of the October report already doubles one selected fibre per distinct gap and uses Cauchy–Schwarz over Singer translates. |
| [lower-low-energy/VERIFY.md](lower-low-energy/VERIFY.md) | Proposition 9.1 of the October report gives the fixed-compression fibre-matching bound used in step 4 below. |
| [lower-small-doubling/NOTES.md](lower-small-doubling/NOTES.md) | Section 4 derives the coefficient $1/\sqrt2$ throughout Freiman's $3k-4$ range and $1/\sqrt{K-1}$ for fixed $2\le K<3$, up to vanishing errors. |
| [lower-small-doubling/VERIFY.md](lower-small-doubling/VERIFY.md) | Theorem 5.3 of the October report gives the progression estimates (1)–(2). |
| [lower-middle-energy/NOTES.md](lower-middle-energy/NOTES.md) | Equation (8) follows from Proposition 7.2 of the October report by restricting to representatives of $h$ distinct classes. |
| [lower-low-energy-random/NOTES.md](lower-low-energy-random/NOTES.md) | The October 2026 sidon-palomar report and Park's independent November proof give the asymptotic coefficient $2/(3\sqrt3)$ for arbitrary real sets. |
| [lower-structured/NOTES.md](lower-structured/NOTES.md) | The October 2026 sidon-palomar report and Park's independent November proof give the universal coefficient $2/(3\sqrt3)$. |
| [bh/NOTES.md](bh/NOTES.md) | Proposition 5.2 of the report also gives the compression factor in (1) for general $h$. |
| [dichotomy/NOTES.md](dichotomy/NOTES.md) | The October report uses the base occupancy estimate in §§3–4 and the exact surplus identity (0.2) in Theorem 5.3. |
| [Erdos530.lean](../../ErdosSwarm/Erdos530.lean) | The October 2026 sidon-palomar report proves the asymptotic lower coefficient `2/(3√3)` using circle phases and Singer sets. |
| [Erdos530Mono.lean](../../ErdosSwarm/Erdos530Mono.lean) | The October 2026 sidon-palomar report proves the asymptotic bound for integer and real sets. |
| [Assembly.lean](../../ErdosSwarm/Erdos530Gap/Assembly.lean) | The October 2026 sidon-palomar report and Park's independent November proof give `2/(3√3)`. |

The following notes share the sentence “The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$.”

- [small-sets/NOTES.md](small-sets/NOTES.md), [upper-best/NOTE.md](upper-best/NOTE.md), [upper-best/VERIFY.md](upper-best/VERIFY.md)
- [upper-canonical-deletion/NOTES.md](upper-canonical-deletion/NOTES.md), [upper-canonical-deletion/VERIFY.md](upper-canonical-deletion/VERIFY.md), [upper-deletion-constant/NOTES.md](upper-deletion-constant/NOTES.md)
- [upper-hosts/NOTES.md](upper-hosts/NOTES.md), [upper-large-deficit/NOTES.md](upper-large-deficit/NOTES.md), [upper-new-cover/NOTES.md](upper-new-cover/NOTES.md)
- [upper-smaller-k/NOTES.md](upper-smaller-k/NOTES.md), [upper-smaller-k2/NOTES.md](upper-smaller-k2/NOTES.md), [upper-smaller-k2/VERIFY.md](upper-smaller-k2/VERIFY.md)
- [upper-structured-host/NOTES.md](upper-structured-host/NOTES.md), [upper-threshold/NOTES.md](upper-threshold/NOTES.md)
