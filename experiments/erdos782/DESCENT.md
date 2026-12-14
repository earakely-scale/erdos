# Erdős #782, `variants.no_four_term_ap`: the descent

Status: **Lean-checked** in `ErdosSwarm/Erdos782Descent.lean` (ns `ErdosSwarm.Erdos782`), with the
fixture `experiments/erdos782/CheckDescent.lean`. This note is the paper proof the module follows.
Every polynomial identity below appears in the module as a `ring` or `linear_combination` step.

Fermat's theorem says four distinct squares are never in arithmetic progression. cc-amber-ibis's
`Erdos782FourSquaresAP` reduces FC's statement to `DescentStep`: there are no coprime `u, v > 0` with
`u² + v² = N²` and `u² + 4uv + v² = M²`. The reduction divides the AP `A², B², C², D²` by `gcd(B, C)`
and sets `u = (C − A)/2`, `v = (C + A)/2`. This file proves `DescentStep` (`descentStep`).

Notation: `F(x, y) = x⁴ − x²y² + y⁴` and `G(p, q) = p⁴ + 14p²q² + q⁴`.

## Part 1 (`no_FG`, strong induction on `N`)

Claim: no `N > 0` has
- (G) `G(p, q) = N²` with `p, q > 0` coprime and `p + q` odd, or
- (F) `F(x, y) = N²` with `x, y > 0` coprime and `x ≠ y`.

**G-step (`G_step`).** Write `s = p² + q²` (odd) and `e = N` (odd), so `e² − s² = 12p²q²`. Then
`h₁ = (e − s)/2` and `h₂ = (e + s)/2` are coprime. A prime dividing both divides `e` and `s`, hence
`3(pq)²`. If it divides `p`, it divides `q`. If it is 3, then `3 | p² + q²`, so `3 | p` and `3 | q`.

Since `h₁h₂ = 3(pq)²`, we get `{h₁, h₂} = {3A², B²}` with `A, B > 0` coprime and `AB = pq`.
- If `h₂ = 3A²`, then `s = 3A² − B² ≡ 3 (mod 4)` (`AB` is even), but `s ≡ 1`. Contradiction.
- If `h₁ = 3A²`, then `s = B² − 3A²` and `e = B² + 3A²`.

The four-number lemma applied to `pq = AB` gives `p = ac`, `q = bd`, `A = ab`, `B = cd`. Then
`d²(c² − b²) = a²(c² + 3b²)`. Since `gcd(a, d) = gcd(b, c) = 1`, we get `c² − b² = a²t` and
`c² + 3b² = d²t` with `t | 4b²` and `t | 4c²`, so `t ∈ {1, 2, 4}`.
- `t = 1`: `a² + b² = c²` and `a² + 4b² = d²`.
  - If `a` is odd, then `a = r² − s²` and `b = 2rs`, which gives `d² = G(r, s)`.
  - If `a` is even, then `b = r² − s²` and `a = 2rs`, which gives `(d/2)² = F(r, s)`.
- `t = 2`: `c` and `b` are odd, so `c² + 3b² ≡ 4 (mod 8)`. Then `2d² ≡ 4`, so `d² ≡ 2 (mod 4)`. Contradiction.
- `t = 4`: `c` and `b` are odd. Write `c = R + S` and `b = R − S` with `RS = a²` and `R, S` coprime.
  Then `R = ρ²`, `S = σ²` and `F(ρ, σ) = d²`.

In every case the new solution is smaller: `d ≤ B ≤ B² < e`.

**F-step (`F_step`).**
- `x, y` both odd (`x > y`): `p = (x + y)/2` and `q = (x − y)/2` give `G(p, q) = F(x, y)` at the same `N`.
  The G-step comes first in the induction.
- `y = 2y₁`, `x` odd: `w = x² − 2y₁²` gives `N² = w² + 12y₁⁴`. The halves `(N ∓ w)/2` are coprime with
  product `3y₁⁴`, so they are `{3a⁴, b⁴}` with `y₁ = ab`.
  - Sign −: `x² = (3a² − b²)(a² + b²)`, which is never `≡ 1 (mod 8)` (`zmod8_sign_minus`).
  - Sign + (`F_even_plus`): `x² = (b² − a²)(b² + 3a²)`. The factors are odd and coprime, so
    `b² − a² = c²` and `b² + 3a² = e²`. Here `a` is even, so `a = 2pq`, `b = p² + q²` and
    `G(p, q) = e²` with `e² < 3a⁴ + b⁴ = N`.

## Lemma K (`lemmaK`)

If `β, γ > 0` are coprime and `(γ² − β²)(γ² + 3β²) = x²`, then `β = γ`.
- Opposite parity, `β` even: `γ² − β² = c²` and `γ² + 3β² = e²`. Then `β = 2pq` and
  `γ = p² + q²`, so `G(p, q) = e²`. Contradiction by Part 1.
- Opposite parity, `β` odd: `c² = γ² − β² ≡ 3 (mod 4)`. Contradiction.
- Both odd: `γ = R + S`, `β = R − S`, and the product is `16·RS·(R² − RS + S²)`. Since `R, S` are
  coprime squares, `F(ρ, σ) = □`. Contradiction by Part 1 unless `β = γ`.

## Part 2 (`pap`, strong induction on `N`)

Claim: no `u > 0`, `v ≠ 0` coprime with `u² + v² = N²` and `u² + 4uv + v² = M²`.

If `u` is even, swap to `(v, u)` or `(−v, −u)`. The second form is unchanged by `(u, v) ↦ (−u, −v)`.
So take `u` odd, `v` even. Pythagorean classification gives `u = m² − n²`, `v = 2mn` and
`N = m² + n²`. Let `T = u + 2v` (odd) and `d = |M|` (odd), so `T² − d² = 3v² = 12(mn)²`.

`T` and `d` are coprime (`T_d_coprime`). A common prime divides `3v²`. If it divides `v`, it also
divides `u`. If it is 3, then `9 | 3v²` gives `3 | v`, and then `3 | u`.

The halves of `T ∓ d` are `{3A², B²}` with `AB = |mn|`, and `T = ε(3A² + B²)` (`T_split`). The four-number
lemma gives `|m| = αγ`, `|n| = βδ`, `A = αβ`, `B = γδ`. Let `δ' = ±δ` with `mn = αβγδ'`.
- `ε = +` (`plus_case`): `α²(γ² − 3β²) + 4αβγδ' − δ'²(γ² + β²) = 0`, so
  `((γ² − 3β²)α + 2βγδ')² = δ'²(γ² − β²)(γ² + 3β²)`. Lemma K gives `β = γ = 1`, and then `α = δ'`.
  So `m² = n²`, which means `u = 0`. Contradiction.
- `ε = −` (`minus_case`): `α²(γ² + 3β²) + 4αβγδ' + δ'²(γ² − β²) = 0`, so
  `((γ² + 3β²)α + 2βγδ')² = δ'²(3β² − γ²)(β² + γ²)`.
  - Opposite parity: the product is `≡ 3 (mod 4)`. Contradiction.
  - Both odd: `r = (β + γ)/2` and `s = (β − γ)/2` are coprime, and the product is
    `4(r² + s²)(r² + 4rs + s²)`. The two factors are coprime, so `r² + s² = Q²` and `r² + 4rs + s² = P²`.
    If `s = 0`, then `β = γ = 1` and `δ' = −α`, so `u = 0` as before. Otherwise
    `2Q² = β² + γ² ≤ α²γ² + β²δ'² = N`, so `Q < N`. This contradicts the induction hypothesis.

`descentStep` is `pap` at `N.natAbs` with `v > 0`.
