# Kernel checker for the eight-point certificate (Erdős #91, n = 8, part 2)

`ErdosSwarm/Erdos91EightCert.lean` replays the integer polynomial traces of
`experiments/erdos91/eight-three-distances/certificate.json` (t-080a463274) in the Lean kernel. Its
soundness theorems conclude `¬ Equations x y s T` for the shared equations of
`ErdosSwarm/Erdos91ProfileEquations.lean` (t-795cb640f1).

## What is proved in Lean

* Polynomials in ℤ[x, y] are lists of terms `⟨i, j, c⟩`, read as `c·x^i·y^j`. `eval x y` gives the
  real value. `add` is a merge of term lists and `smul` multiplies by `a·x^u·y^v`. `mul`, `cst` and
  `prim` are also defined. `prim` divides by the gcd of the coefficients and makes the leading
  coefficient positive, in lexicographic order with x before y, as in `verify.py`. Each operation
  has an eval lemma. `prim` only needs `eval p = 0 → eval (prim p) = 0`.
* `div` steps: `divStep f p` computes a quotient q by long division, then accepts it only if
  `add (mul f q) (neg p)` is the empty list. Soundness uses only `eval p = eval f · eval q`. Nothing
  about the division algorithm or canonical forms enters a proof.
* `inputs base P` lists the normalized vertex polynomials, in the order of P, then the normalized
  pair products, in lexicographic order of index pairs. `eval_vertexP` and `eval_edgeP` identify
  their values with `vertex x y s q` and `edge x y s q q'` of the shared module, for
  `s = lab x y base`.
* The allowed factors are `x, x − 1, y, y − 1, x − y`, plus `x − 4` when the base is x, in the order
  of NOTES §"Checking the arithmetic". An out-of-range factor index defaults to the constant 1.
  For a polynomial index `i ≥ n`, natural subtraction gives `n - 1 - i = 0`, so `get` returns the
  newest polynomial in a nonempty history and `[]` in an empty history (`get_eq_headD_of_le`).
  Under `AllZero x y vals`, every stored polynomial vanishes at `(x, y)`, and `eval_get` proves
  that the lookup evaluates to zero for every index.
* `not_equations_one_of_checkRef`: suppose `checkRef 0 r = true`, `x ≠ 0, 1`, `y ≠ 0, 1` and
  `x ≠ y`. Then every `T : Finset (Fin 27)` containing the profiles of r has `¬ Equations x y 1 T`.
  `not_equations_x_of_checkRef` is the same for `checkRef 1` and `s = x`, with also `x ≠ 4`.

## Samples (`experiments/erdos91/CheckEightCert.lean`)

`gen_samples.py` writes the check file from `certificate.json`. Record indices refer to the case's
`"refutations"` list.

| case | record | profiles | steps | kernel time |
|---|---:|---|---:|---:|
| 3 labels, base 1 | 233 | 1, 7, 19 | 13 | 0.16 s |
| 3 labels, base 1 | 264 | 17, 20, 25 | 42 (largest in the case) | 0.58 s |
| 3 labels, base x | 251 | 0, 2, 22 | 52 | 1.28 s |
| 3 labels, base x | 135 | 8, 11 | 113 (largest in the case) | 3.02 s |

Kernel times come from `set_option profiler true` ("type checking"). With load average around
10, `lake env lean experiments/erdos91/CheckEightCert.lean` took 9.6 s wall, imports included.

## For part 3 (t-1c3e067977)

There are two inputs for part 3. Neither is imported anywhere, and nothing in this task depends on
them.

* `gen_lean.py CERTIFICATE OUTDIR` writes `Erdos91EightData30.lean` and `Erdos91EightData31.lean`.
  They hold `refs0` (269 refutations, 5,204 steps) and `refs1` (308 refutations, 11,771 steps) as
  `List Ref` in chunks of 40, in namespace `ErdosSwarm.Erdos91.ThreeDistance.Cert`. On a local
  branch the two modules elaborated in 21 s and 41 s. `#eval` gave `checkRef` = true on all
  577 refutations.
* `CoverDraft.lean` (`import ErdosSwarm`, compiles) has `cover5`, a pruned check that every
  five-set of profiles contains a refuted set, and `not_equations_of_cover5`. That theorem says:
  if every `checkRef` passes and `cover5` holds, no S with `5 ≤ S.card` satisfies
  `Equations x y (lab x y base) S`. `cover5 refs0` and `cover5 refs1` closed by `decide +kernel`
  in about 107 s of kernel time together.

The full kernel replay of `refs0.all (checkRef 0)` and `refs1.all (checkRef 1)` is measured
separately. At about 12 ms per step it should take a few minutes.

## Reproduction

```sh
python3 -B experiments/erdos91/eight-cert/gen_samples.py \
    experiments/erdos91/eight-three-distances/certificate.json > experiments/erdos91/CheckEightCert.lean
lake env lean experiments/erdos91/CheckEightCert.lean
lake env lean experiments/erdos91/eight-cert/CoverDraft.lean
```

`certificate.json` arrives with t-080a463274. The copy used here is that submission's head
4f7c691.
