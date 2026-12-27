# Peaks of the generalized Glasby–Paseman sequence

[中文说明](README.zh-CN.md) · [Integer theorem](Lean/Conclusion.lean) · [Real theorem](Lean/RealConclusion.lean) · [Axiom reports](Audit/)

For unit weight, when does the maximum move one place to the right? Take $m=7$. At $p=4$ the unique maximum occurs at $r=2$. At $p=6$ it occurs at $r=3$. The [signed differences](Lean/Gap.lean) at this step are $-1\,733\,668$ and $1\,603\,554\,476$ respectively.

This repository formalizes two results in **Lean 4.37.1** with **Mathlib v4.37.1**. For $m\ge 2$ and $0\le r\le m$, set

$$
F_m(r)=\frac{\sum_{i=0}^r \binom{m}{i}^{p}}
             {\sum_{i=0}^r \binom{r}{i}^{p}},
\qquad L=\left\lfloor\frac{m+1}{3}\right\rfloor .
$$

Both results prove strict increase up to the stated index and strict decrease afterwards. In particular, the maximum is unique.

## 1. Integer exponents

[glasby_paseman](Lean/Conclusion.lean) covers **every integer $4\le p\le100$ and every integer $m\ge2$**. The peak is at $L+1$ precisely when $m=6j+1$ for some integer $1\le j\le K_p$. All other peaks occur at $L$.

| $p$ | $K_p$ | Rows shifted to the right |
|---:|---:|:---|
| 4, 5 | 0 | None |
| 6, 7 | 1 | 7 |
| 8, 9 | 2 | 7, 13 |
| 10 | 3 | 7, 13, 19 |
| 20 | 8 | 7, 13, …, 49 |
| 100 | 68 | 7, 13, …, 409 |

The [full table](Lean/Large.lean) is indexed by $p$. It accounts for 3,064 shifted pairs $(p,m)$. The [position proof](Lean/Position.lean) connects the table to the formula above.

## 2. Real exponents

[RealPeaks.real_threshold](Lean/RealConclusion.lean) holds for **every real $p\ge4$**. Define

$$
B(p)=\left\lceil\frac{p(p-1)}
{4\left(1-\frac{3p}{2^p-1}\right)}\right\rceil .
$$

If $L+1\ge B(p)$, the peak is at $L$. Equality is included. Below this threshold the real theorem makes no claim. Both results use weight $a=1$.

## Proof and trust

The [boundary reduction](Lean/Boundary.lean) moves comparisons to $m=3r+1$. The [analytic bound](Lean/RealThreshold.lean) controls the large-index region. Finite checks use exact integers or [proved interval bounds](Lean/Window.lean) with a scale of $2^{96}$.

| Lean entry point | Arithmetic | Dependencies reported by Lean |
|---|---|---|
| [Integer](Audit/audit-Integer.txt) | Rational ratios | Three standard axioms plus six native evaluation dependencies |
| [Real](Audit/audit-Real.txt) | Real powers | Three standard axioms only |

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The integer result additionally trusts Lean’s compiler and runtime for five [certificate batches](Lean/Certificates.lean) and the [table direction check](Lean/Table.lean). Neither final statement depends on `sorryAx`.

## Reproduce

Install Git, Python 3.9+ and Lean 4.37.1 with Lake. The commands below assume a shell in the repository root. If Mathlib is already prepared, skip the first block and use its path in the second.

```sh
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git ../mathlib4
cd ../mathlib4
lake exe cache get Mathlib.Data.Nat.Choose.Sum Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.Floor.Ring Mathlib.Analysis.Convex.SpecificFunctions.Basic Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
cd ../glasby-paseman-lean
```

```sh
python verify.py --mathlib ../mathlib4 --plan
python verify.py --mathlib ../mathlib4
```

Use `--target integer` or `--target real` for a single result. Use `--lean PATH` to select a Lean executable. The verifier checks the local module graph, compiles each module and writes fresh reports under `build/`. The two audit files run separately because a global identifier named `residual` also occurs in the topology library.

The optional [Python checker](scripts/verify_peaks.py) reproduces the finite comparisons using the standard library. Run `python scripts/verify_peaks.py` from the repository root. Lean does not read its output.
