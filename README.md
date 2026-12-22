# JSP-000954 · Density of Integers Coprime to $\lfloor n^\alpha \rfloor$ (Erdős Problem #1149)

Clean-room, `sorry`-free Lean 4 (`v4.34.1`) formalization of **JSP-000954**
([Erdős Problem #1149](https://www.erdosproblems.com/1149)):

> For every real number $\alpha > 0$ that is not an integer, the natural density of positive
> integers $n \ge 1$ with $\gcd(n, \lfloor n^\alpha \rfloor) = 1$ equals $6 / \pi^2$.

This repository provides a completely self-contained elementary proof specialized to
$f(n) = n^\alpha$, depending **only** on `Mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`),
with zero `sorry`, zero custom axioms, and zero `native_decide`.

- **Immutable Proof Commit A**: [`4e663aa2a851be5b311206cf587b1885038bac31`](https://github.com/haoruilee/jsp-000954-lean/commit/4e663aa2a851be5b311206cf587b1885038bac31)
- **Release Tag**: [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000954-lean/releases/tag/v1.0.0-proof) (targets exact Proof Commit A)
- **Main Theorem**: `Erdos1149.erdos_1149` (verbatim signature matching `FormalConjectures/ErdosProblems/1149.lean`)
- **Pure-Mathlib Semantic Bridges**: `verification/SemanticBridge.lean` (`ambient_erdos_1149_unfolded_ncard`, `ambient_jsp_000954_catalog_gcd`, `ambient_erdos_1149_int_floor`)

## Proof Architecture (5,440 Lean lines)

| File | Lines | Role |
| --- | ---: | --- |
| `JSP000954/ExpSums.lean` | 2,240 | Additive character `e x = exp(2πix)`, Fejér kernel upper bounds, Kusmin–Landau lemma, second-derivative and iterated-derivative (van der Corput / Weyl differencing) exponential-sum estimates. |
| `JSP000954/Equidist.lean` | 904 | Equidistribution of $c m^\alpha \bmod 1$ for every $c > 0$ and non-integer $\alpha > 0$, proving $\lim_{M \to \infty} \#\{1 \le m \le M : \{c m^\alpha\} < 1/d\} / M = 1/d$ and hence `countDiv α d N / N → 1 / d^2` for each fixed $d \ge 1$. |
| `JSP000954/TailBound.lean` | 1,697 | Uniform tail estimate showing $\frac{1}{N} \sum_{D < d < N} \#\{1 \le n < N : d \mid n \wedge d \mid \lfloor n^\alpha \rfloor\}$ is arbitrarily small for large $D$ and $N$, handling both $0 < \alpha < 1$ (interval counting) and non-integer $\alpha > 1$ (Fourier indicator approximation + exponential sums). |
| `JSP000954/Sieve.lean` | 438 | Truncated Möbius sieve combining fixed-$d$ density, the tail bound, and $\prod_{p \le D} (1 - p^{-2}) \to 6/\pi^2$ (`hasSum_zeta_two`) to prove `JSP000954.erdos_1149_tendsto`. |
| `JSP000954.lean` | 76 | Defines `Set.partialDensity` / `Set.HasDensity` matching `FormalConjecturesForMathlib/Data/Set/Density.lean` and proves `Erdos1149.erdos_1149`. |
| `verification/SemanticBridge.lean` | 85 | Independent pure-`Mathlib` bridge proving unfolded `Set.ncard`, literal `Nat.gcd` over `Finset.Icc 1 N`, and `ℤ`-floor formulations with zero repository-specific definitions in the theorem signatures. |

## Verification Summary (at Proof Commit A `4e663aa2a851be5b311206cf587b1885038bac31`)

All 5 target and bridge declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`:

| Check | Result | Details |
| --- | --- | --- |
| Lean 4 build | PASS | `lake build JSP000954 verification.SemanticBridge` (`8929` jobs, 0 errors, 0 warnings) |
| `--trust=0 -DwarningAsError=true` | PASS | 6/6 authored `.lean` files |
| Per-leaf `lake env leanchecker` | PASS | 6/6 modules (`27s` total) |
| `skills/lean-verify/scripts/audit.py` | PASS | `standard_axioms_only`, `inputs_stable = true`, `exit_code = 0` ([report](verification/lean-verify-report.md)) |
| `con-ron --verified --jobs=8` | PASS | `accepted 47565 declarations (--verified)`, `exit 0`, `17.385s` ([report](verification/multi-kernel-report.md)) |
| `nanoda_bin 0.4.17` | PASS | `Checked 49547 declarations with no typechecker errors`, `exit 0`, `19.806s`, `unpermitted_axiom_hard_error: true` ([report](verification/multi-kernel-report.md)) |

### Compatibility & Prior-Work Notes

- **Lean toolchain (`main`)**: `main` pins `leanprover/lean4:v4.34.1` (non-`module` Lean files, without `comparator.json`). Because Palomar Registry currently requires at least `v4.35.0-rc2`, Proof Commit A on `main` does not target Palomar submission directly.
- **Prior archival work**: An unsubmitted third-party archival Lean formalization of this problem existed prior to this repository. This repository is an independent clean-room proof authored separately from scratch (see `THIRD_PARTY.md`).

## Build & Reproduce

```bash
git checkout 4e663aa2a851be5b311206cf587b1885038bac31
lake exe cache get
lake build JSP000954 verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000954/ExpSums.lean
lake env lean --trust=0 -DwarningAsError=true JSP000954/Equidist.lean
lake env lean --trust=0 -DwarningAsError=true JSP000954/TailBound.lean
lake env lean --trust=0 -DwarningAsError=true JSP000954/Sieve.lean
lake env lean --trust=0 -DwarningAsError=true JSP000954.lean
lake env lean --trust=0 -DwarningAsError=true verification/SemanticBridge.lean
lake env leanchecker JSP000954.ExpSums
lake env leanchecker JSP000954.Equidist
lake env leanchecker JSP000954.TailBound
lake env leanchecker JSP000954.Sieve
lake env leanchecker JSP000954
lake env leanchecker verification.SemanticBridge
```

## Attribution & License

- **Mathematical proof credit**: V. Bergelson and F. K. Richter, *On the density of coprime tuples of the form $(n, \lfloor f_1(n) \rfloor, \dots, \lfloor f_k(n) \rfloor)$, where $f_1, \dots, f_k$ are functions from a Hardy field*, Springer (2017), 109–135 ([arXiv:1611.08044](https://arxiv.org/abs/1611.08044)).
- **Formalization author**: `@haoruilee`, created with AI coding-agent assistance under human direction and independent verification.
- **Statement compatibility**: `FormalConjectures/ErdosProblems/1149.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean` (`google-deepmind/formal-conjectures`, Apache-2.0); see [`THIRD_PARTY.md`](THIRD_PARTY.md).
- **License**: Apache License 2.0 ([`LICENSE`](LICENSE)).
