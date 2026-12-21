# Third-Party Notices and Attribution

This repository contains an original, clean-room mathematical proof and Lean 4 formalization of
**JSP-000954** ([Erdős Problem #1149](https://www.erdosproblems.com/1149)): for every real number
$\alpha > 0$ that is not an integer, the natural density of positive integers $n \ge 1$ with
$\gcd(n, \lfloor n^\alpha \rfloor) = 1$ equals $6 / \pi^2$.

## Mathematical References

- V. Bergelson and F. K. Richter, *On the density of coprime tuples of the form
  $(n, \lfloor f_1(n) \rfloor, \dots, \lfloor f_k(n) \rfloor)$, where $f_1, \dots, f_k$ are
  functions from a Hardy field*, Number Theory - Diophantine Problems, Uniform Distribution and
  Applications, Springer (2017), 109–135. arXiv:1611.08044. (Original mathematical resolution.)
- The Lean formalization here gives a self-contained elementary proof specialized to $f(n) = n^\alpha$
  via the Fejér kernel, Weyl differencing, Kusmin–Landau and iterated derivative exponential-sum
  estimates, Fourier approximation of indicator functions, and a truncated Möbius sieve.

## Upstream Lean Libraries & Theorem Statement

1. **Mathlib 4** (`leanprover-community/mathlib4`)
   - Commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`)
   - License: Apache License 2.0 (Copyright The Mathlib Community)

2. **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/1149.lean` and
   `FormalConjecturesForMathlib/Data/Set/Density.lean`)
   - Statement signature `Erdos1149.erdos_1149` and definitions `Set.partialDensity` /
     `Set.HasDensity` reproduced for exact compatibility.
   - License: Apache License 2.0 (Copyright The Formal Conjectures Authors)
