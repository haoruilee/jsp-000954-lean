# Pre-Submission `lean-verify` Report — JSP-000954 (Erdős Problem #1149)

## Verdict

**Verification passed.**

At immutable Proof Commit A **`4e663aa2a851be5b311206cf587b1885038bac31`** (`https://github.com/haoruilee/jsp-000954-lean`, release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000954-lean/releases/tag/v1.0.0-proof)), this clean-room Lean 4 (`leanprover/lean4:v4.34.1`) formalization unconditionally proves **JSP-000954** ([Erdős Problem #1149](https://www.erdosproblems.com/1149)):

> For every real number $\alpha > 0$ that is not an integer, the natural density of positive integers $n \ge 1$ for which $\gcd(n, \lfloor n^\alpha \rfloor) = 1$ equals $6 / \pi^2$.

All 6 authored `.lean` files (5,440 lines total, zero external proof libraries beyond `Mathlib` `d13f23b723b8a846827a245b89c10fc7d3f11612`) build cleanly from source (`lake build JSP000954` and `lake build verification.SemanticBridge`, 8,929 jobs, 0 errors, 0 warnings), pass `lake env lean --trust=0 -DwarningAsError=true` on all 6 files, pass per-leaf-module `lake env leanchecker` replay on all 6 modules (27s total), pass the official `skills/lean-verify/scripts/audit.py` preflight and target-scoped run from `TheJustinSunPrize/awards` (`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`) across all 5 target and bridge declarations, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: this report is committed on `main` after Proof Commit A `4e663aa2a851be5b311206cf587b1885038bac31`; every proof, bridge, manifest, toolchain, and license file remains bit-for-bit identical to `4e663aa2a851be5b311206cf587b1885038bac31`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000954` asks: *"What is the density of integers coprime to the floor of a fixed nonintegral power of themselves?"* and cites `[BeRi17]`.
   - `Erdos1149.erdos_1149` (in `JSP000954.lean`, using `Set.partialDensity` and `Set.HasDensity` reproduced from `FormalConjecturesForMathlib/Data/Set/Density.lean`) matches `FormalConjectures/ErdosProblems/1149.lean` (`google-deepmind/formal-conjectures`).
   - `verification/SemanticBridge.lean` independently derives three pure-`Mathlib` statements whose signatures contain zero repository-specific or `Set.HasDensity` definitions:
     - `JSP000954Audit.ambient_erdos_1149_unfolded_ncard` (exact unfolded `Set.ncard` form of `FormalConjectures/ErdosProblems/1149.lean`),
     - `JSP000954Audit.ambient_jsp_000954_catalog_gcd` (literal `Nat.gcd n ⌊(n : ℝ) ^ α⌋₊ = 1` over `Finset.Icc 1 N`),
     - `JSP000954Audit.ambient_erdos_1149_int_floor` (integer-floor `Nat.Coprime n ⌊(n : ℝ) ^ α⌋.toNat` over `Finset.Icc 1 N`).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact commit: `4e663aa2a851be5b311206cf587b1885038bac31`.
   - Build: `lake build JSP000954` & `lake build verification.SemanticBridge` completed with 0 errors and 0 warnings (`8929` jobs; 10 harmless `info: Try this: ring_nf` hints).
   - `lake env lean --trust=0 -DwarningAsError=true`: **6/6 PASS** (`exit 0`).
   - Per-leaf `lake env leanchecker`: **6/6 PASS** (`exit 0`, 27s total):
     - `JSP000954.ExpSums`: `OK` (`4s`)
     - `JSP000954.Equidist`: `OK` (`3s`)
     - `JSP000954.TailBound`: `OK` (`4s`)
     - `JSP000954.Sieve`: `OK` (`3s`)
     - `JSP000954`: `OK` (`10s`)
     - `verification.SemanticBridge`: `OK` (`3s`)
   - Official `skills/lean-verify/scripts/audit.py` (`TheJustinSunPrize/awards` commit `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`):
     - `script_sha256`: `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`
     - `manifest_sha256`: `c61978d422e11e25f433e57a1516ecfc11057c98344315bab7427f570dc772e5`
     - `preflight`: `ready_for_target_checks = true`, `issues = []`, `exit_code = 0`
     - `run` (using `leanprover/lean4:v4.34.1`, `Lake version 5.0.0-src+5045d00`, `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`): `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`, `after.ready_for_target_checks = true`, `exit_code = 0`, `semantic_verdict = "not_determined"` (as designed by `audit.py`).
   - Independent multi-kernel replay (`con-ron --verified` and `nanoda_bin 0.4.17`): see [`verification/multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully solve the original problem?** **Yes** — covers every real $\alpha > 0$ with $\alpha \notin \mathbb{Z}$, proving exact natural density $6 / \pi^2$.
4. **Does it meet the Lean completeness requirements?** **Meets** — zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies.

## Commit A File Hashes (`4e663aa2a851be5b311206cf587b1885038bac31`)

| File | SHA-256 |
| --- | --- |
| `.gitignore` | `baf77f4eb473c3439f7993c06ced154bf5059a99657032292d0286cdb033cff2` |
| `JSP000954.lean` | `03ff219b1fc0b09c7a251268187c80a403cdab9f69f67ca5b70b974dee5b9e3c` |
| `JSP000954/Equidist.lean` | `f946a2587c01e1662b505a14588eef5249d971630b0658595520c860deabcf57` |
| `JSP000954/ExpSums.lean` | `39f981340bb9458e60853bf9ae2500f478a6509b73966b52703a02819e36661a` |
| `JSP000954/Sieve.lean` | `399d43aba0df8ef533c541ee569603fcb3283a75028dd127e8d19f0191d2793b` |
| `JSP000954/TailBound.lean` | `7ee355a200154d7c6ea83a40202fe7e31c2749d77f436953bcdb7bc7d776d07b` |
| `LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| `THIRD_PARTY.md` | `f1e9e9494dd93dc3c77d96ba4488ee4c4f5c3111b6e5dc3189012eaf17b348fd` |
| `lake-manifest.json` | `23f6351ad48abdef6c9e516da3823808a9cd877dcbf8e495b6d7c503deb9637c` |
| `lakefile.toml` | `4eb6c1ea461552affd25616405ee966a804710cf057f105a5502d9b366de9370` |
| `lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `verification/SemanticBridge.lean` | `fb792cf661cfeb2206e909afa93446e757c7326cdd1d2b78162fab6d12a7140e` |

## Per-Target `audit.py` Results

| Target ID | Declaration | Status | Transitive Axioms | `audit_sha256` | Step Seconds (`build`, `lean`, `audit`) |
| --- | --- | --- | --- | --- | --- |
| `erdos_1149` | `Erdos1149.erdos_1149` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `0af0bb8c2d2868d5735df58a9fe457531e9b3bfdf90cff413c1d076a721f8996` | `2.871, 3.924, 2.67` |
| `erdos_1149_tendsto` | `JSP000954.erdos_1149_tendsto` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `c1b4ae5430249bb5fa7d36a5903592c643093a8b67769d315c7cbb5cbd087dae` | `2.169, 4.475, 2.622` |
| `ambient_erdos_1149_unfolded_ncard` | `JSP000954Audit.ambient_erdos_1149_unfolded_ncard` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `d58278047f6bf08e4b379cb3eb3b412bcf037221b9546ed7244c307a76b04d3c` | `2.02, 2.821, 2.619` |
| `ambient_jsp_000954_catalog_gcd` | `JSP000954Audit.ambient_jsp_000954_catalog_gcd` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `c6dc12a662d13a0c03bd8ae004b0d70d5c346bea7cf8ff7ae537edbf40eed792` | `2.168, 3.02, 2.769` |
| `ambient_erdos_1149_int_floor` | `JSP000954Audit.ambient_erdos_1149_int_floor` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `d526fd6f8a517a1acc8da6e30954b363cbd557038f794cf2672878a729c30703` | `2.118, 2.77, 2.419` |

## Compatibility & Provenance Notes

- **Lean toolchain**: `main` pins `leanprover/lean4:v4.34.1` with `mathlib` `d13f23b723b8a846827a245b89c10fc7d3f11612`. Palomar Registry's minimum toolchain is currently `v4.35.0-rc2` (`PalomarSubmission/main/toolchains.json`), so Proof Commit A on `main` does not target Palomar submission directly.
- **Cache provenance**: Upstream `.olean` files for `mathlib` and its 8 dependencies (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`) match the pinned commits in `lake-manifest.json`; all 6 authored modules (`JSP000954.*` and `verification.SemanticBridge`) were compiled from source and independently replayed with `leanchecker`, `con-ron --verified`, and `nanoda_bin 0.4.17`.
