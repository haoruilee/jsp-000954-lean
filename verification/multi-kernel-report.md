# Independent Multi-Kernel Verification Report — JSP-000954

## Summary

At immutable Proof Commit A **`4e663aa2a851be5b311206cf587b1885038bac31`** (`https://github.com/haoruilee/jsp-000954-lean`, release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000954-lean/releases/tag/v1.0.0-proof)), the exported transitive proof cone for `verification.SemanticBridge` (covering all 5 target and pure-`Mathlib` bridge theorems) was independently typechecked and accepted by **three distinct Lean 4 kernels** under the three standard Lean axioms `["propext", "Classical.choice", "Quot.sound"]` only:

1. **Lean 4 kernel (`leanprover/lean4:v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`)**: clean build + `lake env lean --trust=0 -DwarningAsError=true` (6/6) + per-leaf `lake env leanchecker` (6/6, `27s` total) + `skills/lean-verify/scripts/audit.py` (`exit 0`, `standard_axioms_only`, `inputs_stable = true`).
2. **`con-ron --verified`** (independent formally verified Rust kernel, invoked with `--verified --jobs=8`): **`con-ron: accepted 47565 declarations (--verified)`** (`exit 0`, `17.385s`).
3. **`nanoda_bin 0.4.17`** (independent Rust kernel with `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `nat_extension: true`, `string_extension: true`): **`Checked 49547 declarations with no typechecker errors, 1 pretty printer errors: [`** (`exit 0`, `19.806s`).

*(Note: this report is committed on `main` after Proof Commit A `4e663aa2a851be5b311206cf587b1885038bac31`; zero proof, bridge, manifest, toolchain, or license files have changed since `4e663aa2a851be5b311206cf587b1885038bac31`.)*

## Audited Target Declarations

All 5 target declarations were verified present as `thm` records in the exported NDJSON:

- `Erdos1149.erdos_1149`
- `JSP000954.erdos_1149_tendsto`
- `JSP000954Audit.ambient_erdos_1149_unfolded_ncard`
- `JSP000954Audit.ambient_jsp_000954_catalog_gcd`
- `JSP000954Audit.ambient_erdos_1149_int_floor`

## Export Provenance & Scan

- **Proof Commit A**: `4e663aa2a851be5b311206cf587b1885038bac31`
- **Exporter**: `lean4export 3.1.0` (`format 3.1.0`, `lean 4.34.1`, githash `5045d0056413266e57c625dcd7c365b10e377c52`)
- **Export command**:
  ```bash
  lake env lean4export verification.SemanticBridge -- \
    Erdos1149.erdos_1149 \
    JSP000954.erdos_1149_tendsto \
    JSP000954Audit.ambient_erdos_1149_unfolded_ncard \
    JSP000954Audit.ambient_jsp_000954_catalog_gcd \
    JSP000954Audit.ambient_erdos_1149_int_floor \
    > /tmp/JSP-000954.ndjson
  ```
- **Export elapsed**: `10.431s`
- **Export size**: `324138669` bytes (`309.1 MiB`), `6023961` lines
- **Export SHA-256**: `2b6b4246a0759da9f94d57a80caeeef94d7f2ab66e7c7deda8bdb49ba0096479`
- **NDJSON declaration summary**: `47569` total (`inductive: 942`, `def: 9682`, `thm: 36899`, `axiom: 3`, `quot: 4`, `opaque: 39`)
- **NDJSON axioms (resolved via `in` name table)**: `['Classical.choice', 'Quot.sound', 'propext']` (strictly standard; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Verification date**: `2026-12-22` (UTC)

*(The temporary `/tmp/JSP-000954.ndjson` export was deleted immediately after verification.)*

## Kernel Outputs

### `con-ron --verified`
```bash
con-ron --verified --jobs=8 /tmp/JSP-000954.ndjson
```
Output (`exit 0`, `17.385s`):
```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 47565 declarations (--verified)
```

*(Note: `47569 - 4 = 47565`; the 4 `quot` records are built-in quotient declarations.)*

### `nanoda_bin 0.4.17`
```bash
nanoda_bin nanoda_config.json
```
Config:
```json
{
  "export_file_path": "/tmp/JSP-000954.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```
Output (`exit 0`, `19.806s`):
```text
Checked 49547 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```
