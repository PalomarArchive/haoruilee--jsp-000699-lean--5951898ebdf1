# Independent 3-Kernel Verification Report — JSP-000699 (Exact Commit `7ab7791de019`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`7ab7791de019c094e5484bf70b524c035c9e575d`, identical tree `3b7b5aa9362d41980595e85f4206b9631c96352b` to server-signed PR #1 merge `2c02b995a3ab13db2cdd77ea479a0457b2d4602f`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000699` / Erdős Problem #843 / Burr–Erdős 1985 / Conlon–Fox–Pham 2021).

- **Proof Commit A**: `7ab7791de019c094e5484bf70b524c035c9e575d`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0` (Lean githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`Solution -- Erdos843.erdos_843 Erdos843.erdos_843.variants.finset_roots JSP000699Audit.ambient_erdos_843_pure_mathlib JSP000699Audit.ambient_erdos_843_roots_pure_mathlib JSP000699Palomar.ambient_erdos_843_pure_mathlib JSP000699Palomar.ambient_erdos_843_roots_pure_mathlib`, **6/6** target and bridge declarations present)
- **Export artifact**: `111,705,344` bytes (`2,101,987` lines), deterministic SHA-256 `dde8b8f9715adee5a3e61aa38b42bf74c0173aeb2c2d1bc0b66e99c4df64320a` (verified identical across two exports: `3.77s` / `3,466,072 KB` RSS and `3.81s` / `3,466,248 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (`3` axiom records)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **5/5** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **4/4** non-Challenge leaf modules:
  - `JSP000699.Kneser`: `2.59s`, `3,109,176 KB` RSS
  - `JSP000699.Main`: `3.91s`, `3,122,760 KB` RSS
  - `verification.SemanticBridge`: `2.13s`, `3,092,540 KB` RSS
  - `Solution`: `2.23s`, `3,092,168 KB` RSS
  *(Umbrella `JSP000699.lean` declares zero constants — only `public import JSP000699.Main` — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`5.76s`**, peak RSS **`643,480 KB` (~628 MiB)**, **`con-ron: accepted 20781 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`5.33s`**, peak RSS **`145,852 KB` (~142 MiB)** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `print_success_message: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`): **`Checked 22089 declarations with no typechecker errors`** (1 non-fatal pretty-printer notice: `"Unable to print axioms"`).

## Verified Declarations (6/6 Present in Export)

1. `Erdos843.erdos_843`
2. `Erdos843.erdos_843.variants.finset_roots`
3. `JSP000699Audit.ambient_erdos_843_pure_mathlib`
4. `JSP000699Audit.ambient_erdos_843_roots_pure_mathlib`
5. `JSP000699Palomar.ambient_erdos_843_pure_mathlib`
6. `JSP000699Palomar.ambient_erdos_843_roots_pure_mathlib`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 20781 declarations (--verified)
con_ron_time=5.76s rss=643480KB
```

```text
Checked 22089 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=5.33s rss=145852KB
```
