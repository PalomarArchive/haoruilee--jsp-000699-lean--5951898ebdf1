# Pre-Submission `lean-verify` Report — JSP-000699 (Erdős Problem #843 / Burr–Erdős, Conlon–Fox–Pham 2021)

## Verdict

**Verification passed.**

At immutable Proof Commit A **`7ab7791de019c094e5484bf70b524c035c9e575d`** (`https://github.com/haoruilee/jsp-000699-lean`, 14 tracked files including `LICENSE`, PR #1 server-signed merge `2c02b995a3ab13db2cdd77ea479a0457b2d4602f`, identical git tree `3b7b5aa9362d41980595e85f4206b9631c96352b`, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #843** (`JSP-000699`: the squares are Ramsey 2-complete, Burr–Erdős 1985 / Conlon–Fox–Pham 2021 `arXiv:2104.14766`):

1. **Core theorems (`JSP000699/Main.lean`)**:
   - `Erdos843.erdos_843`
   - `Erdos843.erdos_843.variants.finset_roots`
2. **Pure-Mathlib Semantic Bridges (`verification/SemanticBridge.lean`)**:
   - `JSP000699Audit.ambient_erdos_843_pure_mathlib`
   - `JSP000699Audit.ambient_erdos_843_roots_pure_mathlib`
   Both statements use pure Mathlib types and constants only (zero `JSP000699` or `Erdos843` identifiers in their signatures).
3. **Palomar Verification Targets (`Challenge.lean` / `Solution.lean`)**:
   - `JSP000699Palomar.ambient_erdos_843_pure_mathlib`
   - `JSP000699Palomar.ambient_erdos_843_roots_pure_mathlib`
   Both match `Challenge.lean` verbatim (53 lines / 1,906 bytes) with zero `sorry` in `Solution.lean` (52 lines), using a private `import verification.SemanticBridge` so no auxiliary instances leak into `Solution.lean`'s signature scope.

All targets build cleanly (`lake build JSP000699 verification.SemanticBridge Challenge Solution`, 6,400 jobs; zero errors, zero warnings outside the two intended `Challenge.lean` `sorry` warnings at lines 40 and 47), pass `lake env lean --trust=0 -DwarningAsError=true` across all 5 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 4 non-Challenge leaf modules (`JSP000699.Kneser` `2.59s`, `JSP000699.Main` `3.91s`, `verification.SemanticBridge` `2.13s`, `Solution` `2.23s`, exit code 0), pass strict `Expr` equality (`levelParams` + `type`) on both `JSP000699Palomar.*` theorems, pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 6 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `2c02b995a3ab13db2cdd77ea479a0457b2d4602f` add only documentation, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `7ab7791de019c094e5484bf70b524c035c9e575d`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000699` (`problems/catalog-0601-0700.md`) records Erdős Problem #843 (*"Under every two-coloring of the squares, is every sufficiently large integer a sum of distinct squares of one color?"*, proposed no later than 1985, solved by `[CFP21]` `arXiv:2104.14766`).
   - `JSP000699/Main.lean` proves both `Erdos843.erdos_843` (positive `IsSquare` elements) and the equivalent square-root index formulation `Erdos843.erdos_843.variants.finset_roots`, via a deterministic specialization of the Conlon–Fox–Pham (2021) Section 3.2 strategy to `P(x) = x^2` and `r = 2`, using DeVos's (2013) short proof of Kneser's addition theorem (`JSP000699/Kneser.lean`).
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) and `Challenge.lean` / `Solution.lean` state the theorems purely in terms of Mathlib primitives with zero custom definitions in their types.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `7ab7791de019c094e5484bf70b524c035c9e575d` and server-signed PR #1 merge `2c02b995a3ab13db2cdd77ea479a0457b2d4602f` (identical tree `3b7b5aa9362d41980595e85f4206b9631c96352b`).
   - `lake build JSP000699 verification.SemanticBridge Challenge Solution` (6,400 jobs) succeeded with 0 errors and only the two intended `Challenge.lean` `sorry` warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 5 non-Challenge `.lean` files (`JSP000699/Kneser.lean`, `JSP000699/Main.lean`, `JSP000699.lean`, `verification/SemanticBridge.lean`, `Solution.lean`).
   - `leanchecker` exited with code 0 on all 4 non-Challenge leaf modules (`JSP000699.Kneser` `2.59s`, `JSP000699.Main` `3.91s`, `verification.SemanticBridge` `2.13s`, `Solution` `2.23s`; umbrella `JSP000699.lean` declares zero constants and only re-exports `JSP000699.Main`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 718414c519aa428cd899b6d9cf059ae317a41b803665fe1792dd761cda334190`, run at identical-tree merge `2c02b995a3ab13db2cdd77ea479a0457b2d4602f`) passed `preflight` (`ready_for_target_checks = true`, `exit_code = 0`) and `run` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 6 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `set_option maxHeartbeats`, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000699` (`problems/catalog-0601-0700.md`), `https://www.erdosproblems.com/843`, `[CFP21]` (`arXiv:2104.14766`), and DeVos (`arXiv:1303.3539`). Note: `formalization.yaml` in frozen Commit A writes `"Theorem 1.x / Section 3.2 strategy"`; the proof specifically specializes the Section 3.2 strategy of `arXiv:2104.14766` deterministically to $P(x) = x^2$ and $r = 2$.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 5 non-Challenge `.lean` files, `leanchecker` passed on all 4 non-Challenge leaf modules, and both `con-ron` and `nanoda_bin 0.4.17` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000699.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `7ab7791de019c094e5484bf70b524c035c9e575d`)

- `.gitignore`: `6cd87e79cdcd999578992aecb4ff485911cc28fa6d980767a8f472ab5cbb30c6`
- `LICENSE`: `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`
- `THIRD_PARTY.md`: `eb3c2255733cc5b8eb3c4eaae40b559c4d936269a2669f90cb1dd2da0ba7e954`
- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `27ca8ddf1b505f8ada72b166391d9617ca2d553a9d588b2ede02bf8f798bf931`
- `lake-manifest.json`: `77a09ba0c4d52a7a1f83ef7ae126379fc3bc4bbeeb5c9c9e25141ce333834631`
- `JSP000699.lean`: `86ac6f859f68f3a259f628df72a0fb18570f584098422c62c4e660861a95e613`
- `JSP000699/Kneser.lean`: `1fa2fab0c42fe8a762cedaa384b4195b5feb2d89bc0b159b34e14d267f15b924`
- `JSP000699/Main.lean`: `398a37485425f10c2ed0decb22189338090b3238511e077bcccb74ef21a7ed51`
- `verification/SemanticBridge.lean`: `973e1ea7441ab284df938d07a01e3c0454a8b9aeacc2086c97bdffe796737a13`
- `Challenge.lean`: `b9449d6a527d2bfde579ca4c409eb7ee7b5302715cd871aa20c4f548febdb122`
- `Solution.lean`: `a1f5f1a5ed447f2dd892d03f001e99d18bdf848fd9671a6402a585ce7bd5a92b`
- `comparator.json`: `5eef6553baca3af43bf589016f49e3ce0f73a1da4d2e8fb43297331de848e945`
- `formalization.yaml`: `79ae15f8e152191eded9bb53770d2f5ef483de6a2991b71167c7733f3c27f931`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos843.erdos_843` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos843.erdos_843.variants.finset_roots` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000699Audit.ambient_erdos_843_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000699Audit.ambient_erdos_843_roots_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000699Palomar.ambient_erdos_843_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000699Palomar.ambient_erdos_843_roots_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
