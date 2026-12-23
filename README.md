# JSP-000699 — Formal Proof That the Squares Are Ramsey 2-Complete (Erdős Problem #843)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #843** (`JSP-000699`, Burr–Erdős 1985; Conlon–Fox–Pham 2021):

> Under every two-coloring of the squares, is every sufficiently large integer a sum of distinct positive squares of one color?

The answer is **yes**. This repository proves the theorem unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`), via a deterministic specialization of the Conlon–Fox–Pham (2021, `arXiv:2104.14766`) Section 3.2 strategy to $P(x) = x^2$ and $r = 2$, together with a self-contained formalization of DeVos's (2013, `arXiv:1303.3539`) short proof of Kneser's addition theorem.

## Main Theorems

In [`JSP000699/Main.lean`](JSP000699/Main.lean) (re-exported by [`JSP000699.lean`](JSP000699.lean)):

```lean
theorem Erdos843.erdos_843 (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ x ∈ s, 0 < x ∧ IsSquare x ∧ color x = c) ∧ s.sum id = n

theorem Erdos843.erdos_843.variants.finset_roots (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ k ∈ s, 0 < k ∧ color (k ^ 2) = c) ∧ ∑ k ∈ s, k ^ 2 = n
```

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) and [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) verbatim, with private `import verification.SemanticBridge`):

- `JSP000699Audit.ambient_erdos_843_pure_mathlib` / `JSP000699Palomar.ambient_erdos_843_pure_mathlib`
- `JSP000699Audit.ambient_erdos_843_roots_pure_mathlib` / `JSP000699Palomar.ambient_erdos_843_roots_pure_mathlib`

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000699/Kneser.lean` | 1,124 | Self-contained formalization of DeVos's (2013) short proof of Kneser's addition theorem for finite abelian groups, plus cyclic-group consequences (`card_add_ge_half`, `card_nSum_ge`, `sum_list_eq_univ`). |
| `JSP000699/Main.lean` | 2,141 | Subset-sum `lem:modp` and Graham's interval extension lemma, high-density pigeonhole interval lemma, dyadic Chebyshev bound (`prod_prime_ratio_le_pow`), smooth-free residue density in short intervals, quadratic iterated sumset growth (`card_quad_diff_ge`), almost-period double counting and cyclic expansion (`card_subsetSumMod_ge_quarter`), full `ZMod (m²)` coverage, overlapping integer geometric blocks, and proofs of `Erdos843.erdos_843` and `Erdos843.erdos_843.variants.finset_roots`. |
| `JSP000699.lean` | 18 | Umbrella re-export module (`public import JSP000699.Main`). |
| `verification/SemanticBridge.lean` | 59 | Pure-Mathlib bridge theorems plus `#guard_msgs in #print axioms` on all 4 core/bridge declarations. |
| `Challenge.lean` / `Solution.lean` | 53 / 52 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting both pure-Mathlib theorems. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `7ab7791de019c094e5484bf70b524c035c9e575d` (14 tracked files incl. `LICENSE`, tree `3b7b5aa9362d41980595e85f4206b9631c96352b`, PR #1 server-signed merge `2c02b995a3ab13db2cdd77ea479a0457b2d4602f`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000699-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000699 verification.SemanticBridge Challenge Solution
lake env lean --trust=0 -DwarningAsError=true JSP000699/Kneser.lean JSP000699/Main.lean JSP000699.lean verification/SemanticBridge.lean Solution.lean
```

All six target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (4/4 non-Challenge leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`20,781` declarations, `5.76s`), and `nanoda_bin 0.4.17` (`22,089` declarations, `5.33s`).

## Attribution

- **Mathematical sources**:
  - S. A. Burr and P. Erdős, *A Ramsey-type property in additive number theory*, Glasgow Math. J. 27 (1985), 5–10; P. Erdős, *Some of my favourite problems in number theory, combinatorics, and geometry*, Resenhas 2 (1995), 165–186 (tracked as Erdős Problem #843, `https://www.erdosproblems.com/843`).
  - D. Conlon, J. Fox, and H. T. Pham, *Subset sums, completeness and colorings*, [`arXiv:2104.14766`](https://arxiv.org/abs/2104.14766) (2021), Section 3.2 strategy specialized deterministically to $P(x) = x^2$ and $r = 2$.
  - M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, [`arXiv:1303.3539`](https://arxiv.org/abs/1303.3539) (2013), formalized in `JSP000699/Kneser.lean`.
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
