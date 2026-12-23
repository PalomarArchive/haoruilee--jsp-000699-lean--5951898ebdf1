# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000699** (Erdős Problem #843: the squares are Ramsey 2-complete).

## Upstream Lean Libraries

1. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`)
   - License: Apache License 2.0
   - Note: Pure 9-package `mathlib` dependency graph (no `FormalPapers`, `TauCeti`, or `cslib` dependencies).

## Mathematical Sources

- S. A. Burr and P. Erdős, *A Ramsey-type property in additive number theory*, Glasgow Math. J. 27 (1985), 5–10; P. Erdős, *Some of my favourite problems in number theory, combinatorics, and geometry*, Resenhas 2 (1995), 165–186 (tracked as Erdős Problem #843, `https://www.erdosproblems.com/843`).
- D. Conlon, J. Fox, and H. T. Pham, *Subset sums, completeness and colorings*, `arXiv:2104.14766` (2021). Our proof is a self-contained deterministic specialization of the Section 3.2 strategy to $P(x) = x^2$ and $r = 2$, replacing the probabilistic union bound and Lev's lemma with full cyclic coverage via Kneser's theorem and a high-density pigeonhole interval lemma.
- M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, `arXiv:1303.3539` (2013), formalized in `JSP000699/Kneser.lean`.
