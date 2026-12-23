/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Palomar Challenge Specification for JSP-000699 (Erdős Problem #843)

Pure-`Mathlib` statements only (zero imports from `JSP000699` or `verification`).
Matches `erdosproblems.com/843` and `JSP-000699` verbatim: under every two-coloring of
the squares, every sufficiently large natural number is a sum of distinct positive
squares of one color.
-/

@[expose] public section

open Filter

namespace JSP000699Palomar

/-- Pure-`Mathlib` statement of Erdős Problem #843 (JSP-000699): under every two-coloring
of the squares, every sufficiently large natural number is a sum of distinct positive squares
of one color. -/
theorem ambient_erdos_843_pure_mathlib (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ x ∈ s, 0 < x ∧ IsSquare x ∧ color x = c) ∧ s.sum id = n := by
  sorry

/-- Equivalent square-root index formulation of Erdős Problem #843 (JSP-000699). -/
theorem ambient_erdos_843_roots_pure_mathlib (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ k ∈ s, 0 < k ∧ color (k ^ 2) = c) ∧ ∑ k ∈ s, k ^ 2 = n := by
  sorry

end JSP000699Palomar
