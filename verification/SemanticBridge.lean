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

public import JSP000699

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000699 (Erdős Problem #843)

Translates `Erdos843.erdos_843` and `Erdos843.erdos_843.variants.finset_roots` into
completely pure-`Mathlib` statements whose signatures reference zero custom definitions.
-/

@[expose] public section

open Filter

namespace JSP000699Audit

/-- Pure-`Mathlib` statement of Erdős Problem #843 (JSP-000699). -/
theorem ambient_erdos_843_pure_mathlib (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ x ∈ s, 0 < x ∧ IsSquare x ∧ color x = c) ∧ s.sum id = n :=
  Erdos843.erdos_843 color

/-- Equivalent square-root index formulation of Erdős Problem #843 (JSP-000699). -/
theorem ambient_erdos_843_roots_pure_mathlib (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ k ∈ s, 0 < k ∧ color (k ^ 2) = c) ∧ ∑ k ∈ s, k ^ 2 = n :=
  Erdos843.erdos_843.variants.finset_roots color

/-- info: 'Erdos843.erdos_843' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos843.erdos_843

/-- info: 'Erdos843.erdos_843.variants.finset_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos843.erdos_843.variants.finset_roots

/-- info: 'JSP000699Audit.ambient_erdos_843_pure_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_843_pure_mathlib

/-- info: 'JSP000699Audit.ambient_erdos_843_roots_pure_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_843_roots_pure_mathlib

end JSP000699Audit
