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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic
public import JSP000699.Kneser

/-!
# Erdős Problem #843 (JSP-000699): The Squares Are Ramsey 2-Complete

Complete, clean-room, pure-Mathlib proof that under every two-coloring of the squares,
every sufficiently large natural number can be written as a sum of distinct positive squares
of one color.

Our proof is a deterministic specialization of the Conlon–Fox–Pham (2021, *arXiv:2104.14766*)
Section 3.2 strategy to `P(x) = x^2` and `r = 2`, replacing the probabilistic union bound and
Lev's theorem with full cyclic coverage via Kneser's addition theorem (`JSP000699.Kneser`)
and an elementary high-density pigeonhole interval lemma.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace Erdos843

/-! ### Section 1: Subset Sums, Graham's Lemma, and `lem:modp` -/

/-- All subset sums of a finite set of natural numbers. -/
private def subsetSum (A : Finset ℕ) : Finset ℕ :=
  A.powerset.image (fun s => s.sum id)

/-- Subset sums of `A` reduced modulo `m`. -/
private def subsetSumMod (m : ℕ) (A : Finset ℕ) : Finset (ZMod m) :=
  (subsetSum A).image (Nat.cast : ℕ → ZMod m)

private lemma zero_mem_subsetSum (A : Finset ℕ) : 0 ∈ subsetSum A :=
  Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset A, by simp⟩

private lemma subsetSum_mono {A B : Finset ℕ} (h : A ⊆ B) : subsetSum A ⊆ subsetSum B := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans h), rfl⟩

private lemma subsetSumMod_mono {m : ℕ} {A B : Finset ℕ} (h : A ⊆ B) :
    subsetSumMod m A ⊆ subsetSumMod m B :=
  Finset.image_subset_image (subsetSum_mono h)

private lemma zero_mem_subsetSumMod (m : ℕ) (A : Finset ℕ) : (0 : ZMod m) ∈ subsetSumMod m A :=
  Finset.mem_image.mpr ⟨0, zero_mem_subsetSum A, by simp⟩

private lemma subsetSum_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) :
    subsetSum (insert a A) = subsetSum A ∪ (subsetSum A).image (· + a) := by
  ext x
  simp only [subsetSum, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases has : a ∈ s
    · right
      refine ⟨(s.erase a).sum id, ⟨s.erase a, fun y hy => ?_, rfl⟩, ?_⟩
      · have hne : y ≠ a := (Finset.mem_erase.mp hy).1
        exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hy))).resolve_left hne
      · have := Finset.sum_erase_add s id has; simpa [id] using this
    · left
      exact ⟨s, fun y hy => (Finset.mem_insert.mp (hs hy)).resolve_left (fun h => has (h ▸ hy)), rfl⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert a A), rfl⟩
    · refine ⟨insert a s, Finset.insert_subset_insert a hs, ?_⟩
      rw [Finset.sum_insert (fun h => ha (hs h)), id_eq, add_comm]

private lemma subsetSum_union_eq_add {A B : Finset ℕ} (hdisj : Disjoint A B) :
    subsetSum (A ∪ B) = subsetSum A + subsetSum B := by
  ext x
  simp only [subsetSum, Finset.mem_add, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s ∩ A).sum id, ⟨s ∩ A, Finset.inter_subset_right, rfl⟩,
            (s ∩ B).sum id, ⟨s ∩ B, Finset.inter_subset_right, rfl⟩, ?_⟩
    have hun : s = (s ∩ A) ∪ (s ∩ B) := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hy => (Finset.mem_union.mp (hs hy)).imp (⟨hy, ·⟩) (⟨hy, ·⟩),
             fun h => h.elim And.left And.left⟩
    have hd : Disjoint (s ∩ A) (s ∩ B) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    conv_rhs => rw [hun, Finset.sum_union hd]
  · rintro ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, rfl⟩
    have hd : Disjoint s₁ s₂ :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.disjoint_left.mp hdisj (hs₁ h1) (hs₂ h2)
    refine ⟨s₁ ∪ s₂, Finset.union_subset_union hs₁ hs₂, ?_⟩
    exact Finset.sum_union hd

private lemma subsetSumMod_union_eq_add {m : ℕ} {A B : Finset ℕ} (hdisj : Disjoint A B) :
    subsetSumMod m (A ∪ B) = subsetSumMod m A + subsetSumMod m B := by
  rw [subsetSumMod, subsetSum_union_eq_add hdisj]
  ext z
  simp only [subsetSumMod, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, by simp [Nat.cast_add]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by simp [Nat.cast_add]⟩

private lemma subsetSumMod_insert {m a : ℕ} {A : Finset ℕ} (ha : a ∉ A) :
    subsetSumMod m (insert a A) =
      subsetSumMod m A ∪ (subsetSumMod m A).image (· + (a : ZMod m)) := by
  rw [subsetSumMod, subsetSum_insert ha, Finset.image_union, Finset.image_image]
  have hrew : (subsetSum A).image (Nat.cast ∘ (· + a)) =
      (subsetSumMod m A).image (· + (a : ZMod m)) := by
    rw [subsetSumMod, Finset.image_image]
    ext z; simp [Nat.cast_add]
  rw [hrew]; rfl

private lemma subsetSum_le_sum {A : Finset ℕ} {x : ℕ} (hx : x ∈ subsetSum A) :
    x ≤ A.sum id := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hs)

/-- `lem:modp` (Conlon–Fox–Pham): adding `a > 0` increases `|subsetSum A|` by at least
`|subsetSumMod a A|`. -/
private lemma card_subsetSum_insert_ge {a : ℕ} {A : Finset ℕ} (ha_pos : 0 < a) (ha : a ∉ A) :
    (subsetSum A).card + (subsetSumMod a A).card ≤ (subsetSum (insert a A)).card := by
  rw [subsetSum_insert ha]
  have hcard : (subsetSum A ∪ (subsetSum A).image (· + a)).card =
      (subsetSum A).card + ((subsetSum A).image (· + a) \ subsetSum A).card := by
    have := Finset.card_union_add_card_inter (subsetSum A) ((subsetSum A).image (· + a))
    have hsd := Finset.card_sdiff_add_card_inter ((subsetSum A).image (· + a)) (subsetSum A)
    rw [Finset.inter_comm] at hsd; omega
  rw [hcard]
  apply Nat.add_le_add_left
  let fib (r : ZMod a) : Finset ℕ := (subsetSum A).filter (fun x => (x : ZMod a) = r)
  have hfib_ne : ∀ r ∈ subsetSumMod a A, (fib r).Nonempty := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  let f (r : ZMod a) : ℕ :=
    if hr : (fib r).Nonempty then (fib r).max' hr + a else 0
  calc (subsetSumMod a A).card
      ≤ ((subsetSum A).image (· + a) \ subsetSum A).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro r hr
          have hne := hfib_ne r hr
          simp only [f, dite_eq_left hne]
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image]
          have hmem_fib := Finset.max'_mem (fib r) hne
          have ⟨hxm, hxr⟩ := Finset.mem_filter.mp hmem_fib
          refine ⟨⟨(fib r).max' hne, hxm, rfl⟩, ?_⟩
          intro hbad
          have hbad_fib : (fib r).max' hne + a ∈ fib r :=
            Finset.mem_filter.mpr ⟨hbad, by simp [Nat.cast_add, hxr]⟩
          have hle := Finset.le_max' (fib r) _ hbad_fib
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := hfib_ne r₁ hr₁
          have h2 := hfib_ne r₂ hr₂
          simp only [f, dite_eq_left h1, dite_eq_left h2] at heq
          have hc : (((fib r₁).max' h1 + a : ℕ) : ZMod a) = (((fib r₂).max' h2 + a : ℕ) : ZMod a) :=
            congrArg Nat.cast heq
          simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hc
          exact (Finset.mem_filter.mp (Finset.max'_mem (fib r₁) h1)).2.symm.trans
            (hc.trans (Finset.mem_filter.mp (Finset.max'_mem (fib r₂) h2)).2)

/-- Repeated `lem:modp`: if `A ⊆ B` and every `x ∈ B \ A` satisfies `x ≥ L > 0` and
`|(subsetSumMod x A)| = x`, then `|subsetSum B| ≥ (B \ A).card * L`. -/
private lemma card_subsetSum_ge_mul {A B : Finset ℕ} {L : ℕ}
    (hAB : A ⊆ B) (hpos : ∀ x ∈ B \ A, L ≤ x) (hL : 0 < L)
    (hfull : ∀ x ∈ B \ A, (subsetSumMod x A).card = x) :
    (B \ A).card * L ≤ (subsetSum B).card := by
  have haux : ∀ (S : Finset ℕ), (∀ x ∈ S, x ∉ A) → (∀ x ∈ S, L ≤ x) →
      (∀ x ∈ S, (subsetSumMod x A).card = x) →
      S.card * L ≤ (subsetSum (A ∪ S)).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert a S ha ih =>
      intro hdisj hge hfu
      have hdisj' : ∀ x ∈ S, x ∉ A := fun x hx => hdisj x (Finset.mem_insert_of_mem hx)
      have hge' : ∀ x ∈ S, L ≤ x := fun x hx => hge x (Finset.mem_insert_of_mem hx)
      have hfu' : ∀ x ∈ S, (subsetSumMod x A).card = x := fun x hx => hfu x (Finset.mem_insert_of_mem hx)
      have hstep_ih := ih hdisj' hge' hfu'
      have ha_not : a ∉ A ∪ S := by
        simp [Finset.mem_union, hdisj a (Finset.mem_insert_self a S), ha]
      have ha_ge : L ≤ a := hge a (Finset.mem_insert_self a S)
      have ha_pos : 0 < a := lt_of_lt_of_le hL ha_ge
      have hcard_a : a ≤ (subsetSumMod a (A ∪ S)).card :=
        (hfu a (Finset.mem_insert_self a S)).symm.le.trans
          (Finset.card_le_card (subsetSumMod_mono Finset.subset_union_left))
      have hmod := card_subsetSum_insert_ge ha_pos ha_not
      have heq_u : A ∪ insert a S = insert a (A ∪ S) := by ext x; simp
      rw [Finset.card_insert_of_notMem ha, add_mul, one_mul, heq_u]
      omega
  have := haux (B \ A) (fun _ hx => (Finset.mem_sdiff.mp hx).2) hpos hfull
  rwa [Finset.union_sdiff_of_subset hAB] at this

/-- Graham's interval extension lemma (`lem:verysimple`). -/
private lemma subsetSum_extend_interval {A R : Finset ℕ} {lo hi : ℕ}
    (hdisj : Disjoint A R) (hlohi : lo ≤ hi)
    (hcov : ∀ n, lo ≤ n → n ≤ hi → n ∈ subsetSum A)
    (hstep : ∀ r ∈ R, r ≤ hi - lo + 1) :
    ∀ n, lo ≤ n → n ≤ hi + R.sum id → n ∈ subsetSum (A ∪ R) := by
  revert A hi
  induction R using Finset.induction_on with
  | empty =>
    intro A hi _ _ hcov _ n hlo hhi
    simp only [Finset.union_empty, Finset.sum_empty, add_zero] at hhi ⊢
    exact hcov n hlo hhi
  | @insert a R ha ih =>
    intro A hi hdisj hlohi hcov hstep n hlo hhi
    have ha_notA : a ∉ A := Finset.disjoint_left.mp hdisj.symm (Finset.mem_insert_self a R)
    have hdisj' : Disjoint (insert a A) R :=
      Finset.disjoint_left.mpr fun x hx hxR => by
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact ha hxR
        · exact Finset.disjoint_left.mp hdisj hxA (Finset.mem_insert_of_mem hxR)
    have hcov' : ∀ m, lo ≤ m → m ≤ hi + a → m ∈ subsetSum (insert a A) := by
      intro m hmlo hmhi
      rw [subsetSum_insert ha_notA, Finset.mem_union]
      by_cases hm : m ≤ hi
      · exact Or.inl (hcov m hmlo hm)
      · right
        have ha_le : a ≤ hi - lo + 1 := hstep a (Finset.mem_insert_self a R)
        have hlo_sub : lo ≤ m - a := by omega
        have hhi_sub : m - a ≤ hi := by omega
        exact Finset.mem_image.mpr ⟨m - a, hcov (m - a) hlo_sub hhi_sub, Nat.sub_add_cancel (by omega)⟩
    have hstep' : ∀ r ∈ R, r ≤ (hi + a) - lo + 1 := fun r hr => by
      have := hstep r (Finset.mem_insert_of_mem hr); omega
    have hhi' : n ≤ (hi + a) + R.sum id := by
      have hsum : (insert a R).sum id = a + R.sum id := by rw [Finset.sum_insert ha, id_eq]
      omega
    have hun : A ∪ insert a R = insert a A ∪ R := by ext x; simp
    rw [hun]
    exact ih hdisj' (by omega) hcov' hstep' n hlo hhi'

/-- High-density pigeonhole interval lemma (replaces Lev's lemma): if `B₁, B₂ ⊆ [0, L]`
each have size at least `84%` of `L` (`100 * |Bᵢ| ≥ 84 * L`) and `L ≥ 30`, then
`B₁ + B₂` contains every integer in `[⌈0.4 L⌉, ⌊1.6 L⌋]`. -/
private lemma add_contains_interval_of_dense {B₁ B₂ : Finset ℕ} {L : ℕ}
    (hL : 30 ≤ L)
    (hB₁_sub : ∀ x ∈ B₁, x ≤ L) (hB₂_sub : ∀ x ∈ B₂, x ≤ L)
    (hB₁_card : 84 * L ≤ 100 * B₁.card) (hB₂_card : 84 * L ≤ 100 * B₂.card)
    {n : ℕ} (hlo : 4 * L ≤ 10 * n) (hhi : 10 * n ≤ 16 * L) :
    n ∈ B₁ + B₂ := by
  let lo := n - L
  let hi := min n L
  let I := Finset.Icc lo hi
  have hI_card : 4 * L ≤ 10 * I.card := by
    rw [Nat.card_Icc]; dsimp only [lo, hi]; omega
  let S₁ := I ∩ B₁
  let S₂ := I ∩ ((B₂.filter (· ≤ n)).image (n - ·))
  have hB₁_miss : 100 * (I \ S₁).card ≤ 16 * L + 100 := by
    have hsub : I \ S₁ ⊆ Finset.range (L + 1) \ B₁ := fun x hx => by
      have ⟨hxI, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hxhi := (Finset.mem_Icc.mp hxI).2
      have hxL : x ≤ L := le_trans hxhi (min_le_right n L)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun h => hxnot (Finset.mem_inter.mpr ⟨hxI, h⟩)⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.range (L + 1) \ B₁).card = L + 1 - B₁.card := by
      rw [Finset.card_sdiff_of_subset (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB₁_sub x hx))),
          Finset.card_range]
    omega
  have hB₂_miss : 100 * (I \ S₂).card ≤ 16 * L + 100 := by
    have hsub : I \ S₂ ⊆ (Finset.range (L + 1) \ B₂).image (n - ·) := fun x hx => by
      have ⟨hxI, hxnot⟩ := Finset.mem_sdiff.mp hx
      have ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxI
      have hxn : x ≤ n := le_trans hxhi (min_le_left n L)
      have hnxL : n - x ≤ L := by dsimp only [lo] at hxlo; omega
      refine Finset.mem_image.mpr ⟨n - x, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
        Nat.sub_sub_self hxn⟩
      intro hmem
      exact hxnot (Finset.mem_inter.mpr ⟨hxI, Finset.mem_image.mpr
        ⟨n - x, Finset.mem_filter.mpr ⟨hmem, Nat.sub_le n x⟩, Nat.sub_sub_self hxn⟩⟩)
    have h1 : (I \ S₂).card ≤ (Finset.range (L + 1) \ B₂).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (Finset.range (L + 1) \ B₂).card = L + 1 - B₂.card := by
      rw [Finset.card_sdiff_of_subset (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB₂_sub x hx))),
          Finset.card_range]
    omega
  have hmeet : (S₁ ∩ S₂).Nonempty := by
    by_contra he
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    have hI_cov : I ⊆ (I \ S₁) ∪ (I \ S₂) := fun x hx => by
      by_cases h1 : x ∈ S₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp hdisj h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h1⟩)
    have hc := (Finset.card_le_card hI_cov).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨u, hu⟩ := hmeet
  have ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
  have huB₁ : u ∈ B₁ := (Finset.mem_inter.mp hu1).2
  obtain ⟨v, hv_filt, hvu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu2).2
  have ⟨hvB₂, hvn⟩ := Finset.mem_filter.mp hv_filt
  exact Finset.mem_add.mpr ⟨u, huB₁, v, hvB₂, by omega⟩

/-! ### Section 2: Dyadic Chebyshev Bound (`φ(M) / M ≥ 1 / (2 e^8 J^8)`) -/

private lemma rprod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hfg_a := hfg a (Finset.mem_insert_self a s)
    have hf_s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfg_a
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hf_s (hf_a.trans hfg_a)

private lemma rsum_biUnion_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma sum_harmonic_le_one_add_log {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    have hI : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    have hstep : (1 : ℝ) / ((J + 1 : ℕ) : ℝ) ≤ Real.log ((J + 1 : ℕ) : ℝ) - Real.log (J : ℝ) := by
      have h1 : Real.log ((J : ℝ) / ((J + 1 : ℕ) : ℝ)) ≤ (J : ℝ) / ((J + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hJpos (by positivity))
      rw [Real.log_div hJpos.ne' (by positivity)] at h1
      have heq : (J : ℝ) / ((J + 1 : ℕ) : ℝ) - 1 = -(1 / ((J + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

/-- Self-contained dyadic Chebyshev bound: `∏_{p ≤ 2^(J+1)} p / (p - 1) ≤ 2 · e^8 · J^8`. -/
private lemma prod_prime_ratio_le_pow {J : ℕ} (hJ : 1 ≤ J) :
    ∏ p ∈ (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * Real.exp 8 * (J : ℝ) ^ 8 := by
  let S := (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime
  have h2mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have : 2 ≤ 2 ^ (J + 1) := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega), Nat.prime_two⟩
  have hsplit := Finset.mul_prod_erase S (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) h2mem
  have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [← hsplit, h2val]
  have hodd_le : ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) := by
    calc ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ p ∈ S.erase 2, Real.exp (2 / (p : ℝ)) := by
          refine rprod_le_prod (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le
            exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp1]; ring
          have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          rw [h1]
          linarith [Real.add_one_le_exp (2 / (p : ℝ))]
      _ = Real.exp (∑ p ∈ S.erase 2, 2 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hcov : S.erase 2 ⊆ (Finset.Icc 1 J).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hple : p ≤ 2 ^ (J + 1) := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1; omega
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    let j := Nat.log 2 (p - 1)
    have hj_ge1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hj_leJ : j ≤ J := by
      have hlt : p - 1 < 2 ^ (J + 1) := by omega
      have := Nat.log_lt_of_lt_pow (by omega : p - 1 ≠ 0) hlt; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_ge1, hj_leJ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩⟩
    · have hpow := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      change 2 ^ j ≤ p - 1 at hpow; omega
    · have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      change p - 1 < 2 ^ (j + 1) at hpow; omega
  have hdyadic : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdenom_pos : 0 < (2 : ℝ) ^ j * (j : ℝ) * Real.log 2 := by positivity
    have hsum_log : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (j + 1) * Real.log 4 := by
      have hsub : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
          (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime := fun p hp => by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp h1).2; omega), h2⟩
      have h1 : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
          ∑ p ∈ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      have h2 : ∑ p ∈ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) =
          Real.log (primorial (2 ^ (j + 1)) : ℝ) := by
        rw [primorial, Nat.cast_prod, Real.log_prod fun p hp =>
          by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero]
      have h3 : (primorial (2 ^ (j + 1)) : ℝ) ≤ (4 : ℝ) ^ (2 ^ (j + 1)) := by
        exact_mod_cast primorial_le_four_pow (2 ^ (j + 1))
      have h4 : Real.log (primorial (2 ^ (j + 1)) : ℝ) ≤ Real.log ((4 : ℝ) ^ (2 ^ (j + 1))) :=
        Real.log_le_log (by exact_mod_cast primorial_pos _) h3
      rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h4
      exact (h1.trans_eq h2).trans h4
    calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_gt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hpr_gt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hp_gt
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hpr_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hlogp : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
            rw [← Real.log_pow]
            exact Real.log_le_log h2j_pos hpr_gt.le
          rw [div_le_div_iff₀ hpr_pos hdenom_pos]
          have hmul1 : (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2) ≤ (p : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul hpr_gt.le hlogp (by positivity) hpr_pos.le
          linarith
      _ = (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
            ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) := (Finset.sum_div _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (j + 1) * Real.log 4) / ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hsum_log hdenom_pos.le
      _ = 4 / (j : ℝ) := by
          have hl4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [hl4, pow_succ]
          field_simp [hlog2_pos.ne', (by positivity : (2 : ℝ) ^ j ≠ 0),
            (by exact_mod_cast (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
          ring
  have hsum_le : ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ) ≤ 4 + 4 * Real.log (J : ℝ) := by
    calc ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 J).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          rsum_biUnion_le _ _ fun _ => by positivity
      _ ≤ ∑ j ∈ Finset.Icc 1 J, 4 / (j : ℝ) := Finset.sum_le_sum hdyadic
      _ = 4 * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (1 + Real.log (J : ℝ)) := mul_le_mul_of_nonneg_left (sum_harmonic_le_one_add_log hJ) (by norm_num)
      _ = 4 + 4 * Real.log (J : ℝ) := by ring
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hexp_eq : Real.exp (2 * (4 + 4 * Real.log (J : ℝ))) = Real.exp 8 * (J : ℝ) ^ 8 := by
    have : 2 * (4 + 4 * Real.log (J : ℝ)) = 8 + (8 : ℕ) * Real.log (J : ℝ) := by push_cast; ring
    rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_log hJpos]
  calc 2 * ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1)
      ≤ 2 * Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) := by linarith
    _ ≤ 2 * Real.exp (2 * (4 + 4 * Real.log (J : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = 2 * Real.exp 8 * (J : ℝ) ^ 8 := by rw [hexp_eq]; ring

private lemma primorial_totient_eq (m : ℕ) :
    ((primorial m).totient : ℝ) / (primorial m : ℝ) =
      ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ) := by
  let S := (Finset.range (m + 1)).filter Nat.Prime
  have hsqf : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have htot : (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert q T hq ih =>
        intro hT
        have hqp : q.Prime := hT q (Finset.mem_insert_self q T)
        have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
          Nat.coprime_prod_right_iff.mpr fun p hp =>
            (Nat.coprime_primes hqp (hT' p hp)).mpr (fun h => hq (h ▸ hp))
        rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.totient_mul hcop,
            Nat.totient_prime hqp, ih hT']
    exact haux S hsqf
  change ((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
    ∏ p ∈ S, ((p : ℝ) - 1) / (p : ℝ)
  rw [htot, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (hsqf p hp).one_lt.le, Nat.cast_one]

/-- Choose a constant `J ≥ 2` such that `w = 2^(J+1)` satisfies our Kneser threshold:
`2^(J+1) > 512 * (61440 * 2 * e^8 * J^8)^4`. -/
private lemma exists_good_J :
    ∃ J : ℕ, 2 ≤ J ∧
      (512 : ℝ) * ((61440 : ℝ) * (2 * Real.exp 8 * (J : ℝ) ^ 8)) ^ 4 < (2 : ℝ) ^ (J + 1) := by
  let K : ℝ := 512 * (61440 * 2 * Real.exp 8) ^ 4
  have hK : 0 < K := by positivity
  have hlim : Tendsto (fun J : ℕ => ((J : ℝ) ^ 32) / (2 : ℝ) ^ J) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 32 (by norm_num : (1 : ℝ) < 2)
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 / K))
  obtain ⟨J, hJ2, hJlt⟩ := (Filter.eventually_ge_atTop 2 |>.and hev).exists
  refine ⟨J, hJ2, ?_⟩
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have h1 : (J : ℝ) ^ 32 < (2 / K) * (2 : ℝ) ^ J := (div_lt_iff₀ h2J).mp hJlt
  have heq : (512 : ℝ) * ((61440 : ℝ) * (2 * Real.exp 8 * (J : ℝ) ^ 8)) ^ 4 = K * (J : ℝ) ^ 32 := by
    dsimp only [K]; ring
  rw [heq, pow_succ]
  have h2 := mul_lt_mul_of_pos_left h1 hK
  have hcancel : K * (2 / K * (2 : ℝ) ^ J) = (2 : ℝ) ^ J * 2 := by field_simp [hK.ne']
  rw [hcancel] at h2
  exact h2

/-! ### Section 3: Density of `M`-Coprime Integers in `[x, x + x/16)` -/

private lemma card_coprime_Ico_ge {M a L : ℕ} (hM : 0 < M) :
    (L / M) * M.totient ≤ ((Finset.Ico a (a + L)).filter (fun y => y.Coprime M)).card := by
  let k := L / M
  have hkM : k * M ≤ L := Nat.div_mul_le_self L M
  have hsub : (Finset.range k).biUnion
      (fun j => (Finset.Ico (a + j * M) (a + (j + 1) * M)).filter (fun y => y.Coprime M)) ⊆
      (Finset.Ico a (a + L)).filter (fun y => y.Coprime M) := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    have ⟨hym, hyc⟩ := Finset.mem_filter.mp hyj
    have ⟨hy1, hy2⟩ := Finset.mem_Ico.mp hym
    have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
    have hbound : (j + 1) * M ≤ L := (Nat.mul_le_mul_right M hjk).trans hkM
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hyc⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (fun j => (Finset.Ico (a + j * M) (a + (j + 1) * M)).filter (fun y => y.Coprime M)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hy1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hy2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * M ≤ j₂ * M := Nat.mul_le_mul_right M hlt; omega
    · have : (j₂ + 1) * M ≤ j₁ * M := Nat.mul_le_mul_right M hgt; omega
  have hblock : ∀ j ∈ Finset.range k,
      ((Finset.Ico (a + j * M) (a + (j + 1) * M)).filter (fun y => y.Coprime M)).card = M.totient := by
    intro j _
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun y _ => y % M) ?_ ?_ ?_
    · intro y hy
      have hyc := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hM), ?_⟩
      have hgcd : Nat.gcd (y % M) M = Nat.gcd y M := Nat.ModEq.gcd_eq (Nat.mod_modEq y M)
      rw [Nat.Coprime, Nat.gcd_comm, hgcd]; exact hyc
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hy₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hy₂).1
      have hlen : a + (j + 1) * M = a + j * M + M := by ring
      rw [hlen] at h1 h2
      have hdiff : y₁ ≡ y₂ [MOD M] := heq
      rcases le_total y₁ y₂ with hle | hle
      · have hd : M ∣ y₂ - y₁ := (Nat.modEq_iff_dvd' hle).mp hdiff
        have hlt : y₂ - y₁ < M := by omega
        have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
      · have hd : M ∣ y₁ - y₂ := (Nat.modEq_iff_dvd' hle).mp hdiff.symm
        have hlt : y₁ - y₂ < M := by omega
        have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
    · intro r hr
      have ⟨hrm, hrc⟩ := Finset.mem_filter.mp hr
      have hrlt : r < M := Finset.mem_range.mp hrm
      let b := a + j * M
      let q := b / M
      let y := if r < b % M then (q + 1) * M + r else q * M + r
      have hbq : b = q * M + b % M := by
        have h := Nat.div_add_mod b M
        dsimp only [q]
        rw [mul_comm] at h
        exact h.symm
      have hy_mem : y ∈ Finset.Ico b (b + M) := by
        have hbm : b % M < M := Nat.mod_lt b hM
        rw [Finset.mem_Ico]
        dsimp only [y]
        split_ifs with h
        · constructor <;> [nlinarith only [hbq, hbm, hrlt, h]; nlinarith only [hbq, hbm, hrlt, h]]
        · constructor <;> [omega; omega]
      have hy_mod : y % M = r := by
        dsimp only [y]
        split_ifs <;> simp [Nat.add_mod, Nat.mod_eq_of_lt hrlt]
      have hy_cop : y.Coprime M := by
        have hgcd : Nat.gcd y M = Nat.gcd r M :=
          Nat.ModEq.gcd_eq (a := y) (b := r) (m := M)
            (by change y % M = r % M; rw [hy_mod, Nat.mod_eq_of_lt hrlt])
        rw [Nat.Coprime, hgcd]; exact hrc.symm
      have hlen : a + (j + 1) * M = b + M := by dsimp only [b]; ring
      exact ⟨y, Finset.mem_filter.mpr ⟨hlen ▸ hy_mem, hy_cop⟩, hy_mod⟩
  calc k * M.totient
      = ∑ _ ∈ Finset.range k, M.totient := by simp
    _ = ∑ j ∈ Finset.range k,
          ((Finset.Ico (a + j * M) (a + (j + 1) * M)).filter (fun y => y.Coprime M)).card :=
        Finset.sum_congr rfl fun j hj => (hblock j hj).symm
    _ = ((Finset.range k).biUnion
          (fun j => (Finset.Ico (a + j * M) (a + (j + 1) * M)).filter (fun y => y.Coprime M))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-! ### Section 4: Quadratic Iterated Sumset Growth (`lem:iterated-sum-growth` for `P(t) = t^2`) -/

/-- For `T ⊆ [x, x + x/16)` with `|T| ≥ α x` (`0 < α ≤ 1/2`), `x ≤ m < 2x`, and `x` large
enough relative to `α`, the symmetric iterated sumset `B = (T² + T²) - (T² + T²)` in `ZMod (m²)`
satisfies `0 ∈ B` and `|B| ≥ (α⁴ / 512) * m²`. -/
private lemma card_quad_diff_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {x m : ℕ} {T : Finset ℕ}
    (hx_big : (1024 : ℝ) / α ^ 2 ≤ (x : ℝ))
    (hT_sub : ∀ t ∈ T, x ≤ t ∧ t < x + x / 16)
    (hT_card : α * (x : ℝ) ≤ (T.card : ℝ))
    (hmx : x ≤ m) (hmx2 : m < 2 * x) :
    let Tsq : Finset (ZMod (m ^ 2)) := T.image (fun t => ((t ^ 2 : ℕ) : ZMod (m ^ 2)))
    let B : Finset (ZMod (m ^ 2)) := (Tsq + Tsq) - (Tsq + Tsq)
    (0 : ZMod (m ^ 2)) ∈ B ∧ (α ^ 4 / 512) * ((m ^ 2 : ℕ) : ℝ) ≤ (B.card : ℝ) := by
  intro Tsq B
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (by positivity) hx_big
    exact_mod_cast this
  have hm_pos : 0 < m := lt_of_lt_of_le hx_pos hmx
  have hT_card_ge8 : 8 ≤ T.card := by
    have hα_ge : (1024 : ℝ) ≤ α ^ 2 * (x : ℝ) := by
      have := mul_le_mul_of_nonneg_right hx_big (sq_nonneg α)
      have hc : (1024 : ℝ) / α ^ 2 * α ^ 2 = 1024 := by field_simp [hα0.ne']
      linarith
    have h1 : (8 : ℝ) ≤ α * (x : ℝ) := by nlinarith
    exact_mod_cast h1.trans hT_card
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hB0 : (0 : ZMod (m ^ 2)) ∈ B := by
    obtain ⟨t, ht⟩ := hT_ne
    have hts : ((t ^ 2 : ℕ) : ZMod (m ^ 2)) ∈ Tsq := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact Finset.mem_sub.mpr ⟨_, Finset.mem_add.mpr ⟨_, hts, _, hts, rfl⟩,
      _, Finset.mem_add.mpr ⟨_, hts, _, hts, rfl⟩, sub_self _⟩
  refine ⟨hB0, ?_⟩
  -- Sort T into a strictly increasing list xs of length ℓ = T.card
  let xs : List ℕ := T.sort (· ≤ ·)
  let ℓ : ℕ := T.card
  have hxs_len : xs.length = ℓ := Finset.length_sort (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) :=
    ((T.pairwise_sort (· ≤ ·)).and (T.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hxs_mem : ∀ i (hi : i < ℓ), xs[i]'(hxs_len.symm ▸ hi) ∈ T := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hxs_mono : ∀ i j (hi : i < ℓ) (hj : j < ℓ), i < j →
      xs[i]'(hxs_len.symm ▸ hi) < xs[j]'(hxs_len.symm ▸ hj) := fun i j hi hj hij =>
    List.pairwise_iff_getElem.mp hxs_sorted i j (hxs_len.symm ▸ hi) (hxs_len.symm ▸ hj) hij
  have hxs_step : ∀ i j (hi : i < ℓ) (hj : j < ℓ), i ≤ j →
      xs[i]'(hxs_len.symm ▸ hi) + (j - i) ≤ xs[j]'(hxs_len.symm ▸ hj) := by
    intro i j hi hj hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; simp
    | succ j ih =>
      by_cases h : i = j + 1
      · subst h; simp
      · have hij' : i ≤ j := by omega
        have hj' : j < ℓ := by omega
        have h1 := ih hj' hij'
        have h2 := hxs_mono j (j + 1) hj' hj (by omega)
        omega
  -- Consecutive gaps g(i) = xs[i+1] - xs[i] for i ∈ range (ℓ - 1)
  let gap (i : ℕ) : ℕ :=
    if h : i + 1 < ℓ then xs[i + 1]'(hxs_len.symm ▸ h) - xs[i]'(hxs_len.symm ▸ by omega) else 0
  have hgap_pos : ∀ i ∈ Finset.range (ℓ - 1), 1 ≤ gap i := fun i hi => by
    have hilt : i + 1 < ℓ := by have := Finset.mem_range.mp hi; omega
    simp only [gap, dite_eq_left hilt]
    have := hxs_mono i (i + 1) (by omega) hilt (by omega)
    omega
  have hgap_sum : ∑ i ∈ Finset.range (ℓ - 1), gap i < x := by
    have hℓ8 : 8 ≤ ℓ := hT_card_ge8
    have htele : ∀ k : ℕ, (hk : k ≤ ℓ - 1) →
        ∑ i ∈ Finset.range k, gap i =
          xs[k]'(hxs_len.symm ▸ by omega) - xs[0]'(hxs_len.symm ▸ by omega) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk1 : k + 1 < ℓ := by have := hT_card_ge8; change 8 ≤ ℓ at this; omega
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [gap, dite_eq_left hk1]
        have h0k := hxs_step 0 k (by omega) (by omega) (Nat.zero_le k)
        have hkk1 := hxs_mono k (k + 1) (by omega) hk1 (by omega)
        omega
    rw [htele (ℓ - 1) le_rfl]
    have hhi := (hT_sub _ (hxs_mem (ℓ - 1) (by omega))).2
    have hlo := (hT_sub _ (hxs_mem 0 (by omega))).1
    omega
  -- Bound gmax = 2 * x / ℓ: at most (ℓ - 1)/2 gaps exceed gmax
  let gmax : ℕ := 2 * x / ℓ
  have hgmax_pos : 1 ≤ gmax := by
    have hℓ_le_x : ℓ ≤ x := by
      have hsub : T ⊆ Finset.Ico x (x + x / 16) := fun t ht => Finset.mem_Ico.mpr (hT_sub t ht)
      have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; omega
    exact Nat.div_pos (by omega) (by omega)
  let small := (Finset.range (ℓ - 1)).filter (fun i => gap i ≤ gmax)
  let big := (Finset.range (ℓ - 1)).filter (fun i => gmax < gap i)
  have hbig_card : 2 * big.card ≤ ℓ := by
    have h1 : big.card * (gmax + 1) ≤ ∑ i ∈ big, gap i := by
      calc big.card * (gmax + 1) = ∑ _ ∈ big, (gmax + 1) := by simp
        _ ≤ ∑ i ∈ big, gap i := Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; omega
    have h2 : ∑ i ∈ big, gap i ≤ ∑ i ∈ Finset.range (ℓ - 1), gap i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : 2 * x < ℓ * (gmax + 1) := by
      have := Nat.div_add_mod (2 * x) ℓ
      have := Nat.mod_lt (2 * x) (by omega : 0 < ℓ)
      dsimp only [gmax]; nlinarith
    nlinarith
  have hsmall_card : ℓ - 1 - ℓ / 2 ≤ small.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (ℓ - 1)) (p := fun i => gap i ≤ gmax)
    have heq : (Finset.range (ℓ - 1)).filter (fun i => ¬ gap i ≤ gmax) = big := by
      ext i; simp [big]
    rw [heq, Finset.card_range] at hpart
    change small.card + big.card = ℓ - 1 at hpart
    omega
  -- Pigeonhole on gap values y ∈ Icc 1 gmax
  have hsmall_maps : ∀ i ∈ small, gap i ∈ Finset.Icc 1 gmax := fun i hi =>
    Finset.mem_Icc.mpr ⟨hgap_pos i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨y₁, hy₁_mem, hy₁_card⟩ : ∃ y ∈ Finset.Icc 1 gmax,
      small.card ≤ gmax * (small.filter (fun i => gap i = y)).card := by
    by_contra hall; push Not at hall
    have hsum : ∑ y ∈ Finset.Icc 1 gmax, (small.filter (fun i => gap i = y)).card = small.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨gap i, hsmall_maps i hi, hi, rfl⟩⟩
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hlt : gmax * small.card < gmax * small.card := by
      calc gmax * small.card
          = ∑ _ ∈ Finset.Icc 1 gmax, small.card := by simp [Nat.card_Icc]
        _ > ∑ y ∈ Finset.Icc 1 gmax, gmax * (small.filter (fun i => gap i = y)).card :=
            Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hgmax_pos⟩⟩ hall
        _ = gmax * ∑ y ∈ Finset.Icc 1 gmax, (small.filter (fun i => gap i = y)).card :=
            (Finset.mul_sum _ _ _).symm
        _ = gmax * small.card := by rw [hsum]
    exact lt_irrefl _ hlt
  have hy₁_pos : 1 ≤ y₁ := (Finset.mem_Icc.mp hy₁_mem).1
  have hy₁_le : y₁ ≤ gmax := (Finset.mem_Icc.mp hy₁_mem).2
  let J₁ : Finset ℕ := small.filter (fun i => gap i = y₁)
  -- Define I₀ (indices spaced by 4 * y₁) and F(i₀, i₁) = xs[i₀]² + (xs[i₁ + 1]² - xs[i₁]²)
  let step : ℕ := 4 * y₁
  let k₀ : ℕ := (ℓ - 1) / step + 1
  let I₀ : Finset ℕ := (Finset.range k₀).image (· * step)
  have hI₀_card : I₀.card = k₀ := by
    dsimp only [I₀]
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < step) h),
        Finset.card_range]
  have hI₀_lt : ∀ i ∈ I₀, i < ℓ := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjlt : j < k₀ := Finset.mem_range.mp hj
    have hjle : j ≤ (ℓ - 1) / step := by dsimp only [k₀] at hjlt; omega
    have := (Nat.mul_le_mul_right step hjle).trans (Nat.div_mul_le_self (ℓ - 1) step)
    omega
  -- Real map F_nat(i₀, i₁) = xs[i₀]² + (2 * y₁ * xs[i₁] + y₁²)
  let Fnat (p : ℕ × ℕ) : ℕ :=
    if h : p.1 < ℓ ∧ p.2 < ℓ then
      (xs[p.1]'(hxs_len.symm ▸ h.1)) ^ 2 + (2 * y₁ * xs[p.2]'(hxs_len.symm ▸ h.2) + y₁ ^ 2)
    else 0
  have hJ₁_lt : ∀ i ∈ J₁, i + 1 < ℓ := fun i hi => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega
  have hJ₁_eq : ∀ i (hi : i ∈ J₁), xs[i + 1]'(hxs_len.symm ▸ hJ₁_lt i hi) =
      xs[i]'(hxs_len.symm ▸ by have := hJ₁_lt i hi; omega) + y₁ := fun i hi => by
    have hg : gap i = y₁ := (Finset.mem_filter.mp hi).2
    have hlt := hJ₁_lt i hi
    simp only [gap, dite_eq_left hlt] at hg
    have hmono := hxs_mono i (i + 1) (by omega) hlt (by omega)
    omega
  -- Show Fnat maps I₀ ×ˢ J₁ injectively into [x², x² + m² - 1]
  have hF_range : ∀ p ∈ I₀ ×ˢ J₁, x ^ 2 ≤ Fnat p ∧ Fnat p < x ^ 2 + m ^ 2 := by
    intro ⟨i₀, i₁⟩ hp
    have hi₀ := hI₀_lt i₀ (Finset.mem_product.mp hp).1
    have hi₁_lt := hJ₁_lt i₁ (Finset.mem_product.mp hp).2
    have hi₁ : i₁ < ℓ := by omega
    simp only [Fnat, dite_eq_left (And.intro hi₀ hi₁)]
    have h0b := hT_sub _ (hxs_mem i₀ hi₀)
    have h1b := hT_sub _ (hxs_mem i₁ hi₁)
    constructor
    · nlinarith only [h0b.1]
    · -- y₁ ≤ gmax ≤ 2 / α; x ≥ 1024 / α² ≥ 256 * y₁²
      have hx_ge1_r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos
      have hy₁_real : (y₁ : ℝ) ≤ 2 / α := by
        have h1 : (y₁ : ℝ) ≤ (2 * x : ℝ) / (ℓ : ℝ) := by
          have : y₁ * ℓ ≤ 2 * x := (Nat.mul_le_mul_right ℓ hy₁_le).trans (Nat.div_mul_le_self (2 * x) ℓ)
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ))]; exact_mod_cast this
        have h2 : (2 * x : ℝ) / (ℓ : ℝ) ≤ 2 / α := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ)) hα0]
          nlinarith only [hT_card]
        exact h1.trans h2
      have hα_pos_x : (4 : ℝ) * y₁ * x + y₁ ^ 2 < (1 / 2 : ℝ) * x ^ 2 := by
        have hsq : (y₁ : ℝ) ^ 2 ≤ 4 / α ^ 2 := by
          calc (y₁ : ℝ) ^ 2 ≤ (2 / α) ^ 2 := pow_le_pow_left₀ (by positivity) hy₁_real 2
            _ = 4 / α ^ 2 := by ring
        have h2_4 : (2 : ℝ) / α ≤ 4 / α ^ 2 := by
          rw [div_le_div_iff₀ hα0 (sq_pos_of_pos hα0)]; nlinarith only [hα0, hα1]
        have h4x : (4 : ℝ) / α ^ 2 ≤ (x : ℝ) / 256 := by
          rw [show (4 : ℝ) / α ^ 2 = (1024 / α ^ 2) / 256 by ring]
          linarith only [hx_big]
        have hxy : (4 : ℝ) * y₁ ≤ (1 / 4 : ℝ) * x := by linarith only [hy₁_real, h2_4, h4x]
        have hy2 : (y₁ : ℝ) ^ 2 < (1 / 4 : ℝ) * x ^ 2 := by
          nlinarith only [hsq, h4x, hx_ge1_r]
        nlinarith only [hxy, hy2, hx_ge1_r]
      have h0b_r : (xs[i₀]'(hxs_len.symm ▸ hi₀) : ℝ) < (17 / 16 : ℝ) * x := by
        have h1 : xs[i₀]'(hxs_len.symm ▸ hi₀) < x + x / 16 := h0b.2
        have h1r : ((xs[i₀]'(hxs_len.symm ▸ hi₀) : ℕ) : ℝ) < ((x + x / 16 : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h2 : ((x + x / 16 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * x := by
          have : 16 * (x / 16) ≤ x := Nat.mul_div_le x 16
          have : (16 : ℝ) * (x / 16 : ℕ) ≤ x := by exact_mod_cast this
          push_cast; linarith
        exact lt_of_lt_of_le h1r h2
      have h1b_r : (xs[i₁]'(hxs_len.symm ▸ hi₁) : ℝ) < 2 * x := by
        have h1 : xs[i₁]'(hxs_len.symm ▸ hi₁) < x + x / 16 := h1b.2
        have : (x + x / 16 : ℕ) ≤ 2 * x := by omega
        exact_mod_cast lt_of_lt_of_le h1 this
      have hxm_r : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmx
      let a0 : ℝ := ((xs[i₀]'(hxs_len.symm ▸ hi₀) : ℕ) : ℝ)
      let a1 : ℝ := ((xs[i₁]'(hxs_len.symm ▸ hi₁) : ℕ) : ℝ)
      have htot : a0 ^ 2 + (2 * (y₁ : ℝ) * a1 + (y₁ : ℝ) ^ 2) < (x : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
        have hsq0 : a0 ^ 2 < (289 / 256 : ℝ) * (x : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ h0b_r (by positivity : 0 ≤ a0) (by norm_num : 2 ≠ 0)
          linarith only [this]
        have hterm1 : 2 * (y₁ : ℝ) * a1 ≤ 4 * (y₁ : ℝ) * x := by
          have hy_nn : (0 : ℝ) ≤ (y₁ : ℝ) := Nat.cast_nonneg y₁
          nlinarith only [h1b_r, hy_nn]
        have hm2_ge : (x : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
          nlinarith only [hxm_r, hx_ge1_r]
        nlinarith only [hsq0, hterm1, hα_pos_x, hm2_ge, hx_ge1_r]
      have hcast : ((xs[i₀]'(hxs_len.symm ▸ hi₀) ^ 2 +
          (2 * y₁ * xs[i₁]'(hxs_len.symm ▸ hi₁) + y₁ ^ 2) : ℕ) : ℝ) < ((x ^ 2 + m ^ 2 : ℕ) : ℝ) := by
        dsimp only [a0, a1] at htot
        push_cast
        exact htot
      exact Nat.cast_lt.mp hcast
  -- Lexicographic injectivity on I₀ ×ˢ J₁
  have hF_inj : Set.InjOn (fun p => (Fnat p : ZMod (m ^ 2))) ((I₀ ×ˢ J₁ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨i₀, i₁⟩ hp ⟨j₀, j₁⟩ hq heq
    have hfp := hF_range ⟨i₀, i₁⟩ hp
    have hfq := hF_range ⟨j₀, j₁⟩ hq
    have hnat_eq : Fnat ⟨i₀, i₁⟩ = Fnat ⟨j₀, j₁⟩ := by
      rcases le_total (Fnat ⟨i₀, i₁⟩) (Fnat ⟨j₀, j₁⟩) with hle | hle
      · have hd : m ^ 2 ∣ Fnat ⟨j₀, j₁⟩ - Fnat ⟨i₀, i₁⟩ := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]; exact heq.symm
        have hlt : Fnat ⟨j₀, j₁⟩ - Fnat ⟨i₀, i₁⟩ < m ^ 2 := by omega
        have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
      · have hd : m ^ 2 ∣ Fnat ⟨i₀, i₁⟩ - Fnat ⟨j₀, j₁⟩ := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]; exact heq
        have hlt : Fnat ⟨i₀, i₁⟩ - Fnat ⟨j₀, j₁⟩ < m ^ 2 := by omega
        have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
    have hi₀ := hI₀_lt i₀ (Finset.mem_product.mp hp).1
    have hj₀ := hI₀_lt j₀ (Finset.mem_product.mp hq).1
    have hi₁ : i₁ < ℓ := by have := hJ₁_lt i₁ (Finset.mem_product.mp hp).2; omega
    have hj₁ : j₁ < ℓ := by have := hJ₁_lt j₁ (Finset.mem_product.mp hq).2; omega
    simp only [Fnat, dite_eq_left (And.intro hi₀ hi₁), dite_eq_left (And.intro hj₀ hj₁)] at hnat_eq
    have h0_eq : i₀ = j₀ := by
      by_contra hne
      obtain ⟨a, _, hab⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
      obtain ⟨a', _, hab'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hq).1
      have hord : ∀ (u v : ℕ) (hu : u < ℓ) (hv : v < ℓ) (w₁ w₂ : ℕ) (hw₁ : w₁ < ℓ) (hw₂ : w₂ < ℓ),
          u + step ≤ v →
          (xs[u]'(hxs_len.symm ▸ hu)) ^ 2 + (2 * y₁ * xs[w₁]'(hxs_len.symm ▸ hw₁) + y₁ ^ 2) <
          (xs[v]'(hxs_len.symm ▸ hv)) ^ 2 + (2 * y₁ * xs[w₂]'(hxs_len.symm ▸ hw₂) + y₁ ^ 2) := by
        intro u v hu hv w₁ w₂ hw₁ hw₂ huv
        have hxu_le := hxs_step u v hu hv (by omega)
        have hxu_ge := (hT_sub _ (hxs_mem u hu)).1
        have hw1_hi := (hT_sub _ (hxs_mem w₁ hw₁)).2
        have hw1_lt : xs[w₁]'(hxs_len.symm ▸ hw₁) < 2 * xs[u]'(hxs_len.symm ▸ hu) := by omega
        have hsq : (xs[u]'(hxs_len.symm ▸ hu) + 4 * y₁) ^ 2 ≤ (xs[v]'(hxs_len.symm ▸ hv)) ^ 2 :=
          Nat.pow_le_pow_left (by change xs[u]'(hxs_len.symm ▸ hu) + step ≤ _; omega) 2
        have hexp : (xs[u]'(hxs_len.symm ▸ hu) + 4 * y₁) ^ 2 =
            (xs[u]'(hxs_len.symm ▸ hu)) ^ 2 + 8 * y₁ * xs[u]'(hxs_len.symm ▸ hu) + 16 * y₁ ^ 2 := by ring
        have hmid : 2 * y₁ * xs[w₁]'(hxs_len.symm ▸ hw₁) < 8 * y₁ * xs[u]'(hxs_len.symm ▸ hu) := by
          have hm1 : 2 * y₁ * xs[w₁]'(hxs_len.symm ▸ hw₁) < 2 * y₁ * (2 * xs[u]'(hxs_len.symm ▸ hu)) :=
            Nat.mul_lt_mul_of_pos_left hw1_lt (by omega)
          have hm2 : 4 * y₁ * xs[u]'(hxs_len.symm ▸ hu) < 8 * y₁ * xs[u]'(hxs_len.symm ▸ hu) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have hm3 : 2 * y₁ * (2 * xs[u]'(hxs_len.symm ▸ hu)) = 4 * y₁ * xs[u]'(hxs_len.symm ▸ hu) := by ring
          omega
        have hsq' : (xs[u]'(hxs_len.symm ▸ hu)) ^ 2 + 8 * y₁ * xs[u]'(hxs_len.symm ▸ hu) ≤
            (xs[v]'(hxs_len.symm ▸ hv)) ^ 2 := by rw [hexp] at hsq; omega
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap_ij : i₀ + step ≤ j₀ := by
          have ha_lt : a < a' := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right step hle; omega
          have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt ha_lt)
          rw [Nat.succ_mul] at this; omega
        exact lt_irrefl _ (hnat_eq ▸ hord i₀ j₀ hi₀ hj₀ i₁ j₁ hi₁ hj₁ hgap_ij)
      · have hgap_ij : j₀ + step ≤ i₀ := by
          have ha_lt : a' < a := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right step hle; omega
          have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt ha_lt)
          rw [Nat.succ_mul] at this; omega
        exact lt_irrefl _ (hnat_eq.symm ▸ hord j₀ i₀ hj₀ hi₀ j₁ i₁ hj₁ hi₁ hgap_ij)
    subst h0_eq
    have hx1_eq : xs[i₁]'(hxs_len.symm ▸ hi₁) = xs[j₁]'(hxs_len.symm ▸ hj₁) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * y₁) (by omega)
    have h1_eq : i₁ = j₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ (hx1_eq ▸ hxs_mono i₁ j₁ hi₁ hj₁ hlt)
      · exact lt_irrefl _ (hx1_eq.symm ▸ hxs_mono j₁ i₁ hj₁ hi₁ hgt)
    exact Prod.ext rfl h1_eq
  -- Every Fnat(i₀, i₁) mod m² lies in (Tsq + Tsq) - Tsq; shift by -t₀² into B!
  obtain ⟨t₀, ht₀⟩ := hT_ne
  let c₀ : ZMod (m ^ 2) := ((t₀ ^ 2 : ℕ) : ZMod (m ^ 2))
  have hc₀_mem : c₀ ∈ Tsq := Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩
  have hsub_B : (I₀ ×ˢ J₁).image (fun p => (Fnat p : ZMod (m ^ 2)) - c₀) ⊆ B := by
    intro z hz
    obtain ⟨⟨i₀, i₁⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    have hi₀ := hI₀_lt i₀ (Finset.mem_product.mp hp).1
    have hi₁_lt := hJ₁_lt i₁ (Finset.mem_product.mp hp).2
    have hi₁ : i₁ < ℓ := by omega
    have hx0m : ((xs[i₀]'(hxs_len.symm ▸ hi₀) ^ 2 : ℕ) : ZMod (m ^ 2)) ∈ Tsq :=
      Finset.mem_image.mpr ⟨_, hxs_mem i₀ hi₀, rfl⟩
    have hx1m : ((xs[i₁]'(hxs_len.symm ▸ hi₁) ^ 2 : ℕ) : ZMod (m ^ 2)) ∈ Tsq :=
      Finset.mem_image.mpr ⟨_, hxs_mem i₁ hi₁, rfl⟩
    have hx1sm : ((xs[i₁ + 1]'(hxs_len.symm ▸ hi₁_lt) ^ 2 : ℕ) : ZMod (m ^ 2)) ∈ Tsq :=
      Finset.mem_image.mpr ⟨_, hxs_mem (i₁ + 1) hi₁_lt, rfl⟩
    have heq_f : Fnat ⟨i₀, i₁⟩ + (xs[i₁]'(hxs_len.symm ▸ hi₁)) ^ 2 =
        (xs[i₀]'(hxs_len.symm ▸ hi₀)) ^ 2 + (xs[i₁ + 1]'(hxs_len.symm ▸ hi₁_lt)) ^ 2 := by
      simp only [Fnat, dite_eq_left (And.intro hi₀ hi₁), hJ₁_eq i₁ (Finset.mem_product.mp hp).2]
      ring
    have hz_eq : (Fnat ⟨i₀, i₁⟩ : ZMod (m ^ 2)) - c₀ =
        (((xs[i₀]'(hxs_len.symm ▸ hi₀) ^ 2 : ℕ) : ZMod (m ^ 2)) +
          ((xs[i₁ + 1]'(hxs_len.symm ▸ hi₁_lt) ^ 2 : ℕ) : ZMod (m ^ 2))) -
        (((xs[i₁]'(hxs_len.symm ▸ hi₁) ^ 2 : ℕ) : ZMod (m ^ 2)) + c₀) := by
      have hc : (Fnat ⟨i₀, i₁⟩ : ZMod (m ^ 2)) + ((xs[i₁]'(hxs_len.symm ▸ hi₁) ^ 2 : ℕ) : ZMod (m ^ 2)) =
          ((xs[i₀]'(hxs_len.symm ▸ hi₀) ^ 2 : ℕ) : ZMod (m ^ 2)) +
          ((xs[i₁ + 1]'(hxs_len.symm ▸ hi₁_lt) ^ 2 : ℕ) : ZMod (m ^ 2)) := by
        have h := congrArg (Nat.cast : ℕ → ZMod (m ^ 2)) heq_f
        simpa [Nat.cast_add] using h
      linear_combination hc
    rw [hz_eq]
    exact Finset.mem_sub.mpr ⟨_, Finset.mem_add.mpr ⟨_, hx0m, _, hx1sm, rfl⟩,
      _, Finset.mem_add.mpr ⟨_, hx1m, _, hc₀_mem, rfl⟩, rfl⟩
  have hB_ge_prod : I₀.card * J₁.card ≤ B.card := by
    have hinj' : Set.InjOn (fun p => (Fnat p : ZMod (m ^ 2)) - c₀)
        ((I₀ ×ˢ J₁ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      fun p hp q hq h => hF_inj hp hq (sub_left_inj.mp h)
    calc I₀.card * J₁.card = (I₀ ×ˢ J₁).card := (Finset.card_product I₀ J₁).symm
      _ = ((I₀ ×ˢ J₁).image (fun p => (Fnat p : ZMod (m ^ 2)) - c₀)).card :=
          (Finset.card_image_of_injOn hinj').symm
      _ ≤ B.card := Finset.card_le_card hsub_B
  -- Quantitative lower bound: I₀.card * J₁.card ≥ (α⁴ / 256) * m²
  have hI₀_lb : (ℓ : ℝ) ^ 2 / (16 * (x : ℝ)) ≤ (I₀.card : ℝ) := by
    rw [hI₀_card]
    have h1 : (ℓ : ℝ) ≤ (k₀ : ℝ) * (step : ℝ) := by
      have : ℓ ≤ k₀ * step := by
        have hdm := Nat.div_add_mod (ℓ - 1) step
        have hml := Nat.mod_lt (ℓ - 1) (by omega : 0 < step)
        dsimp only [k₀]
        rw [add_mul, one_mul, mul_comm ((ℓ - 1) / step) step]
        omega
      exact_mod_cast this
    have h2 : (step : ℝ) ≤ 8 * (x : ℝ) / (ℓ : ℝ) := by
      have : gmax * ℓ ≤ 2 * x := Nat.div_mul_le_self (2 * x) ℓ
      have : (y₁ : ℝ) * (ℓ : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (Nat.mul_le_mul_right ℓ hy₁_le).trans this
      dsimp only [step]; push_cast
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ))]; linarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hst_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast (by omega : 0 < step)
    have h3 : (ℓ : ℝ) / (step : ℝ) ≤ (k₀ : ℝ) := (div_le_iff₀ hst_pos).mpr h1
    have h4 : (ℓ : ℝ) ^ 2 / (8 * (x : ℝ)) ≤ (ℓ : ℝ) / (step : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hst_pos]
      have := mul_le_mul_of_nonneg_left h2 hℓ_pos.le
      rw [mul_div_assoc'] at this
      have := (le_div_iff₀ hℓ_pos).mp this
      nlinarith
    have h5 : (ℓ : ℝ) ^ 2 / (16 * (x : ℝ)) ≤ (ℓ : ℝ) ^ 2 / (8 * (x : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (h5.trans h4).trans h3
  have hJ₁_lb : (ℓ : ℝ) ^ 2 / (8 * (x : ℝ)) ≤ (J₁.card : ℝ) := by
    have hsm : (ℓ : ℝ) / 4 ≤ (small.card : ℝ) := by
      have h1 : ℓ ≤ 4 * small.card := by omega
      have h1r : (ℓ : ℝ) ≤ 4 * (small.card : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    have hg : (gmax : ℝ) ≤ 2 * (x : ℝ) / (ℓ : ℝ) := by
      have : gmax * ℓ ≤ 2 * x := Nat.div_mul_le_self (2 * x) ℓ
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ))]; exact_mod_cast this
    have hpig : (small.card : ℝ) ≤ (gmax : ℝ) * (J₁.card : ℝ) := by exact_mod_cast hy₁_card
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hmul : (ℓ : ℝ) / 4 ≤ (2 * (x : ℝ) / (ℓ : ℝ)) * (J₁.card : ℝ) :=
      hsm.trans (hpig.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hℓ_pos] at hmul
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (x : ℝ))]
    linarith only [hmul]
  have hm_sq : ((m ^ 2 : ℕ) : ℝ) ≤ 4 * (x : ℝ) ^ 2 := by
    have : m ^ 2 ≤ 4 * x ^ 2 := by
      calc m ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left hmx2.le 2
        _ = 4 * x ^ 2 := by ring
    exact_mod_cast this
  have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  calc (α ^ 4 / 512) * ((m ^ 2 : ℕ) : ℝ)
      ≤ (α ^ 4 / 512) * (4 * (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hm_sq (by positivity)
    _ = (α * (x : ℝ)) ^ 4 / (128 * (x : ℝ) ^ 2) := by
        rw [mul_pow]; field_simp [hx_ne]; ring
    _ ≤ (ℓ : ℝ) ^ 4 / (128 * (x : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hT_card 4) (by positivity)
    _ = (ℓ : ℝ) ^ 2 / (16 * (x : ℝ)) * ((ℓ : ℝ) ^ 2 / (8 * (x : ℝ))) := by
        rw [div_mul_div_comm, ← pow_add, show (2 : ℕ) + 2 = 4 by norm_num]
        congr 1; ring
    _ ≤ (I₀.card : ℝ) * (J₁.card : ℝ) :=
        mul_le_mul hI₀_lb hJ₁_lb
          (div_nonneg (sq_nonneg (ℓ : ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg x)))
          (Nat.cast_nonneg I₀.card)
    _ ≤ (B.card : ℝ) := by rw [← Nat.cast_mul]; exact Nat.cast_le (α := ℝ).mpr hB_ge_prod

/-! ### Section 5: Almost-Period Double Counting & Cyclic Expansion -/

private lemma card_almost_periods_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {d : ℕ} (hd : 2 * d ≤ A.card) :
    (Finset.univ.filter (fun x : G => ((A.image (· + x)) \ A).card ≤ d)).card ≤ 2 * A.card := by
  let Gd := Finset.univ.filter (fun x : G => ((A.image (· + x)) \ A).card ≤ d)
  let total : ℕ := ∑ x : G, ((A.image (· + x)) \ A).card
  have hsum_eq : total = A.card * (Fintype.card G - A.card) := by
    dsimp only [total]
    have hrew : ∀ x : G, ((A.image (· + x)) \ A).card =
        ∑ a ∈ A, if a + x ∉ A then 1 else 0 := fun x => by
      have : (A.image (· + x)) \ A = (A.filter (fun a => a + x ∉ A)).image (· + x) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hnot⟩; exact ⟨a, ⟨ha, hnot⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hnot⟩
      rw [this, Finset.card_image_of_injective _ (add_left_injective x), Finset.card_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hfib : ∀ a ∈ A, (∑ x : G, if a + x ∉ A then 1 else 0) = Fintype.card G - A.card := by
      intro a _
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun x : G => a + x ∉ A)).card = (Finset.univ \ A).card := by
        refine Finset.card_bij (fun x _ => a + x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h; exact add_left_cancel h
        · intro y hy
          exact ⟨y - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [add_sub_cancel] using (Finset.mem_sdiff.mp hy).2⟩, add_sub_cancel a y⟩
      rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hsum_le : total ≤ Gd.card * d + (Fintype.card G - Gd.card) * A.card := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
      (p := fun x : G => ((A.image (· + x)) \ A).card ≤ d)
      (f := fun x : G => ((A.image (· + x)) \ A).card)
    have h1 : ∑ x ∈ Gd, ((A.image (· + x)) \ A).card ≤ Gd.card * d := by
      calc ∑ x ∈ Gd, ((A.image (· + x)) \ A).card ≤ ∑ _ ∈ Gd, d :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ = Gd.card * d := by simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : G => ¬ ((A.image (· + x)) \ A).card ≤ d),
          ((A.image (· + x)) \ A).card ≤ (Fintype.card G - Gd.card) * A.card := by
      have hcard_c : (Finset.univ.filter (fun x : G => ¬ ((A.image (· + x)) \ A).card ≤ d)).card =
          Fintype.card G - Gd.card := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
          (p := fun x : G => ((A.image (· + x)) \ A).card ≤ d)
        rw [Finset.card_univ] at this
        change Gd.card + _ = Fintype.card G at this; omega
      calc ∑ x ∈ Finset.univ.filter (fun x : G => ¬ ((A.image (· + x)) \ A).card ≤ d),
              ((A.image (· + x)) \ A).card
          ≤ ∑ _ ∈ Finset.univ.filter (fun x : G => ¬ ((A.image (· + x)) \ A).card ≤ d), A.card :=
            Finset.sum_le_sum fun x _ =>
              (Finset.card_le_card Finset.sdiff_subset).trans_eq
                (Finset.card_image_of_injective A (add_left_injective x))
        _ = (Fintype.card G - Gd.card) * A.card := by
            rw [Finset.sum_const, smul_eq_mul, hcard_c]
    dsimp only [total]; rw [← hpart]; exact Nat.add_le_add h1 h2
  have hGd_le : Gd.card ≤ Fintype.card G := Finset.card_le_univ Gd
  have hA_le : A.card ≤ Fintype.card G := Finset.card_le_univ A
  have hA_pos : 0 < A.card := hA.card_pos
  have hd_le : d ≤ A.card := by omega
  have hmul : Gd.card * (A.card - d) ≤ A.card * A.card := by
    zify [hGd_le, hA_le, hd_le] at hsum_eq hsum_le ⊢
    nlinarith only [hsum_eq, hsum_le]
  have hfinal_z : (Gd.card : ℤ) ≤ 2 * (A.card : ℤ) := by
    zify [hd_le] at hmul hd
    have hA_z : (0 : ℤ) < (A.card : ℤ) := by exact_mod_cast hA_pos
    nlinarith only [hmul, hd, hA_z]
  exact_mod_cast hfinal_z

private lemma shift_diff_card_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x y : G) :
    ((A.image (· + (x + y))) \ A).card ≤
      ((A.image (· + x)) \ A).card + ((A.image (· + y)) \ A).card := by
  have hsub : (A.image (· + (x + y))) \ A ⊆
      ((A.image (· + x)) \ A).image (· + y) ∪ ((A.image (· + y)) \ A) := by
    intro z hz
    have ⟨hz1, hznot⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    by_cases hax : a + x ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨a + x, hax, by abel⟩, hznot⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a + x, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, hax⟩, by abel⟩)
  calc ((A.image (· + (x + y))) \ A).card
      ≤ (((A.image (· + x)) \ A).image (· + y) ∪ ((A.image (· + y)) \ A)).card :=
        Finset.card_le_card hsub
    _ ≤ (((A.image (· + x)) \ A).image (· + y)).card + ((A.image (· + y)) \ A).card :=
        Finset.card_union_le _ _
    _ ≤ ((A.image (· + x)) \ A).card + ((A.image (· + y)) \ A).card :=
        Nat.add_le_add_right Finset.card_image_le _

private lemma shift_diff_card_neg {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((A.image (· + (-x))) \ A).card = ((A.image (· + x)) \ A).card := by
  have hsym : ((A.image (· + x)) \ A).card = (A \ (A.image (· + x))).card := by
    have hcard_img : (A.image (· + x)).card = A.card :=
      Finset.card_image_of_injective A (add_left_injective x)
    have h1 := Finset.card_sdiff_add_card_inter (A.image (· + x)) A
    have h2 := Finset.card_sdiff_add_card_inter A (A.image (· + x))
    rw [Finset.inter_comm] at h2; omega
  rw [hsym]
  refine Finset.card_bij (fun z _ => z + x) ?_ ?_ ?_
  · intro z hz
    have ⟨hz1, hznot⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    refine Finset.mem_sdiff.mpr ⟨by simpa [add_assoc] using ha, ?_⟩
    intro hmem
    obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp hmem
    exact hznot (by have : a' = a + (-x) := add_right_cancel heq; exact this ▸ ha')
  · intro z₁ _ z₂ _ h; exact add_right_cancel h
  · intro a ha
    have ⟨haA, hanot⟩ := Finset.mem_sdiff.mp ha
    refine ⟨a + (-x), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_⟩,
      by simp [add_assoc]⟩
    intro hmem
    exact hanot (Finset.mem_image.mpr ⟨a + (-x), hmem, by simp [add_assoc]⟩)

private lemma shift_diff_card_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    ((A.image (· + 0)) \ A).card = 0 := by simp

private lemma shift_diff_card_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x y : G) :
    ((A.image (· + (x - y))) \ A).card ≤
      ((A.image (· + x)) \ A).card + ((A.image (· + y)) \ A).card := by
  rw [sub_eq_add_neg]
  exact (shift_diff_card_add A x (-y)).trans (by rw [shift_diff_card_neg])

/-- Given a set `Q ⊆ [x, x + x/16)` of `M`-coprime integers (`M` = primorial up to `w = 2^(J+1)`),
if `Q` is large enough, then `|subsetSumMod (m²) (Q.image (· ^ 2))| ≥ m² / 4`. -/
private lemma card_subsetSumMod_ge_quarter {J : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hα_thresh : (512 : ℝ) / α ^ 4 < ((2 ^ (J + 1) : ℕ) : ℝ))
    {x m : ℕ} {Q : Finset ℕ}
    (hx_big : (1024 : ℝ) / α ^ 2 ≤ (x : ℝ))
    (hQ_sub : ∀ t ∈ Q, x ≤ t ∧ t < x + x / 16)
    (hmx : x ≤ m) (hmx2 : m < 2 * x)
    (hm_cop : m.Coprime (primorial (2 ^ (J + 1))))
    (hQ_card : α * (x : ℝ) + (200 * Real.log (x : ℝ) + 10 + 4 * ((2 ^ (J + 1) : ℕ) : ℝ) ^ 2) ≤ (Q.card : ℝ)) :
    m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) (Q.image (· ^ 2))).card := by
  let w : ℕ := 2 ^ (J + 1)
  have hx_ge1 : 1 ≤ x := by
    have hα2 : α ^ 2 ≤ 1 / 4 := by nlinarith
    have : (1024 : ℝ) ≤ (x : ℝ) := by
      have := mul_le_mul_of_nonneg_right hx_big (sq_nonneg α)
      have hc : (1024 : ℝ) / α ^ 2 * α ^ 2 = 1024 := by field_simp [hα0.ne']
      nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (x : ℝ))
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega : 0 < x) hmx
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx_ge1)
  have hp_gt_w : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod (m ^ 2)) → w < p := by
    intro p hpr hd
    rw [ZMod.card] at hd
    have hp_m : p ∣ m := hpr.dvd_of_dvd_pow hd
    by_contra hle; push Not at hle
    have hp_prim : p ∣ primorial w :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
    exact hpr.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_m hp_prim)
  -- Greedy step: starting from S = ∅, repeatedly insert an element t ∈ Q \ S expanding subsetSumMod
  have hstep : ∀ (S : Finset ℕ), S ⊆ Q →
      4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card < m ^ 2 →
      α * (x : ℝ) ≤ ((Q \ S).card : ℝ) →
      ∃ t ∈ Q \ S,
        let A := subsetSumMod (m ^ 2) (S.image (· ^ 2))
        let A' := subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))
        (2 * w * A.card < m ^ 2 → A.card + A.card / 8 < A'.card) ∧
        (m ^ 2 ≤ 2 * w * A.card → A.card + A.card / (8 * w) < A'.card) := by
    intro S hSQ hsmall hrem
    let A := subsetSumMod (m ^ 2) (S.image (· ^ 2))
    have hA_ne : A.Nonempty := ⟨0, zero_mem_subsetSumMod _ _⟩
    have hA_lt_quarter : 4 * A.card < m ^ 2 := hsmall
    let d : ℕ := if 2 * w * A.card < m ^ 2 then A.card / 8 else A.card / (8 * w)
    let bad := (Q \ S).filter (fun t =>
      ((A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))) \ A).card ≤ d)
    have hbad_lt : bad.card < (Q \ S).card := by
      by_contra hge; push Not at hge
      have hbad_eq : bad = Q \ S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hge
      have hbad_card : α * (x : ℝ) ≤ (bad.card : ℝ) := hbad_eq ▸ hrem
      have hbad_sub : ∀ t ∈ bad, x ≤ t ∧ t < x + x / 16 :=
        fun t ht => hQ_sub t (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
      let Tsq : Finset (ZMod (m ^ 2)) := bad.image (fun t => ((t ^ 2 : ℕ) : ZMod (m ^ 2)))
      let B : Finset (ZMod (m ^ 2)) := (Tsq + Tsq) - (Tsq + Tsq)
      have ⟨hB0, hB_lb⟩ := card_quad_diff_ge hα0 hα1 hx_big hbad_sub hbad_card hmx hmx2
      have hBbig_r : ((m ^ 2 : ℕ) : ℝ) ≤ (w : ℝ) * (B.card : ℝ) := by
        have h1 : (512 : ℝ) / α ^ 4 < (w : ℝ) := hα_thresh
        have h2 : (512 : ℝ) / α ^ 4 * (α ^ 4 / 512) = 1 := by field_simp [hα0.ne']
        have h3 : (1 : ℝ) ≤ (w : ℝ) * (α ^ 4 / 512) := by
          have := mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ α ^ 4 / 512)
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (m ^ 2))
        have h5 := mul_le_mul_of_nonneg_left hB_lb (Nat.cast_nonneg w)
        linarith
      have hBbig : Fintype.card (ZMod (m ^ 2)) ≤ w * B.card := by
        rw [ZMod.card]; exact_mod_cast hBbig_r
      have hB_ap : ∀ b ∈ B, ((A.image (· + b)) \ A).card ≤ 4 * d := fun b hb => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hb
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp hu
        obtain ⟨t₃, ht₃, t₄, ht₄, rfl⟩ := Finset.mem_add.mp hv
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ht₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ht₂
        obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_image.mp ht₃
        obtain ⟨x₄, hx₄, rfl⟩ := Finset.mem_image.mp ht₄
        have hd₁ := (Finset.mem_filter.mp hx₁).2
        have hd₂ := (Finset.mem_filter.mp hx₂).2
        have hd₃ := (Finset.mem_filter.mp hx₃).2
        have hd₄ := (Finset.mem_filter.mp hx₄).2
        have h0 := shift_diff_card_sub A (((x₁ ^ 2 : ℕ) : ZMod (m ^ 2)) + ((x₂ ^ 2 : ℕ) : ZMod (m ^ 2)))
          (((x₃ ^ 2 : ℕ) : ZMod (m ^ 2)) + ((x₄ ^ 2 : ℕ) : ZMod (m ^ 2)))
        have h1 := shift_diff_card_add A ((x₁ ^ 2 : ℕ) : ZMod (m ^ 2)) ((x₂ ^ 2 : ℕ) : ZMod (m ^ 2))
        have h2 := shift_diff_card_add A ((x₃ ^ 2 : ℕ) : ZMod (m ^ 2)) ((x₄ ^ 2 : ℕ) : ZMod (m ^ 2))
        omega
      by_cases hcase : 2 * w * A.card < m ^ 2
      · have hd_eq : d = A.card / 8 := ite_eq_left hcase
        have hsub_G : B ⊆ Finset.univ.filter (fun z : ZMod (m ^ 2) => ((A.image (· + z)) \ A).card ≤ 4 * d) :=
          fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ap b hb⟩
        have hG := card_almost_periods_le A hA_ne (by omega : 2 * (4 * d) ≤ A.card)
        have hBle : B.card ≤ 2 * A.card := (Finset.card_le_card hsub_G).trans hG
        rw [ZMod.card] at hBbig
        nlinarith
      · have hd_eq : d = A.card / (8 * w) := ite_eq_right hcase
        have hnSum_ap : ∀ k : ℕ, ∀ z ∈ JSP000699Kneser.nSum k B,
            ((A.image (· + z)) \ A).card ≤ k * (4 * d) := by
          intro k
          induction k with
          | zero =>
            intro z hz
            have : z = 0 := Finset.mem_singleton.mp hz
            subst this; simp
          | succ k ih =>
            intro z hz
            obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp hz
            have h1 := shift_diff_card_add A u b
            have h2 := ih u hu
            have h3 := hB_ap b hb
            rw [Nat.succ_mul]; omega
        have hsub_G : JSP000699Kneser.nSum w B ⊆
            Finset.univ.filter (fun z : ZMod (m ^ 2) => ((A.image (· + z)) \ A).card ≤ 4 * w * d) :=
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := hnSum_ap w z hz; linarith⟩
        have hd_2 : 2 * (4 * w * d) ≤ A.card := by
          rw [hd_eq]; have := Nat.mul_div_le A.card (8 * w); linarith
        have hG := card_almost_periods_le A hA_ne hd_2
        have hns_le : (JSP000699Kneser.nSum w B).card ≤ 2 * A.card :=
          (Finset.card_le_card hsub_G).trans hG
        rcases JSP000699Kneser.card_nSum_ge hp_gt_w hB0 hBbig w with huniv | hbig
        · rw [huniv, Finset.card_univ, ZMod.card] at hns_le; omega
        · rw [ZMod.card] at hBbig
          have : 2 + w * B.card ≤ 2 * (JSP000699Kneser.nSum w B).card := hbig
          omega
    obtain ⟨t, ht_sdiff⟩ := Finset.card_pos.mp (by
      have hsub : bad ⊆ Q \ S :=
        Finset.filter_subset (fun t => ((A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))) \ A).card ≤ d) (Q \ S)
      rw [Finset.card_sdiff_of_subset hsub]
      omega : 0 < ((Q \ S) \ bad).card)
    have ⟨htQS, ht_nbad⟩ := Finset.mem_sdiff.mp ht_sdiff
    have ht_gt : d < ((A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))) \ A).card := by
      by_contra hle; push Not at hle
      exact ht_nbad (Finset.mem_filter.mpr ⟨htQS, hle⟩)
    have ht_notS : t ∉ S := (Finset.mem_sdiff.mp htQS).2
    have htsq_not : t ^ 2 ∉ S.image (· ^ 2) := by
      intro hmem; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
      have : u = t := Nat.pow_left_injective (by norm_num : 2 ≠ 0) heq
      exact ht_notS (this ▸ hu)
    have hA'_card : (subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card =
        A.card + ((A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))) \ A).card := by
      rw [Finset.image_insert, subsetSumMod_insert htsq_not]
      have h1 := Finset.card_union_add_card_inter A (A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2))))
      have h2 := Finset.card_sdiff_add_card_inter (A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))) A
      rw [Finset.inter_comm] at h2
      change (A ∪ A.image (· + ((t ^ 2 : ℕ) : ZMod (m ^ 2)))).card = _
      omega
    refine ⟨t, htQS, ?_, ?_⟩
    · intro h1
      have hd1 : d = A.card / 8 := ite_eq_left h1
      rw [hd1] at ht_gt; change _ < _
      rw [hA'_card]; exact Nat.add_lt_add_left ht_gt A.card
    · intro h2
      have hd2 : d = A.card / (8 * w) := ite_eq_right (not_lt_of_ge h2)
      rw [hd2] at ht_gt; change _ < _
      rw [hA'_card]; exact Nat.add_lt_add_left ht_gt A.card
  have hrem_of_card : ∀ S : Finset ℕ, S ⊆ Q →
      (S.card : ℝ) ≤ 200 * Real.log (x : ℝ) + 10 + 4 * (w : ℝ) ^ 2 →
      α * (x : ℝ) ≤ ((Q \ S).card : ℝ) := by
    intro S hSQ hSc
    have hcd : ((Q \ S).card : ℝ) = (Q.card : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hSQ, Nat.cast_sub (Finset.card_le_card hSQ)]
    linarith [hQ_card]
  have hfinish : ∀ S : Finset ℕ, S ⊆ Q →
      m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card →
      m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) (Q.image (· ^ 2))).card := by
    intro S hSQ hge
    have hmono := Finset.card_le_card
      (subsetSumMod_mono (m := m ^ 2) (Finset.image_subset_image (f := (· ^ 2)) hSQ))
    omega
  -- Phase 1a with exact invariant S.card + 1 ≤ |A(S)|
  have hp1a : ∀ (k : ℕ) (S : Finset ℕ), S ⊆ Q → S.card + k = 7 →
      S.card + 1 ≤ (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card →
      ∃ S' : Finset ℕ, S' ⊆ Q ∧ S'.card ≤ 7 ∧
        (m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S'.image (· ^ 2))).card ∨
         8 ≤ (subsetSumMod (m ^ 2) (S'.image (· ^ 2))).card) := by
    intro k
    induction k with
    | zero =>
      intro S hSQ hSc hA
      exact ⟨S, hSQ, by omega, Or.inr (by omega)⟩
    | succ k ih =>
      intro S hSQ hSc hA
      by_cases hd : m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card
      · exact ⟨S, hSQ, by omega, Or.inl hd⟩
      · by_cases h8 : 8 ≤ (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card
        · exact ⟨S, hSQ, by omega, Or.inr h8⟩
        · have hw2 : 2 ≤ w := Nat.le_self_pow (by omega) 2
          have hlt4 : 4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card < m ^ 2 := by nlinarith
          have hrem := hrem_of_card S hSQ (by
            have : (S.card : ℝ) ≤ 7 := by exact_mod_cast (by omega : S.card ≤ 7)
            nlinarith)
          obtain ⟨t, htQS, hinc, _⟩ := hstep S hSQ hlt4 hrem
          have hinc' := hinc (lt_of_not_ge hd)
          have hcard_ins : (insert t S).card = S.card + 1 :=
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp htQS).2
          exact ih (insert t S) (Finset.insert_subset (Finset.mem_sdiff.mp htQS).1 hSQ)
            (by omega) (by omega)
  have hS0_base : (∅ : Finset ℕ).card + 1 ≤
      (subsetSumMod (m ^ 2) ((∅ : Finset ℕ).image (· ^ 2))).card := by
    rw [Finset.card_empty, zero_add]
    exact Finset.card_pos.mpr ⟨0, zero_mem_subsetSumMod _ _⟩
  obtain ⟨S₀, hS₀Q, hS₀_card, hS₀_state⟩ := hp1a 7 ∅ (Finset.empty_subset _) rfl hS0_base
  -- Phase 1b: grow from |A| ≥ 8 to m² ≤ 2 w |A| in at most K1 = ⌊18 * log x⌋₊ + 1 steps
  let K1 : ℕ := Nat.floor (18 * Real.log (x : ℝ)) + 1
  have hlog98 : (1 : ℝ) / 9 ≤ Real.log (9 / 8) := by
    have h1 : Real.log ((8 : ℝ) / 9) ≤ (8 : ℝ) / 9 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    rw [Real.log_div (by norm_num) (by norm_num)]; linarith
  have hK1_pow : ((m ^ 2 : ℕ) : ℝ) < 8 * ((9 : ℝ) / 8) ^ K1 := by
    have hm_ub : ((m ^ 2 : ℕ) : ℝ) ≤ 4 * (x : ℝ) ^ 2 := by
      have : m ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      exact_mod_cast this
    have hK1_gt : 18 * Real.log (x : ℝ) < (K1 : ℝ) := by
      have := Nat.lt_floor_add_one (18 * Real.log (x : ℝ)); exact_mod_cast this
    have hlog_lt : Real.log ((x : ℝ) ^ 2) < (K1 : ℝ) * Real.log (9 / 8) := by
      rw [Real.log_pow]; push_cast
      nlinarith [hlog98, hK1_gt]
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity : (0 : ℝ) < (x : ℝ) ^ 2), mul_comm, Real.exp_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 9 / 8), Real.rpow_natCast] at hexp
    linarith only [hm_ub, hexp]
  -- Phase 1b with explicit bound `k ≤ K1`
  have hp1b' : ∀ (k : ℕ), k ≤ K1 → ∀ (S : Finset ℕ), S ⊆ Q →
      S.card ≤ 7 + (K1 - k) →
      (m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card ∨
       (8 : ℝ) * ((9 : ℝ) / 8) ^ (K1 - k) ≤ ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ)) →
      ∃ S₁ : Finset ℕ, S₁ ⊆ Q ∧ S₁.card ≤ 7 + K1 ∧
        m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S₁.image (· ^ 2))).card := by
    intro k
    induction k with
    | zero =>
      intro _ S hSQ hSc hst
      rcases hst with hd | hpow
      · exact ⟨S, hSQ, by simpa using hSc, hd⟩
      · exfalso
        have hpow' : (8 : ℝ) * ((9 : ℝ) / 8) ^ K1 ≤ ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) := by
          simpa using hpow
        have hle_m : ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
          have := Finset.card_le_univ (subsetSumMod (m ^ 2) (S.image (· ^ 2)))
          rw [ZMod.card] at this; exact_mod_cast this
        linarith only [hK1_pow, hpow', hle_m]
    | succ k ih =>
      intro hk S hSQ hSc hst
      by_cases hd : m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card
      · exact ⟨S, hSQ, by omega, hd⟩
      · have hpow : (8 : ℝ) * ((9 : ℝ) / 8) ^ (K1 - (k + 1)) ≤
            ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) := hst.resolve_left hd
        have hK1_le : (K1 : ℝ) ≤ 18 * Real.log (x : ℝ) + 1 := by
          have := Nat.floor_le (by positivity : 0 ≤ 18 * Real.log (x : ℝ))
          dsimp only [K1]; push_cast; linarith
        have hSc_r : (S.card : ℝ) ≤ 200 * Real.log (x : ℝ) + 10 + 4 * (w : ℝ) ^ 2 := by
          have h1 : (S.card : ℝ) ≤ 7 + (K1 : ℝ) := by exact_mod_cast (by omega : S.card ≤ 7 + K1)
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) ^ 2 := sq_nonneg _
          linarith only [h1, hK1_le, hlog_nn, hw_nn]
        have hlt4 : 4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card < m ^ 2 := by
          have hw2 : 2 ≤ w := Nat.le_self_pow (by omega) 2
          nlinarith only [hw2, (lt_of_not_ge hd)]
        obtain ⟨t, htQS, hinc, _⟩ := hstep S hSQ hlt4 (hrem_of_card S hSQ hSc_r)
        have hinc' := hinc (lt_of_not_ge hd)
        have hstep_r : ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) * (9 / 8) ≤
            ((subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card : ℝ) := by
          have hnat : 9 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card ≤
              8 * (subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card := by omega
          have hnr : (9 : ℝ) * ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) ≤
              8 * ((subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card : ℝ) := by exact_mod_cast hnat
          linarith only [hnr]
        have hcard_ins : (insert t S).card = S.card + 1 :=
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp htQS).2
        have heq_exp : K1 - k = (K1 - (k + 1)) + 1 := by omega
        refine ih (by omega) (insert t S) (Finset.insert_subset (Finset.mem_sdiff.mp htQS).1 hSQ)
          (by omega) (Or.inr ?_)
        calc (8 : ℝ) * ((9 : ℝ) / 8) ^ (K1 - k)
            = (8 : ℝ) * ((9 : ℝ) / 8) ^ (K1 - (k + 1)) * (9 / 8) := by rw [heq_exp, pow_succ]; ring
          _ ≤ ((subsetSumMod (m ^ 2) (S.image (· ^ 2))).card : ℝ) * (9 / 8) :=
              mul_le_mul_of_nonneg_right hpow (by norm_num)
          _ ≤ ((subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card : ℝ) := hstep_r
  obtain ⟨S₁, hS₁Q, hS₁_card, hS₁_big⟩ := hp1b' K1 le_rfl S₀ hS₀Q (by simpa using hS₀_card)
    (hS₀_state.imp id (fun h => by rw [Nat.sub_self, pow_zero, mul_one]; exact_mod_cast h))
  -- Phase 2: grow from m² ≤ 2 w |A| to m² ≤ 4 |A| in at most 4 * w² steps
  have hp2 : ∀ (k : ℕ), k ≤ 4 * w ^ 2 → ∀ (S : Finset ℕ), S ⊆ Q →
      S.card ≤ 7 + K1 + (4 * w ^ 2 - k) →
      m ^ 2 ≤ 2 * w * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card →
      (4 * w ^ 2 - k) * m ^ 2 ≤ 16 * w ^ 2 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card →
      ∃ S₂ : Finset ℕ, S₂ ⊆ Q ∧
        m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) (S₂.image (· ^ 2))).card := by
    intro k
    induction k with
    | zero =>
      intro _ S hSQ _ _ hlin
      simp only [Nat.sub_zero] at hlin
      have hmul : w ^ 2 * m ^ 2 ≤ w ^ 2 * (4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card) := by
        linarith only [hlin]
      exact ⟨S, hSQ, Nat.le_of_mul_le_mul_left hmul (by positivity)⟩
    | succ k ih =>
      intro hk S hSQ hSc hbig hlin
      by_cases hdone : m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card
      · exact ⟨S, hSQ, hdone⟩
      · have hK1_le : (K1 : ℝ) ≤ 18 * Real.log (x : ℝ) + 1 := by
          have := Nat.floor_le (by positivity : 0 ≤ 18 * Real.log (x : ℝ))
          dsimp only [K1]; push_cast; linarith only [this]
        have hSc_r : (S.card : ℝ) ≤ 200 * Real.log (x : ℝ) + 10 + 4 * (w : ℝ) ^ 2 := by
          have h1 : (S.card : ℝ) ≤ 7 + (K1 : ℝ) + 4 * (w : ℝ) ^ 2 := by
            exact_mod_cast (by omega : S.card ≤ 7 + K1 + 4 * w ^ 2)
          linarith only [h1, hK1_le, hlog_nn]
        obtain ⟨t, htQS, _, hinc⟩ := hstep S hSQ (lt_of_not_ge hdone) (hrem_of_card S hSQ hSc_r)
        have hinc' := hinc hbig
        let cS : ℕ := (subsetSumMod (m ^ 2) (S.image (· ^ 2))).card
        let cS' : ℕ := (subsetSumMod (m ^ 2) ((insert t S).image (· ^ 2))).card
        change cS + cS / (8 * w) < cS' at hinc'
        change m ^ 2 ≤ 2 * w * cS at hbig
        have hgain : m ^ 2 + 16 * w ^ 2 * cS ≤ 16 * w ^ 2 * cS' := by
          have hdm : 8 * w * (cS / (8 * w)) + cS % (8 * w) = cS := Nat.div_add_mod cS (8 * w)
          have hml : cS % (8 * w) < 8 * w := Nat.mod_lt cS (by positivity : 0 < 8 * w)
          have hdiff : cS / (8 * w) + 1 ≤ cS' - cS := by omega
          have h1 : cS ≤ 8 * w * (cS' - cS) := by
            have := Nat.mul_le_mul_left (8 * w) hdiff
            rw [mul_add, mul_one] at this; omega
          have h2 : 2 * w * cS ≤ 16 * w ^ 2 * (cS' - cS) :=
            calc 2 * w * cS ≤ 2 * w * (8 * w * (cS' - cS)) := Nat.mul_le_mul_left _ h1
              _ = 16 * w ^ 2 * (cS' - cS) := by ring
          have h3 : 16 * w ^ 2 * (cS' - cS) = 16 * w ^ 2 * cS' - 16 * w ^ 2 * cS :=
            Nat.mul_sub_left_distrib _ _ _
          have h4 : 16 * w ^ 2 * cS ≤ 16 * w ^ 2 * cS' :=
            Nat.mul_le_mul_left _ (le_of_lt (lt_of_le_of_lt (Nat.le_add_right cS _) hinc'))
          exact Nat.add_le_of_le_sub h4 (by rw [← h3]; exact hbig.trans h2)
        have hcard_ins : (insert t S).card = S.card + 1 :=
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp htQS).2
        have hmono : cS ≤ cS' :=
          Finset.card_le_card (subsetSumMod_mono (Finset.image_subset_image (Finset.subset_insert t S)))
        have hbig' : m ^ 2 ≤ 2 * w * cS' := hbig.trans (Nat.mul_le_mul_left _ hmono)
        have hlin' : (4 * w ^ 2 - k) * m ^ 2 ≤ 16 * w ^ 2 * cS' := by
          have heq : 4 * w ^ 2 - k = (4 * w ^ 2 - (k + 1)) + 1 := by omega
          rw [heq, add_mul, one_mul]
          calc (4 * w ^ 2 - (k + 1)) * m ^ 2 + m ^ 2
              ≤ 16 * w ^ 2 * cS + m ^ 2 := Nat.add_le_add_right hlin _
            _ = m ^ 2 + 16 * w ^ 2 * cS := add_comm _ _
            _ ≤ 16 * w ^ 2 * cS' := hgain
        exact ih (by omega) (insert t S) (Finset.insert_subset (Finset.mem_sdiff.mp htQS).1 hSQ)
          (by omega) hbig' hlin'
  obtain ⟨S₂, hS₂Q, hS₂_ge⟩ := hp2 (4 * w ^ 2) le_rfl S₁ hS₁Q (by simpa using hS₁_card) hS₁_big (by simp)
  exact hfinish S₂ hS₂Q hS₂_ge

/-! ### Section 6: Main Theorems (`Erdos843.erdos_843` and `finset_roots`) -/

/-- Helper: extract `k` pairwise disjoint subsets of size `q` from a finset of size `≥ k * q`. -/
private lemma exists_disjoint_subsets {α : Type*} [DecidableEq α] :
    ∀ (k q : ℕ) (S : Finset α), k * q ≤ S.card →
      ∃ f : Fin k → Finset α,
        (∀ i, f i ⊆ S ∧ (f i).card = q) ∧
        (∀ i j, i ≠ j → Disjoint (f i) (f j))
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, q, S, hS => by
    have hq : q ≤ S.card := by nlinarith
    obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hq
    have hrem : k * q ≤ (S \ A).card := by
      rw [Finset.card_sdiff_of_subset hAS, hAc]
      rw [Nat.succ_mul] at hS; omega
    obtain ⟨g, hg_sub, hg_disj⟩ := exists_disjoint_subsets k q (S \ A) hrem
    let f : Fin (k + 1) → Finset α := Fin.cons A g
    refine ⟨f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hAS, hAc⟩
      · intro j; exact ⟨(hg_sub j).1.trans Finset.sdiff_subset, (hg_sub j).2⟩
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hne; exact (hne rfl).elim
        · intro j' _
          exact Finset.disjoint_of_subset_right (hg_sub j').1 disjoint_sdiff_self_right
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          exact Finset.disjoint_of_subset_left (hg_sub i').1 disjoint_sdiff_self_left
        · intro j' hne
          exact hg_disj i' j' (fun h => hne (congrArg Fin.succ h))

/-- Helper: iterated `subsetSumMod` of a pairwise disjoint family of finsets equals the
`Finset.sum` of their `subsetSumMod`s. -/
private lemma subsetSumMod_biUnion_eq_sum {m : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset ℕ) (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    subsetSumMod m (s.biUnion f) = ∑ i ∈ s, subsetSumMod m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subsetSumMod, subsetSum]; rfl
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd_as : Disjoint (f a) (s.biUnion f) :=
      Finset.disjoint_left.mpr fun x hx hbi => by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hbi
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
          hx hxi
    rw [subsetSumMod_union_eq_add hd_as,
        ih (hdisj.subset (Finset.subset_insert a s))]

/-- Helper: 8 pairwise disjoint subsets whose squared subset sums mod `m²` each have size `≥ m²/4`
yield full coverage of `ZMod (m²)` whenever all prime factors of `m` exceed `4`. -/
private lemma card_subsetSumMod_biUnion8_eq {m : ℕ} (hm : 0 < m)
    (hp4 : ∀ p : ℕ, p.Prime → p ∣ m → 4 < p)
    (f : Fin 8 → Finset ℕ)
    (hdisj : ∀ i j : Fin 8, i ≠ j → Disjoint (f i) (f j))
    (hbig : ∀ i : Fin 8, m ^ 2 ≤ 4 * (subsetSumMod (m ^ 2) ((f i).image (· ^ 2))).card) :
    (subsetSumMod (m ^ 2) (((Finset.univ : Finset (Fin 8)).biUnion f).image (· ^ 2))).card = m ^ 2 := by
  have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne'⟩
  have hinj_sq : Function.Injective (fun t : ℕ => t ^ 2) :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0)
  have hp_gt4 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod (m ^ 2)) → 4 < p := by
    intro p hpr hd
    rw [ZMod.card] at hd
    exact hp4 p hpr (hpr.dvd_of_dvd_pow hd)
  have hAsq_eq : ((Finset.univ : Finset (Fin 8)).biUnion f).image (· ^ 2) =
      (Finset.univ : Finset (Fin 8)).biUnion (fun i => (f i).image (· ^ 2)) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ⟨i, ha⟩, h⟩ => ⟨i, a, ha, h⟩, fun ⟨i, a, ha, h⟩ => ⟨a, ⟨i, ha⟩, h⟩⟩
  have huniv : subsetSumMod (m ^ 2) (((Finset.univ : Finset (Fin 8)).biUnion f).image (· ^ 2)) =
      Finset.univ := by
    rw [hAsq_eq, subsetSumMod_biUnion_eq_sum _ _ (fun i _ j _ hne =>
      Finset.disjoint_left.mpr fun u h1 h2 => by
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp (hdisj i j hne) ha₁ (hinj_sq heq ▸ ha₂))]
    let L8 : List (Finset (ZMod (m ^ 2))) :=
      (List.finRange 8).map (fun i => subsetSumMod (m ^ 2) ((f i).image (· ^ 2)))
    have hsum_eq : (∑ i : Fin 8, subsetSumMod (m ^ 2) ((f i).image (· ^ 2))) = L8.sum := by
      dsimp only [L8]
      simp [Fin.sum_univ_eight, List.finRange_succ, add_assoc]
    have hmem_ge : ∀ T ∈ L8, Fintype.card (ZMod (m ^ 2)) ≤ 4 * T.card := by
      intro T hT
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
      rw [ZMod.card]; exact hbig i
    have h0_mem : ∀ T ∈ L8, (0 : ZMod (m ^ 2)) ∈ T := by
      intro T hT
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
      exact zero_mem_subsetSumMod _ _
    have hL8_len : 8 ≤ L8.length := by dsimp only [L8]; simp
    have hfold : ∀ (acc : Finset (ZMod (m ^ 2))) (l : List (Finset (ZMod (m ^ 2)))),
        l.foldl (· + ·) acc = acc + l.sum := by
      intro acc l
      induction l generalizing acc with
      | nil => simp
      | cons a l ih => simp [List.foldl_cons, ih, add_assoc]
    have huniv_fold := JSP000699Kneser.sum_list_eq_univ hp_gt4 L8 h0_mem hmem_ge hL8_len
    rw [hfold, show ({0} : Finset (ZMod (m ^ 2))) = 0 from rfl, zero_add] at huniv_fold
    rw [hsum_eq]
    exact huniv_fold
  rw [huniv, Finset.card_univ, ZMod.card]

/-- Helper: for any `x` above threshold `X₀`, some color `c` covers the entire interval
`[lo(x), hi_ext(x)]` using distinct positive squares from `[x, x + x / 16)`. -/
private lemma block_covers_interval {J : ℕ} (hJ : 2 ≤ J)
    (hJ_thresh : (512 : ℝ) * ((61440 : ℝ) * (2 * Real.exp 8 * (J : ℝ) ^ 8)) ^ 4 < (2 : ℝ) ^ (J + 1)) :
    let w : ℕ := 2 ^ (J + 1)
    let M : ℕ := primorial w
    let δ : ℝ := (M.totient : ℝ) / (M : ℝ)
    ∃ X₀ : ℕ, 1000 ≤ X₀ ∧
      ∀ x : ℕ, X₀ ≤ x → ∀ (color : ℕ → Bool),
        let s : ℕ := Nat.floor (δ / 64 * (x : ℝ))
        ∃ c : Bool,
          ∀ n : ℕ, 12 * s * x ^ 2 ≤ 100 * n → 2 * n ≤ s * x ^ 2 →
            ∃ t : Finset ℕ, (∀ y ∈ t, 0 < y ∧ IsSquare y ∧ color y = c) ∧ t.sum id = n := by
  intro w M δ
  have hM_pos : 0 < M := primorial_pos w
  have hw_ge8 : 8 ≤ w := by
    change 8 ≤ 2 ^ (J + 1)
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hδ_lb : 1 / (2 * Real.exp 8 * (J : ℝ) ^ 8) ≤ δ := by
    have hprod := prod_prime_ratio_le_pow (by omega : 1 ≤ J)
    have htot := primorial_totient_eq w
    have hpos_prod : 0 < ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        exact div_pos (by linarith) (by linarith)
    have hinv : (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ))⁻¹ =
        ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by field_simp
    have hδ_pos : 0 < δ := by dsimp only [δ]; rw [htot]; exact hpos_prod
    have hmul : δ * (2 * Real.exp 8 * (J : ℝ) ^ 8) ≥ 1 := by
      have : δ⁻¹ ≤ 2 * Real.exp 8 * (J : ℝ) ^ 8 := by dsimp only [δ]; rw [htot, hinv]; exact hprod
      have := mul_le_mul_of_nonneg_left this hδ_pos.le
      rwa [mul_inv_cancel₀ hδ_pos.ne'] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lb
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by exact_mod_cast hM_pos)]
    exact_mod_cast Nat.totient_le M
  let α : ℝ := δ / 61440
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 2 := by dsimp only [α]; linarith
  have hα_thresh : (512 : ℝ) / α ^ 4 < (w : ℝ) := by
    have h1 : (61440 : ℝ) / δ ≤ 61440 * (2 * Real.exp 8 * (J : ℝ) ^ 8) := by
      rw [div_le_iff₀ hδ_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 8 * (J : ℝ) ^ 8)).mp hδ_lb
      nlinarith
    have h2 : (512 : ℝ) / α ^ 4 = 512 * (61440 / δ) ^ 4 := by dsimp only [α]; field_simp
    have h3 : (512 : ℝ) * (61440 / δ) ^ 4 ≤ 512 * (61440 * (2 * Real.exp 8 * (J : ℝ) ^ 8)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 4) (by norm_num)
    have h4 : (512 : ℝ) * (61440 * (2 * Real.exp 8 * (J : ℝ) ^ 8)) ^ 4 < (w : ℝ) := by
      dsimp only [w]; exact_mod_cast hJ_thresh
    linarith
  -- Choose X₀ large enough for all asymptotic inequalities simultaneously
  have hlim_log : Tendsto (fun x : ℕ => (200 * Real.log (x : ℝ)) / (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul 200
    simpa [Function.comp_def, mul_div_assoc] using h2
  have hev_log := hlim_log.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 245760))
  let X₁ : ℕ := max 1000 (max (64 * M) (max (Nat.ceil (1024 / α ^ 2)) (max (Nat.ceil (2000 / δ))
    (Nat.ceil ((12 + 4 * (w : ℝ) ^ 2) * (245760 / δ))))))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hev_log
  let X₀ := max X₁ X₂
  refine ⟨X₀, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro x hx color s
  have hx_X₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_X₂ : X₂ ≤ x := (le_max_right _ _).trans hx
  have hx_1000 : 1000 ≤ x := (le_max_left _ _).trans hx_X₁
  have hx_64M : 64 * M ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx_X₁)
  have hx_big_n : Nat.ceil (1024 / α ^ 2) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx_X₁))
  have hx_big : 1024 / α ^ 2 ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx_big_n)
  have hx_2000δ_n : Nat.ceil (2000 / δ) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx_X₁)))
  have hx_2000δ : 2000 / δ ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx_2000δ_n)
  have hx_lin_n : Nat.ceil ((12 + 4 * (w : ℝ) ^ 2) * (245760 / δ)) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx_X₁)))
  have hx_lin : (12 + 4 * (w : ℝ) ^ 2) * (245760 / δ) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx_lin_n)
  have hx_pos_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlog_small : 200 * Real.log (x : ℝ) ≤ (δ / 245760) * (x : ℝ) :=
    ((div_lt_iff₀ hx_pos_r).mp (hX₂ x hx_X₂)).le
  have hconst_small : 12 + 4 * (w : ℝ) ^ 2 ≤ (δ / 245760) * (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx_lin (by positivity : (0 : ℝ) ≤ δ / 245760)
    have hc : δ / 245760 * ((12 + 4 * (w : ℝ) ^ 2) * (245760 / δ)) = 12 + 4 * (w : ℝ) ^ 2 := by
      field_simp [hδ_pos.ne']
    linarith
  -- Step 1: coprime set X ⊆ [x, x + x / 16)
  let X := (Finset.Ico x (x + x / 16)).filter (fun y => y.Coprime M)
  have hX_lb : 2 * s ≤ X.card := by
    have hcop := card_coprime_Ico_ge (a := x) (L := x / 16) hM_pos
    have hdiv_lb : x ≤ 32 * M * ((x / 16) / M) := by
      have h1 := Nat.div_add_mod (x / 16) M
      have h2 := Nat.mod_lt (x / 16) hM_pos
      have h3 := Nat.div_add_mod x 16
      have h4 := Nat.mod_lt x (by norm_num : 0 < 16)
      nlinarith
    have hXr : (δ / 32) * (x : ℝ) ≤ (X.card : ℝ) := by
      have h1 : (x : ℝ) / (32 * (M : ℝ)) ≤ (((x / 16) / M : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (by linarith only [hdiv_lb] : x ≤ x / 16 / M * (32 * M))
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M.totient)
      have h3 : (x : ℝ) / (32 * (M : ℝ)) * (M.totient : ℝ) = (δ / 32) * (x : ℝ) := by
        dsimp only [δ]; field_simp [(by exact_mod_cast hM_pos.ne' : (M : ℝ) ≠ 0)]
      have h4 : ((((x / 16) / M) * M.totient : ℕ) : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hcop
      push_cast at h4; linarith
    have hs_ub : (s : ℝ) ≤ (δ / 64) * (x : ℝ) :=
      Nat.floor_le (by positivity)
    exact_mod_cast (by linarith : (2 * s : ℝ) ≤ (X.card : ℝ))
  -- Step 2: monochromatic subset S' ⊆ X of exact size s
  obtain ⟨c, hXc_ge⟩ : ∃ c : Bool, s ≤ (X.filter (fun y => color (y ^ 2) = c)).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := X) (p := fun y => color (y ^ 2) = true)
    have hfalse : X.filter (fun y => ¬ color (y ^ 2) = true) = X.filter (fun y => color (y ^ 2) = false) := by
      ext y; cases color (y ^ 2) <;> simp
    rw [hfalse] at hpart
    by_cases h : s ≤ (X.filter (fun y => color (y ^ 2) = true)).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  refine ⟨c, ?_⟩
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hXc_ge
  have hS'_X : S' ⊆ X := hS'_sub.trans (Finset.filter_subset _ _)
  have hS'_bounds : ∀ t ∈ S', x ≤ t ∧ t < x + x / 16 := fun t ht =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hS'_X ht)).1
  have hS'_cop : ∀ t ∈ S', t.Coprime M := fun t ht =>
    (Finset.mem_filter.mp (hS'_X ht)).2
  have hS'_col : ∀ t ∈ S', color (t ^ 2) = c := fun t ht =>
    (Finset.mem_filter.mp (hS'_sub ht)).2
  -- Bounds on s, b = s / 4, q = b / 160
  have hs_ge_31 : 31 ≤ (s : ℝ) := by
    have h1 : (2000 : ℝ) ≤ δ * (x : ℝ) := by linarith only [(div_le_iff₀ hδ_pos).mp hx_2000δ]
    have h2 : (31.25 : ℝ) ≤ δ / 64 * (x : ℝ) := by linarith only [h1]
    have h3 : (31 : ℕ) ≤ s := Nat.le_floor (by norm_num; linarith only [h2])
    exact_mod_cast h3
  have hs_ge_31n : 31 ≤ s := by exact_mod_cast hs_ge_31
  let b : ℕ := s / 4
  have hb_ge7 : 7 ≤ b := by omega
  have hb_lb : (δ / 256) * (x : ℝ) - 2 ≤ (b : ℝ) := by
    have h1 : δ / 64 * (x : ℝ) - 1 ≤ (s : ℝ) := by
      have := Nat.lt_floor_add_one (δ / 64 * (x : ℝ)); linarith only [this]
    have h2 : (s : ℝ) - 3 ≤ 4 * (b : ℝ) := by
      have := Nat.div_add_mod s 4
      have := Nat.mod_lt s (by norm_num : 0 < 4)
      have hsle : s - 3 ≤ 4 * b := by omega
      have h3 : 3 ≤ s := by omega
      have hc := Nat.cast_le (α := ℝ).mpr hsle
      rw [Nat.cast_sub h3] at hc
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hc
    linarith only [h1, h2]
  let q : ℕ := b / 160
  have hq_lb : α * (x : ℝ) + (200 * Real.log (x : ℝ) + 10 + 4 * (w : ℝ) ^ 2) ≤ (q : ℝ) := by
    have h1 : (b : ℝ) - 159 ≤ 160 * (q : ℝ) := by
      have := Nat.div_add_mod b 160
      have := Nat.mod_lt b (by norm_num : 0 < 160)
      have : b ≤ 160 * q + 159 := by omega
      have hr : (b : ℝ) ≤ 160 * (q : ℝ) + 159 := by exact_mod_cast this
      linarith
    have h2 : (δ / 40960) * (x : ℝ) - 2 ≤ (q : ℝ) := by linarith
    have h3 : α * (x : ℝ) = (δ / 61440) * (x : ℝ) := rfl
    linarith
  -- Step 3: split S' into B₁, B₂ (each size b) and R (size s - 2 * b)
  obtain ⟨B₁, hB₁S', hB₁_card⟩ := Finset.exists_subset_card_eq (by omega : b ≤ S'.card)
  obtain ⟨B₂, hB₂_rem, hB₂_card⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_sdiff_of_subset hB₁S', hB₁_card]; omega : b ≤ (S' \ B₁).card)
  have hB₂S' : B₂ ⊆ S' := hB₂_rem.trans Finset.sdiff_subset
  have hB₁₂_disj : Disjoint B₁ B₂ := Finset.disjoint_of_subset_right hB₂_rem disjoint_sdiff_self_right
  let R := S' \ (B₁ ∪ B₂)
  have hR_card : s - 2 * b = R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hB₁S' hB₂S'),
        Finset.card_union_of_disjoint hB₁₂_disj, hB₁_card, hB₂_card, hS'_card]
    ring_nf
  have hB₁₂R_disj : Disjoint (B₁ ∪ B₂) R := disjoint_sdiff_self_right
  -- Step 4: for any B ⊆ S' of size b, |subsetSum (B.image (·^2))| ≥ (b - 8 * q) * x²
  let L : ℕ := (113 * b * x ^ 2) / 100
  have hbx_big : 100000 ≤ b * x ^ 2 := by
    calc 100000 ≤ 7 * 1000 ^ 2 := by norm_num
      _ ≤ b * x ^ 2 := Nat.mul_le_mul hb_ge7 (Nat.pow_le_pow_left hx_1000 2)
  have hL_ge30 : 30 ≤ L := by
    dsimp only [L]
    have : 100 * 30 ≤ 113 * (b * x ^ 2) := by omega
    rw [show 113 * b * x ^ 2 = 113 * (b * x ^ 2) by ring]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr this
  have hdense_B : ∀ B : Finset ℕ, B ⊆ S' → B.card = b →
      (∀ z ∈ subsetSum (B.image (· ^ 2)), z ≤ L) ∧
      84 * L ≤ 100 * (subsetSum (B.image (· ^ 2))).card := by
    intro B hBS' hBc
    have hsq_ub : ∀ y ∈ B, y ^ 2 ≤ (289 * x ^ 2 + 255) / 256 := fun y hy => by
      have hhi := (hS'_bounds y (hBS' hy)).2
      have h16 : 16 * y ≤ 17 * x := by
        have := Nat.mul_div_le x 16; omega
      have hsq : 256 * y ^ 2 ≤ 289 * x ^ 2 := by
        calc 256 * y ^ 2 = (16 * y) ^ 2 := by ring
          _ ≤ (17 * x) ^ 2 := Nat.pow_le_pow_left h16 2
          _ = 289 * x ^ 2 := by ring
      omega
    have hsum_le_L : ∀ z ∈ subsetSum (B.image (· ^ 2)), z ≤ L := fun z hz => by
      have h1 := subsetSum_le_sum hz
      have h2 : (B.image (· ^ 2)).sum id = ∑ y ∈ B, y ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num : 2 ≠ 0) h)]; rfl
      rw [h2] at h1
      have h3 : ∑ y ∈ B, y ^ 2 ≤ b * ((289 * x ^ 2 + 255) / 256) := by
        calc ∑ y ∈ B, y ^ 2 ≤ ∑ _ ∈ B, ((289 * x ^ 2 + 255) / 256) := Finset.sum_le_sum hsq_ub
          _ = b * ((289 * x ^ 2 + 255) / 256) := by simp [hBc]
      have h4 : b * ((289 * x ^ 2 + 255) / 256) ≤ L := by
        have hx2 : 1000000 ≤ x ^ 2 := by
          calc 1000000 = 1000 ^ 2 := by norm_num
            _ ≤ x ^ 2 := Nat.pow_le_pow_left hx_1000 2
        have hdiv : 256 * ((289 * x ^ 2 + 255) / 256) ≤ 289 * x ^ 2 + 255 := Nat.mul_div_le _ _
        have h256 : 256 * (b * ((289 * x ^ 2 + 255) / 256)) ≤ b * (289 * x ^ 2 + 255) := by
          calc 256 * (b * ((289 * x ^ 2 + 255) / 256))
              = b * (256 * ((289 * x ^ 2 + 255) / 256)) := by ring
            _ ≤ b * (289 * x ^ 2 + 255) := Nat.mul_le_mul_left b hdiv
        have hgap : 25500 * b + 25344 ≤ 28 * b * x ^ 2 := by
          calc 25500 * b + 25344 ≤ 28000000 * b := by omega
            _ = 28 * b * 1000000 := by ring
            _ ≤ 28 * b * x ^ 2 := Nat.mul_le_mul_left (28 * b) hx2
        have hLdiv : 113 * b * x ^ 2 ≤ 100 * L + 99 := by
          have hdm := Nat.div_add_mod (113 * b * x ^ 2) 100
          have hml := Nat.mod_lt (113 * b * x ^ 2) (by norm_num : 0 < 100)
          change 113 * b * x ^ 2 ≤ 100 * ((113 * b * x ^ 2) / 100) + 99
          omega
        have htot : 25600 * (b * ((289 * x ^ 2 + 255) / 256)) ≤ 25600 * L := by
          have hmid1 : 28900 * b * x ^ 2 + 25500 * b ≤ 28928 * b * x ^ 2 - 25344 :=
            Nat.le_sub_of_add_le (by linarith only [hgap])
          have hmid2 : 256 * (113 * b * x ^ 2 - 99) ≤ 256 * (100 * L) :=
            Nat.mul_le_mul_left 256 (Nat.sub_le_of_le_add (by linarith only [hLdiv]))
          calc 25600 * (b * ((289 * x ^ 2 + 255) / 256))
              = 100 * (256 * (b * ((289 * x ^ 2 + 255) / 256))) := by ring
            _ ≤ 100 * (b * (289 * x ^ 2 + 255)) := Nat.mul_le_mul_left 100 h256
            _ = 28900 * b * x ^ 2 + 25500 * b := by ring
            _ ≤ 28928 * b * x ^ 2 - 25344 := hmid1
            _ = 256 * (113 * b * x ^ 2 - 99) := by rw [Nat.mul_sub_left_distrib]; ring_nf
            _ ≤ 256 * (100 * L) := hmid2
            _ = 25600 * L := by ring
        exact Nat.le_of_mul_le_mul_left htot (by norm_num)
      exact h1.trans (h3.trans h4)
    refine ⟨hsum_le_L, ?_⟩
    obtain ⟨f, hf_sub, hf_disj⟩ := exists_disjoint_subsets 8 q B (by
      have := Nat.mul_div_le b 160; dsimp only [q]; omega)
    let Q₁ : Finset ℕ := (Finset.univ : Finset (Fin 8)).biUnion f
    have hQ₁_sub : Q₁ ⊆ B := Finset.biUnion_subset.mpr fun i _ => (hf_sub i).1
    have hQ₁_card : Q₁.card = 8 * q := by
      rw [Finset.card_biUnion (fun i _ j _ hne => hf_disj i j hne)]
      simp [fun i => (hf_sub i).2]
    let A_sq := Q₁.image (· ^ 2)
    let B_sq := B.image (· ^ 2)
    have hAB : A_sq ⊆ B_sq := Finset.image_subset_image hQ₁_sub
    have hinj_sq : Function.Injective (fun t : ℕ => t ^ 2) :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0)
    have hsdiff_card : (B_sq \ A_sq).card = b - 8 * q := by
      rw [Finset.card_sdiff_of_subset hAB, Finset.card_image_of_injective _ hinj_sq,
          Finset.card_image_of_injective _ hinj_sq, hBc, hQ₁_card]
    have hpos_sq : ∀ z ∈ B_sq \ A_sq, x ^ 2 ≤ z := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz).1
      exact Nat.pow_le_pow_left (hS'_bounds y (hBS' hy)).1 2
    have hfull : ∀ z ∈ B_sq \ A_sq, (subsetSumMod z A_sq).card = z := by
      intro z hz
      obtain ⟨m, hmB, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz).1
      have hmb := hS'_bounds m (hBS' hmB)
      have hm_cop := hS'_cop m (hBS' hmB)
      exact card_subsetSumMod_biUnion8_eq (by have := hmb.1; omega)
        (fun p hpr hpm => by
          by_contra hle; push Not at hle
          have hpp : p ∣ M := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpr⟩)
          exact hpr.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpp))
        f hf_disj
        (fun i => card_subsetSumMod_ge_quarter hα0 hα1 hα_thresh hx_big
          (fun t ht => hS'_bounds t (hBS' ((hf_sub i).1 ht)))
          hmb.1 (by have := hmb.2; omega) hm_cop (by rw [(hf_sub i).2]; exact hq_lb))
    have hmul := card_subsetSum_ge_mul hAB hpos_sq (by positivity : 0 < x ^ 2) hfull
    rw [hsdiff_card] at hmul
    have hq_20 : 19 * b ≤ 20 * (b - 8 * q) := by
      have := Nat.mul_div_le b 160; dsimp only [q]; omega
    have hL_le : 100 * L ≤ 113 * b * x ^ 2 := Nat.mul_div_le _ _
    have hscaled : 100 * (84 * L) ≤ 100 * (100 * (subsetSum (B.image (· ^ 2))).card) := by
      calc 100 * (84 * L) = 84 * (100 * L) := by ring
        _ ≤ 84 * (113 * b * x ^ 2) := Nat.mul_le_mul_left 84 hL_le
        _ = 9492 * (b * x ^ 2) := by ring
        _ ≤ 9500 * (b * x ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 500 * (19 * b) * x ^ 2 := by ring
        _ ≤ 500 * (20 * (b - 8 * q)) * x ^ 2 :=
            Nat.mul_le_mul_right (x ^ 2) (Nat.mul_le_mul_left 500 hq_20)
        _ = 100 * (100 * ((b - 8 * q) * x ^ 2)) := by ring
        _ ≤ 100 * (100 * (subsetSum (B.image (· ^ 2))).card) :=
            Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left 100 hmul)
    exact Nat.le_of_mul_le_mul_left hscaled (by norm_num)
  -- Step 5: combine B₁, B₂ via high-density pigeonhole, then extend with R
  have ⟨hB₁_ub, hB₁_lb⟩ := hdense_B B₁ hB₁S' hB₁_card
  have ⟨hB₂_ub, hB₂_lb⟩ := hdense_B B₂ hB₂S' hB₂_card
  have hinj_sq : Function.Injective (fun t : ℕ => t ^ 2) :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0)
  have hdisj_12_sq : Disjoint (B₁.image (· ^ 2)) (B₂.image (· ^ 2)) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hB₁₂_disj ha (hinj_sq heq ▸ hb')
  have hdisj_R_sq : Disjoint ((B₁ ∪ B₂).image (· ^ 2)) (R.image (· ^ 2)) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hB₁₂R_disj ha (hinj_sq heq ▸ hb')
  let lo : ℕ := (4 * L + 9) / 10
  let hi : ℕ := (16 * L) / 10
  have hcov_12 : ∀ n, lo ≤ n → n ≤ hi → n ∈ subsetSum ((B₁ ∪ B₂).image (· ^ 2)) := by
    intro n hlo hhi
    rw [Finset.image_union, subsetSum_union_eq_add hdisj_12_sq]
    exact add_contains_interval_of_dense hL_ge30 hB₁_ub hB₂_ub hB₁_lb hB₂_lb (by omega) (by omega)
  have hstep_R : ∀ r ∈ R.image (· ^ 2), r ≤ hi - lo + 1 := by
    intro r hr
    obtain ⟨t, htR, rfl⟩ := Finset.mem_image.mp hr
    have hhi := (hS'_bounds t ((Finset.mem_sdiff.mp htR).1)).2
    have h16 : 16 * t ≤ 17 * x := by have := Nat.mul_div_le x 16; omega
    have hsq : t ^ 2 ≤ 2 * x ^ 2 := by
      have h1 : 256 * t ^ 2 ≤ 289 * x ^ 2 := by
        calc 256 * t ^ 2 = (16 * t) ^ 2 := by ring
          _ ≤ (17 * x) ^ 2 := Nat.pow_le_pow_left h16 2
          _ = 289 * x ^ 2 := by ring
      have h2 : 256 * t ^ 2 ≤ 256 * (2 * x ^ 2) :=
        h1.trans ((Nat.mul_le_mul_right (x ^ 2) (by norm_num : 289 ≤ 512)).trans_eq (by ring))
      exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
    have hL_lb : 7 * x ^ 2 ≤ L := by
      have h1 : 7 * x ^ 2 * 100 ≤ 113 * b * x ^ 2 := by
        calc 7 * x ^ 2 * 100 = 700 * x ^ 2 := by ring
          _ ≤ 113 * b * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) (by omega : 700 ≤ 113 * b)
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr h1
    omega
  have hcov_all := subsetSum_extend_interval hdisj_R_sq (by omega : lo ≤ hi) hcov_12 hstep_R
  intro n hn_lo hn_hi
  have hlo_le_n : lo ≤ n := by
    have h1 : 100 * L ≤ 113 * b * x ^ 2 := Nat.mul_div_le _ _
    have h2 : 4 * b ≤ s := Nat.mul_div_le s 4
    have h3 : 1000 ≤ s * x ^ 2 := by
      have hx2 : 1000 ≤ x ^ 2 := by calc 1000 ≤ 1000 ^ 2 := by norm_num
        _ ≤ x ^ 2 := Nat.pow_le_pow_left hx_1000 2
      exact (by omega : 1000 ≤ s * 1000).trans (Nat.mul_le_mul_left s hx2)
    have h4 : 113 * b * x ^ 2 ≤ 113 * s * x ^ 2 / 4 := by
      have : 4 * (113 * b * x ^ 2) ≤ 113 * s * x ^ 2 := by
        have := Nat.mul_le_mul_right (113 * x ^ 2) h2; linarith only [this]
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by linarith only [this])
    have h5 : 100 * L ≤ 113 * b * x ^ 2 := h1
    have h6 : 400 * L ≤ 113 * s * x ^ 2 := by
      have := Nat.mul_le_mul_right (113 * x ^ 2) h2; linarith only [h5, this]
    have h7 : 10 * lo ≤ 4 * L + 9 := by have := Nat.mul_div_le (4 * L + 9) 10; change 10 * ((4 * L + 9) / 10) ≤ _; omega
    have h8 : 100 * lo ≤ 40 * L + 90 := by linarith only [h7]
    have h9 : 1000 * lo ≤ 113 * s * x ^ 2 + 900 := by linarith only [h6, h8]
    have h10 : 1000 * lo ≤ 120 * s * x ^ 2 := by linarith only [h9, h3]
    have h11 : 1000 * lo ≤ 1000 * n := by
      calc 1000 * lo ≤ 120 * s * x ^ 2 := h10
        _ = 10 * (12 * s * x ^ 2) := by ring
        _ ≤ 10 * (100 * n) := Nat.mul_le_mul_left 10 hn_lo
        _ = 1000 * n := by ring
    exact Nat.le_of_mul_le_mul_left h11 (by norm_num)
  have hn_le_ext : n ≤ hi + (R.image (· ^ 2)).sum id := by
    have hRsum : R.card * x ^ 2 ≤ (R.image (· ^ 2)).sum id := by
      rw [Finset.sum_image (fun a _ b' _ h => hinj_sq h)]
      calc R.card * x ^ 2 = ∑ _ ∈ R, x ^ 2 := by simp
        _ ≤ ∑ t ∈ R, t ^ 2 := Finset.sum_le_sum fun t ht =>
            Nat.pow_le_pow_left (hS'_bounds t (Finset.mem_sdiff.mp ht).1).1 2
    have h2b : 2 * b ≤ s := by have := Nat.mul_div_le s 4; omega
    have hRcard_ge : s ≤ 2 * R.card := by omega
    have h2n : 2 * n ≤ 2 * (R.image (· ^ 2)).sum id := by
      calc 2 * n ≤ s * x ^ 2 := hn_hi
        _ ≤ (2 * R.card) * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) hRcard_ge
        _ = 2 * (R.card * x ^ 2) := by ring
        _ ≤ 2 * (R.image (· ^ 2)).sum id := Nat.mul_le_mul_left 2 hRsum
    have hn_le_R : n ≤ (R.image (· ^ 2)).sum id := Nat.le_of_mul_le_mul_left h2n (by norm_num)
    exact hn_le_R.trans (Nat.le_add_left _ _)
  have hmem := hcov_all n hlo_le_n hn_le_ext
  obtain ⟨t, ht_pow, ht_sum⟩ := Finset.mem_image.mp hmem
  have ht_sub : t ⊆ S'.image (· ^ 2) := (Finset.mem_powerset.mp ht_pow).trans
    (Finset.union_subset (Finset.image_subset_image (Finset.union_subset hB₁S' hB₂S'))
      (Finset.image_subset_image Finset.sdiff_subset))
  refine ⟨t, ?_, ht_sum⟩
  intro y hy
  obtain ⟨u, huS', rfl⟩ := Finset.mem_image.mp (ht_sub hy)
  exact ⟨pow_pos (by have := (hS'_bounds u huS').1; omega) 2, ⟨u, sq u⟩, hS'_col u huS'⟩

/-- **Erdős Problem #843 (JSP-000699)**: under every two-coloring of the squares, every
sufficiently large natural number is a sum of distinct positive squares of one color. -/
theorem erdos_843 (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ x ∈ s, 0 < x ∧ IsSquare x ∧ color x = c) ∧ s.sum id = n := by
  obtain ⟨J, hJ2, hJ_thresh⟩ := exists_good_J
  let w : ℕ := 2 ^ (J + 1)
  let M : ℕ := primorial w
  let δ : ℝ := (M.totient : ℝ) / (M : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact div_pos (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos w))
      (by exact_mod_cast primorial_pos w)
  obtain ⟨X₀, hX₀_ge, hblock⟩ := block_covers_interval hJ2 hJ_thresh
  -- Also require X₀ large enough that δ / 64 * X₀ ≥ 100
  let Xstart : ℕ := max X₀ (Nat.ceil (6400 / δ))
  let sfun (x : ℕ) : ℕ := Nat.floor (δ / 64 * (x : ℝ))
  let lo (x : ℕ) : ℕ := (12 * sfun x * x ^ 2 + 99) / 100
  let hi (x : ℕ) : ℕ := (sfun x * x ^ 2) / 2
  -- Geometric step: x' = x + x / 4 gives consecutive overlapping intervals
  have hstep_ov : ∀ x : ℕ, Xstart ≤ x → lo (x + x / 4) ≤ hi x := by
    intro x hx
    have hx_ceil : 6400 / δ ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hx)
    have hx_1000 : 1000 ≤ x := hX₀_ge.trans ((le_max_left _ _).trans hx)
    have hs_ge100 : 100 ≤ sfun x := Nat.le_floor (by
      have := (div_le_iff₀ hδ_pos).mp hx_ceil; linarith)
    have hs_ratio : 100 * sfun (x + x / 4) ≤ 130 * sfun x := by
      have h1 : (sfun (x + x / 4) : ℝ) ≤ δ / 64 * ((x + x / 4 : ℕ) : ℝ) :=
        Nat.floor_le (by positivity)
      have h2 : δ / 64 * (x : ℝ) - 1 ≤ (sfun x : ℝ) := by
        have := Nat.lt_floor_add_one (δ / 64 * (x : ℝ)); linarith
      have h3 : ((x + x / 4 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (x : ℝ) := by
        have : 4 * (x / 4) ≤ x := Nat.mul_div_le x 4
        have : (4 : ℝ) * (x / 4 : ℕ) ≤ x := by exact_mod_cast this
        push_cast; linarith
      have hs100 : (100 : ℝ) ≤ (sfun x : ℝ) := by exact_mod_cast hs_ge100
      have hr : (100 : ℝ) * (sfun (x + x / 4) : ℝ) ≤ 130 * (sfun x : ℝ) := by nlinarith
      exact_mod_cast hr
    have hx_ratio : 4 * (x + x / 4) ≤ 5 * x := by have := Nat.mul_div_le x 4; omega
    have hsq_ratio : 16 * (x + x / 4) ^ 2 ≤ 25 * x ^ 2 := by
      calc 16 * (x + x / 4) ^ 2 = (4 * (x + x / 4)) ^ 2 := by ring
        _ ≤ (5 * x) ^ 2 := Nat.pow_le_pow_left hx_ratio 2
        _ = 25 * x ^ 2 := by ring
    have hbig : 10000 ≤ sfun x * x ^ 2 := by nlinarith
    have hprod : 1600 * sfun (x + x / 4) * (x + x / 4) ^ 2 ≤ 3250 * sfun x * x ^ 2 := by
      calc 1600 * sfun (x + x / 4) * (x + x / 4) ^ 2
          = (100 * sfun (x + x / 4)) * (16 * (x + x / 4) ^ 2) := by ring
        _ ≤ (130 * sfun x) * (25 * x ^ 2) := Nat.mul_le_mul hs_ratio hsq_ratio
        _ = 3250 * sfun x * x ^ 2 := by ring
    have hlo_mul : 100 * lo (x + x / 4) ≤ 12 * sfun (x + x / 4) * (x + x / 4) ^ 2 + 99 :=
      Nat.mul_div_le _ 100
    have hhi_mul : sfun x * x ^ 2 ≤ 2 * hi x + 1 := by
      have := Nat.div_add_mod (sfun x * x ^ 2) 2
      have := Nat.mod_lt (sfun x * x ^ 2) (by norm_num : 0 < 2)
      dsimp only [hi]; omega
    nlinarith
  -- Define strictly increasing sequence seq : ℕ → ℕ with seq 0 = Xstart, seq (i+1) = seq i + seq i / 4
  let seq : ℕ → ℕ := Nat.rec Xstart (fun _ prev => prev + prev / 4)
  have hseq_ge : ∀ i, Xstart ≤ seq i := by
    intro i; induction i with
    | zero => exact le_rfl
    | succ i ih => change Xstart ≤ seq i + seq i / 4; omega
  have hseq_inc : ∀ i, seq i < seq (i + 1) := fun i => by
    have : 1000 ≤ seq i := hX₀_ge.trans ((le_max_left _ _).trans (hseq_ge i))
    change seq i < seq i + seq i / 4; omega
  have hlo_mono : ∀ i, lo (seq i) ≤ lo (seq (i + 1)) := fun i => by
    have h1 : seq i ≤ seq (i + 1) := (hseq_inc i).le
    have h2 : sfun (seq i) ≤ sfun (seq (i + 1)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity))
    have hmul : sfun (seq i) * (seq i) ^ 2 ≤ sfun (seq (i + 1)) * (seq (i + 1)) ^ 2 :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 2)
    dsimp only [lo]
    exact Nat.div_le_div_right (by linarith)
  have hlo_unbdd : ∀ n : ℕ, ∃ i : ℕ, n < lo (seq i) := by
    intro n
    have hseq_lin : ∀ i, Xstart + i ≤ seq i := by
      intro i; induction i with
      | zero => simp [seq]
      | succ i ih => have := hseq_inc i; omega
    refine ⟨n + 1, ?_⟩
    have hx_ceil : 6400 / δ ≤ (seq (n + 1) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (hseq_ge (n + 1)))
    have hs1 : 100 ≤ sfun (seq (n + 1)) := Nat.le_floor (by
      have := (div_le_iff₀ hδ_pos).mp hx_ceil; linarith)
    have hsq : n + 1 ≤ (seq (n + 1)) ^ 2 := by
      have := hseq_lin (n + 1); nlinarith
    have hlo_ge : 12 * sfun (seq (n + 1)) * (seq (n + 1)) ^ 2 ≤ 100 * lo (seq (n + 1)) := by
      have := Nat.div_add_mod (12 * sfun (seq (n + 1)) * (seq (n + 1)) ^ 2 + 99) 100
      have := Nat.mod_lt (12 * sfun (seq (n + 1)) * (seq (n + 1)) ^ 2 + 99) (by norm_num : 0 < 100)
      dsimp only [lo]; omega
    nlinarith only [hs1, hsq, hlo_ge]
  -- Every n ≥ lo Xstart falls into some interval [lo (seq i), hi (seq i)]!
  refine Filter.eventually_atTop.mpr ⟨lo Xstart, ?_⟩
  intro n hn
  let P (i : ℕ) : Prop := n < lo (seq i)
  have hP_ex : ∃ i, P i := hlo_unbdd n
  let j := Nat.find hP_ex
  have hj_spec : n < lo (seq j) := Nat.find_spec hP_ex
  have hj_pos : 0 < j := by
    by_contra h0; have : j = 0 := by omega
    rw [this] at hj_spec; exact not_lt_of_ge hn hj_spec
  let i := j - 1
  have hi_eq : j = i + 1 := by omega
  have hn_lo_i : lo (seq i) ≤ n := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hP_ex (by omega : i < j) hlt
  have hn_hi_i : n ≤ hi (seq i) := by
    have hov := hstep_ov (seq i) (hseq_ge i)
    rw [hi_eq] at hj_spec
    exact (le_of_lt hj_spec).trans hov
  obtain ⟨c, hc⟩ := hblock (seq i) ((le_max_left _ _).trans (hseq_ge i)) color
  exact ⟨c, hc n (by
      have hdiv := Nat.div_add_mod (12 * sfun (seq i) * (seq i) ^ 2 + 99) 100
      have hmod := Nat.mod_lt (12 * sfun (seq i) * (seq i) ^ 2 + 99) (by norm_num : 0 < 100)
      change (12 * sfun (seq i) * (seq i) ^ 2 + 99) / 100 ≤ n at hn_lo_i
      change 12 * sfun (seq i) * (seq i) ^ 2 ≤ 100 * n
      omega) (by
      have hdiv := Nat.mul_div_le (sfun (seq i) * (seq i) ^ 2) 2
      change n ≤ (sfun (seq i) * (seq i) ^ 2) / 2 at hn_hi_i
      change 2 * n ≤ sfun (seq i) * (seq i) ^ 2
      omega)⟩

/-- Equivalent square-root index formulation of Erdős Problem #843 (JSP-000699). -/
theorem erdos_843.variants.finset_roots (color : ℕ → Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∃ c : Bool, ∃ s : Finset ℕ,
        (∀ k ∈ s, 0 < k ∧ color (k ^ 2) = c) ∧ ∑ k ∈ s, k ^ 2 = n := by
  filter_upwards [erdos_843 color] with n ⟨c, s, hs, hsum⟩
  let r : Finset ℕ := s.image Nat.sqrt
  refine ⟨c, r, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have ⟨hxpos, hsq, hcol⟩ := hs x hx
    obtain ⟨t, rfl⟩ := hsq
    have hsqrt : Nat.sqrt (t * t) = t := Nat.sqrt_eq t
    rw [hsqrt]
    refine ⟨?_, ?_⟩
    · by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hxpos
    · rwa [sq]
  · have hinj : Set.InjOn Nat.sqrt (s : Set ℕ) := by
      intro x hx y hy heq
      obtain ⟨tx, rfl⟩ := (hs x hx).2.1
      obtain ⟨ty, rfl⟩ := (hs y hy).2.1
      have : tx = ty := by simpa [Nat.sqrt_eq] using heq
      rw [this]
    rw [← hsum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨t, rfl⟩ := (hs x hx).2.1
    rw [Nat.sqrt_eq, sq, id_eq]

end Erdos843
