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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Kneser's Addition Theorem for Finite Abelian Groups

Self-contained Lean 4 formalization of Kneser's addition theorem following Matt DeVos's
short intersection–union proof (*arXiv:1303.3539*, 2013), together with the three
corollaries used in the elementary proof of Erdős Problem #843 (JSP-000699).
-/

@[expose] public section

open scoped Pointwise

namespace JSP000699Kneser

section Core

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The additive stabilizer subgroup `{g ∈ G | ∀ x, x ∈ S ↔ g + x ∈ S}` of a finset `S`. -/
def addStab (S : Finset G) : AddSubgroup G where
  carrier := {g | ∀ x, x ∈ S ↔ g + x ∈ S}
  zero_mem' x := by simp
  add_mem' {a b} ha hb x := by rw [add_assoc, hb x, ha (b + x)]
  neg_mem' {a} ha x := by
    have := ha (-a + x)
    simp only [add_neg_cancel_left] at this
    exact this.symm

omit [Fintype G] [DecidableEq G] in
lemma mem_addStab_iff {S : Finset G} {g : G} :
    g ∈ addStab S ↔ ∀ x, x ∈ S ↔ g + x ∈ S := Iff.rfl

/-- The finset of elements of an additive subgroup `H`. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G := by
  classical exact Finset.univ.filter (· ∈ H)

omit [DecidableEq G] in
lemma mem_subgroupFinset {H : AddSubgroup G} {x : G} :
    x ∈ subgroupFinset H ↔ x ∈ H := by
  classical simp [subgroupFinset]

omit [DecidableEq G] in
lemma card_subgroupFinset (H : AddSubgroup G) :
    (subgroupFinset H).card = Nat.card H := by
  classical
  rw [subgroupFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq G] in
lemma card_subgroupFinset_bot :
    (subgroupFinset (⊥ : AddSubgroup G)).card = 1 := by
  classical
  have h : subgroupFinset (⊥ : AddSubgroup G) = {0} := by
    ext x; simp [mem_subgroupFinset]
  rw [h, Finset.card_singleton]

omit [DecidableEq G] in
lemma card_subgroupFinset_pos (H : AddSubgroup G) : 0 < (subgroupFinset H).card :=
  Finset.card_pos.mpr ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩

omit [DecidableEq G] in
lemma card_subgroupFinset_mono {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    (subgroupFinset H₁).card ≤ (subgroupFinset H₂).card :=
  Finset.card_le_card fun _ hx => mem_subgroupFinset.mpr (h (mem_subgroupFinset.mp hx))

omit [DecidableEq G] in
lemma card_subgroupFinset_lt_of_lt {H₁ H₂ : AddSubgroup G} (h : H₁ < H₂) :
    (subgroupFinset H₁).card < (subgroupFinset H₂).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun _ hx => mem_subgroupFinset.mpr (h.le (mem_subgroupFinset.mp hx)), ?_⟩
  intro heq
  apply h.ne
  ext x
  have := Finset.ext_iff.mp heq x
  simpa [mem_subgroupFinset] using this

omit [DecidableEq G] in
lemma card_subgroupFinset_gt_one_of_ne_bot {H : AddSubgroup G} (h : H ≠ ⊥) :
    1 < (subgroupFinset H).card := by
  rw [← card_subgroupFinset_bot (G := G)]
  exact card_subgroupFinset_lt_of_lt (bot_lt_iff_ne_bot.mpr h)

omit [DecidableEq G] in
lemma eq_univ_of_addStab_eq_top {S : Finset G} (hS : S.Nonempty) (h : addStab S = ⊤) :
    S = Finset.univ := by
  rcases hS with ⟨s, hs⟩
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx : x - s ∈ addStab S := by rw [h]; trivial
  have := (mem_addStab_iff.mp hx s).mp hs
  rwa [sub_add_cancel] at this

omit [DecidableEq G] in
lemma card_subgroupFinset_dvd_card (H : AddSubgroup G) :
    (subgroupFinset H).card ∣ Fintype.card G := by
  rw [card_subgroupFinset, ← Nat.card_eq_fintype_card]
  exact ⟨H.index, (H.card_mul_index).symm⟩

omit [Fintype G] in
private lemma card_add_singleton_left (a : G) (S : Finset G) :
    (S.image (a + ·)).card = S.card :=
  Finset.card_image_of_injective S (add_right_injective a)

omit [Fintype G] in
private lemma add_shift_eq (S : Finset G) (g : G) :
    ({g} + S : Finset G) = S.image (g + ·) := by
  ext x; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
  exact ⟨fun ⟨_, rfl, b, hb, heq⟩ => ⟨b, hb, heq⟩, fun ⟨b, hb, heq⟩ => ⟨g, rfl, b, hb, heq⟩⟩

omit [Fintype G] in
private lemma addStab_shift (S : Finset G) (g : G) :
    addStab (S.image (g + ·)) = addStab S := by
  ext h
  simp only [mem_addStab_iff, Finset.mem_image]
  constructor
  · intro hh x
    have := hh (g + x)
    constructor
    · intro hx
      obtain ⟨y, hy, heq⟩ := this.mp ⟨x, hx, rfl⟩
      have : y = h + x := add_left_cancel (heq.trans (by abel))
      rwa [← this]
    · intro hhx
      obtain ⟨y, hy, heq⟩ := this.mpr ⟨h + x, hhx, by abel⟩
      have : y = x := add_left_cancel heq
      rwa [← this]
  · intro hh x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h + y, (hh y).mp hy, by abel⟩
    · rintro ⟨y, hy, heq⟩
      refine ⟨y - h, (hh (y - h)).mpr (by simpa [add_sub_cancel] using hy), ?_⟩
      apply add_left_cancel (a := 0)
      calc 0 + (g + (y - h)) = (g + y) - h := by abel
        _ = (h + x) - h := by rw [heq]
        _ = 0 + x := by abel

private lemma add_subgroupFinset_eq_of_le {C : Finset G} {H : AddSubgroup G}
    (hH : H ≤ addStab C) : C + subgroupFinset H = C := by
  ext x
  simp only [Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨c, hc, h, hh, rfl⟩
    rw [add_comm]
    exact (mem_addStab_iff.mp (hH hh) c).mp hc
  · intro hx
    exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩

private lemma subset_add_subgroupFinset (A : Finset G) (H : AddSubgroup G) :
    A ⊆ A + subgroupFinset H := fun a ha =>
  Finset.mem_add.mpr ⟨a, ha, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero a⟩

private lemma add_subgroupFinset_mono {A B : Finset G} {H₁ H₂ : AddSubgroup G}
    (hAB : A ⊆ B) (hH : H₁ ≤ H₂) :
    A + subgroupFinset H₁ ⊆ B + subgroupFinset H₂ := by
  intro x hx
  obtain ⟨a, ha, h, hh, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨a, hAB ha, h,
    mem_subgroupFinset.mpr (hH (mem_subgroupFinset.mp hh)), rfl⟩

private lemma addStab_add_subgroupFinset_ge (A : Finset G) (H : AddSubgroup G) :
    H ≤ addStab (A + subgroupFinset H) := by
  intro h hh x
  simp only [Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨a, ha, k, hk, rfl⟩
    exact ⟨a, ha, h + k, H.add_mem hh hk, by abel⟩
  · rintro ⟨a, ha, k, hk, heq⟩
    refine ⟨a, ha, k - h, H.sub_mem hk hh, ?_⟩
    calc a + (k - h) = (a + k) - h := by abel
      _ = (h + x) - h := by rw [heq]
      _ = x := by abel

private lemma card_coset_eq (a : G) (H : AddSubgroup G) :
    ((subgroupFinset H).image (a + ·)).card = (subgroupFinset H).card :=
  card_add_singleton_left a _

private lemma mem_coset_iff {a x : G} {H : AddSubgroup G} :
    x ∈ (subgroupFinset H).image (a + ·) ↔ x - a ∈ H := by
  simp only [Finset.mem_image, mem_subgroupFinset]
  constructor
  · rintro ⟨h, hh, rfl⟩; simpa using hh
  · intro h; exact ⟨x - a, h, add_sub_cancel a x⟩

private lemma card_image_quot_mul_card_H (S : Finset G) (H : AddSubgroup G)
    [DecidableEq (G ⧸ H)] :
    (S.image (QuotientAddGroup.mk : G → G ⧸ H)).card * (subgroupFinset H).card =
      (S + subgroupFinset H).card := by
  classical
  let q : G → G ⧸ H := QuotientAddGroup.mk
  let T := S.image q
  have hbij : S + subgroupFinset H = Finset.univ.filter (fun x : G => q x ∈ T) := by
    ext x
    simp only [Finset.mem_add, mem_subgroupFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, T, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [QuotientAddGroup.eq]
      have hneg : -s + (s + h) = h := by abel
      rw [hneg]; exact hh
    · rintro ⟨s, hs, hsq⟩
      have hneg : -s + x ∈ H := QuotientAddGroup.eq.mp hsq
      exact ⟨s, hs, -s + x, hneg, by abel⟩
  rw [hbij]
  have hpart : (Finset.univ.filter (fun x : G => q x ∈ T)).card =
      ∑ t ∈ T, (Finset.univ.filter (fun x : G => q x = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  have hfib : ∀ t ∈ T, (Finset.univ.filter (fun x : G => q x = t)).card = (subgroupFinset H).card := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.card_bij (fun x _ => -a + x) ?_ ?_ ?_
    · intro x hx
      rw [mem_subgroupFinset]
      exact QuotientAddGroup.eq.mp ((Finset.mem_filter.mp hx).2).symm
    · intro x₁ _ x₂ _ h; exact add_left_cancel h
    · intro h hh
      refine ⟨a + h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      symm; rw [QuotientAddGroup.eq]
      have hneg : -a + (a + h) = h := by abel
      rw [hneg]; exact mem_subgroupFinset.mp hh
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma card_subgroupFinset_dvd_of_le_stab {S : Finset G} {H : AddSubgroup G}
    (hH : H ≤ addStab S) : (subgroupFinset H).card ∣ S.card := by
  classical
  have := card_image_quot_mul_card_H S H
  rw [add_subgroupFinset_eq_of_le hH] at this
  exact ⟨_, this.symm.trans (mul_comm _ _)⟩

private lemma exists_coset_not_subset {S : Finset G} {H : AddSubgroup G}
    (hK : addStab S = ⊥) (hH : H ≠ ⊥) :
    ∃ s ∈ S, ¬ ((subgroupFinset H).image (s + ·) ⊆ S) := by
  by_contra hall
  push Not at hall
  have hle : H ≤ addStab S := by
    intro h hh x
    constructor
    · intro hx
      exact hall x hx (Finset.mem_image.mpr ⟨h, mem_subgroupFinset.mpr hh, add_comm x h⟩)
    · intro hhx
      exact hall (h + x) hhx (Finset.mem_image.mpr ⟨-h, mem_subgroupFinset.mpr (H.neg_mem hh), by abel⟩)
  exact hH (le_bot_iff.mp (hK ▸ hle))

private lemma add_inter_coset_subset {A B : Finset G} {a b : G} {H : AddSubgroup G} :
    (A ∩ (subgroupFinset H).image (a + ·)) + (B ∩ (subgroupFinset H).image (b + ·)) ⊆
      (subgroupFinset H).image ((a + b) + ·) := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
  rw [mem_coset_iff]
  have huH : u - a ∈ H := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
  have hvH : v - b ∈ H := mem_coset_iff.mp (Finset.mem_inter.mp hv).2
  have : u + v - (a + b) = (u - a) + (v - b) := by abel
  rw [this]
  exact H.add_mem huH hvH

private lemma stab_union_partial_coset {C D : Finset G} {H : AddSubgroup G} {c : G}
    (hC : addStab C = H) (hC_disj : Disjoint C ((subgroupFinset H).image (c + ·)))
    (hD_sub : D ⊆ (subgroupFinset H).image (c + ·))
    (hD_ne : D.Nonempty) (hD_lt : D.card < (subgroupFinset H).card) :
    addStab (C ∪ D) = addStab D ∧ addStab D < H := by
  have hSD_le_H : addStab D ≤ H := by
    intro g hg
    obtain ⟨d, hd⟩ := hD_ne
    have hgd : g + d ∈ D := (mem_addStab_iff.mp hg d).mp hd
    have hdH : d - c ∈ H := mem_coset_iff.mp (hD_sub hd)
    have hgdH : g + d - c ∈ H := mem_coset_iff.mp (hD_sub hgd)
    have : g = (g + d - c) - (d - c) := by abel
    rw [this]; exact H.sub_mem hgdH hdH
  have hSD_lt_H : addStab D < H := by
    refine lt_of_le_of_ne hSD_le_H ?_
    intro heq
    obtain ⟨d, hd⟩ := hD_ne
    have hfull : (subgroupFinset H).image (c + ·) ⊆ D := by
      intro x hx
      have hxH : x - d ∈ H := by
        have hxc := mem_coset_iff.mp hx
        have hdc := mem_coset_iff.mp (hD_sub hd)
        have : x - d = (x - c) - (d - c) := by abel
        rw [this]; exact H.sub_mem hxc hdc
      have := (mem_addStab_iff.mp (heq ▸ hxH) d).mp hd
      rwa [sub_add_cancel] at this
    have : (subgroupFinset H).card ≤ D.card := by
      rw [← card_coset_eq c H]; exact Finset.card_le_card hfull
    omega
  refine ⟨le_antisymm ?_ ?_, hSD_lt_H⟩
  · intro g hg
    -- Count |(C ∪ D) ∩ (c + H)| = |D| ∈ (0, |H|). Shifting by g maps (c + H) to a coset
    -- meeting (C ∪ D) in |D| elements; every coset other than (c + H) meets C ∪ D in 0 or |H|.
    have hgc : g + c ∈ (subgroupFinset H).image (c + ·) := by
      by_contra hnot
      -- (g + c + H) is disjoint from (c + H)
      have hdisj : Disjoint ((subgroupFinset H).image ((g + c) + ·)) ((subgroupFinset H).image (c + ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x - (g + c) ∈ H := mem_coset_iff.mp hx1
        have h2 : x - c ∈ H := mem_coset_iff.mp hx2
        have : (g + c) - c ∈ H := by
          have heq : (g + c) - c = (x - c) - (x - (g + c)) := by abel
          rw [heq]; exact H.sub_mem h2 h1
        exact hnot (mem_coset_iff.mpr this)
      have hcard_eq : ((C ∪ D) ∩ (subgroupFinset H).image ((g + c) + ·)).card = D.card := by
        refine Finset.card_bij (fun x _ => x - g) ?_ ?_ ?_
        · intro x hx
          have ⟨hxCD, hxc⟩ := Finset.mem_inter.mp hx
          have hsub : x - g ∈ C ∪ D := by
            have := (mem_addStab_iff.mp hg (x - g)).mpr (by simpa [add_sub_cancel] using hxCD)
            exact this
          have hcos : x - g ∈ (subgroupFinset H).image (c + ·) := by
            rw [mem_coset_iff]
            have := mem_coset_iff.mp hxc
            rwa [show x - g - c = x - (g + c) by abel]
          rcases Finset.mem_union.mp hsub with h1 | h2
          · exact (Finset.disjoint_left.mp hC_disj h1 hcos).elim
          · exact h2
        · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
        · intro d hd
          refine ⟨g + d, Finset.mem_inter.mpr ⟨(mem_addStab_iff.mp hg d).mp (Finset.mem_union_right C hd), ?_⟩,
            add_sub_cancel_left g d⟩
          rw [mem_coset_iff]
          have := mem_coset_iff.mp (hD_sub hd)
          rwa [show g + d - (g + c) = d - c by abel]
      have hsub_C : (C ∪ D) ∩ (subgroupFinset H).image ((g + c) + ·) =
          C ∩ (subgroupFinset H).image ((g + c) + ·) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hx⟩
          · exact ⟨h1, hx⟩
          · exact (Finset.disjoint_left.mp hdisj hx (hD_sub h2)).elim
        · rintro ⟨h1, hx⟩; exact ⟨Or.inl h1, hx⟩
      rw [hsub_C] at hcard_eq
      by_cases hmeet : (C ∩ (subgroupFinset H).image ((g + c) + ·)).Nonempty
      · obtain ⟨y, hy⟩ := hmeet
        have ⟨hyC, hycos⟩ := Finset.mem_inter.mp hy
        have hfull : (subgroupFinset H).image ((g + c) + ·) ⊆ C := by
          intro x hx
          have hxy : x - y ∈ H := by
            have h1 := mem_coset_iff.mp hx
            have h2 := mem_coset_iff.mp hycos
            have heq : x - y = (x - (g + c)) - (y - (g + c)) := by abel
            rw [heq]; exact H.sub_mem h1 h2
          have := (mem_addStab_iff.mp (hC.symm ▸ hxy) y).mp hyC
          rwa [sub_add_cancel] at this
        have : C ∩ (subgroupFinset H).image ((g + c) + ·) = (subgroupFinset H).image ((g + c) + ·) :=
          Finset.inter_eq_right.mpr hfull
        rw [this, card_coset_eq] at hcard_eq
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hmeet, Finset.card_empty] at hcard_eq
        have := hD_ne.card_pos; omega
    have hgH : g ∈ H := by
      have := mem_coset_iff.mp hgc
      simpa using this
    rw [mem_addStab_iff]
    intro x
    have hxCD := mem_addStab_iff.mp hg x
    constructor
    · intro hxD
      have hcos : g + x ∈ (subgroupFinset H).image (c + ·) := by
        rw [mem_coset_iff]
        have := mem_coset_iff.mp (hD_sub hxD)
        have heq : g + x - c = g + (x - c) := by abel
        rw [heq]; exact H.add_mem hgH this
      rcases Finset.mem_union.mp (hxCD.mp (Finset.mem_union_right C hxD)) with h1 | h2
      · exact (Finset.disjoint_left.mp hC_disj h1 hcos).elim
      · exact h2
    · intro hgxD
      have hcos : x ∈ (subgroupFinset H).image (c + ·) := by
        rw [mem_coset_iff]
        have := mem_coset_iff.mp (hD_sub hgxD)
        have heq : x - c = (g + x - c) - g := by abel
        rw [heq]; exact H.sub_mem this hgH
      rcases Finset.mem_union.mp (hxCD.mpr (Finset.mem_union_right C hgxD)) with h1 | h2
      · exact (Finset.disjoint_left.mp hC_disj h1 hcos).elim
      · exact h2
  · intro g hg x
    have hgH : g ∈ H := hSD_le_H hg
    simp only [Finset.mem_union]
    exact or_congr (mem_addStab_iff.mp (hC.symm ▸ hgH) x) (mem_addStab_iff.mp hg x)

end Core

/-- DeVos's short intersection–union proof of Kneser's addition theorem. -/
theorem kneser.{u} :
    ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty →
      (A + subgroupFinset (addStab (A + B))).card +
        (B + subgroupFinset (addStab (A + B))).card ≤
        (A + B).card + (subgroupFinset (addStab (A + B))).card := by
  suffices hmain : ∀ m : ℕ, ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ m →
      (A + subgroupFinset (addStab (A + B))).card +
        (B + subgroupFinset (addStab (A + B))).card ≤
        (A + B).card + (subgroupFinset (addStab (A + B))).card by
    intro G _ _ _ A B hA hB
    exact hmain ((A + B).card + A.card) A B hA hB le_rfl
  intro m
  induction m with
  | zero =>
    intro G _ _ _ A B hA _ hm
    have := hA.card_pos; omega
  | succ m ih =>
    intro G _ _ _ A B hA hB hm
    classical
    set K : AddSubgroup G := addStab (A + B)
    -- Case 1: K ≠ ⊥, pass to quotient G ⧸ K
    by_cases hK : K ≠ ⊥
    · let q : G →+ G ⧸ K := QuotientAddGroup.mk' K
      let qA : Finset (G ⧸ K) := A.image q
      let qB : Finset (G ⧸ K) := B.image q
      have hqA : qA.Nonempty := hA.image q
      have hqB : qB.Nonempty := hB.image q
      have hqAB_eq : qA + qB = (A + B).image q := by
        ext z; simp only [Finset.mem_add, Finset.mem_image, qA, qB]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (map_add q a b).symm⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨a, ha, b, hb, rfl⟩ := hx
          exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, map_add q a b⟩
      have hstab_q : addStab (qA + qB) = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro z hz
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
        have hgK : g ∈ K := by
          rw [mem_addStab_iff]
          intro x
          have hzx := mem_addStab_iff.mp hz (q x)
          rw [hqAB_eq] at hzx
          have hiff : ∀ y : G, q y ∈ (A + B).image q ↔ y ∈ A + B := fun y => by
            rw [Finset.mem_image]
            constructor
            · rintro ⟨w, hw, hwy⟩
              have hd : -w + y ∈ K := QuotientAddGroup.eq.mp hwy
              have := (mem_addStab_iff.mp hd w).mp hw
              have heq : -w + y + w = y := by abel
              rwa [heq] at this
            · intro hy; exact ⟨y, hy, rfl⟩
          have hqgx : (QuotientAddGroup.mk g : G ⧸ K) + q x = q (g + x) := (map_add q g x).symm
          rw [hqgx, hiff x, hiff (g + x)] at hzx
          exact hzx
        change (QuotientAddGroup.mk g : G ⧸ K) = 0
        rw [show (0 : G ⧸ K) = QuotientAddGroup.mk 0 from rfl, QuotientAddGroup.eq]
        simpa using hgK
      have hK_gt1 : 1 < (subgroupFinset K).card := card_subgroupFinset_gt_one_of_ne_bot hK
      have hmulAB : (qA + qB).card * (subgroupFinset K).card = (A + B).card := by
        rw [hqAB_eq, show (⇑q : G → G ⧸ K) = QuotientAddGroup.mk from rfl,
            card_image_quot_mul_card_H, add_subgroupFinset_eq_of_le le_rfl]
      have hmulA : qA.card * (subgroupFinset K).card = (A + subgroupFinset K).card :=
        card_image_quot_mul_card_H A K
      have hmulB : qB.card * (subgroupFinset K).card = (B + subgroupFinset K).card :=
        card_image_quot_mul_card_H B K
      have hlt_m : (qA + qB).card + qA.card ≤ m := by
        have h1 : (qA + qB).card < (A + B).card := by
          have hpos : 0 < (qA + qB).card := (hqA.add hqB).card_pos
          calc (qA + qB).card = (qA + qB).card * 1 := (mul_one _).symm
            _ < (qA + qB).card * (subgroupFinset K).card := Nat.mul_lt_mul_of_pos_left hK_gt1 hpos
            _ = (A + B).card := hmulAB
        have h2 : qA.card ≤ A.card := Finset.card_image_le
        omega
      have hi := ih qA qB hqA hqB hlt_m
      rw [hstab_q, card_subgroupFinset_bot] at hi
      have hbot_add : ∀ S : Finset (G ⧸ K), S + subgroupFinset (⊥ : AddSubgroup (G ⧸ K)) = S :=
        fun S => add_subgroupFinset_eq_of_le bot_le
      rw [hbot_add qA, hbot_add qB] at hi
      have hscaled := Nat.mul_le_mul_right (subgroupFinset K).card hi
      nlinarith [hmulAB, hmulA, hmulB, hscaled]
    · -- Case 2: K = ⊥
      push Not at hK
      rw [hK, card_subgroupFinset_bot, add_subgroupFinset_eq_of_le bot_le,
          add_subgroupFinset_eq_of_le bot_le]
      -- Goal: A.card + B.card ≤ (A + B).card + 1
      by_contra hbad
      push Not at hbad
      -- Base: |A| = 1
      have hA_gt1 : 1 < A.card := by
        by_contra hle
        have h1 : A.card = 1 := by have := hA.card_pos; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, add_shift_eq, card_add_singleton_left, Finset.card_singleton] at hbad
        omega
      -- Choose distinct a, a' ∈ A
      obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp hA_gt1
      -- a' - a ∉ addStab B (since addStab B ≤ addStab (A + B) = ⊥)
      have hnot_stab : a' - a ∉ addStab B := by
        intro hs
        have hmemK : a' - a ∈ K := by
          rw [mem_addStab_iff]; intro x
          simp only [Finset.mem_add]
          constructor
          · rintro ⟨u, hu, v, hv, rfl⟩
            exact ⟨u, hu, (a' - a) + v, (mem_addStab_iff.mp hs v).mp hv, by abel⟩
          · rintro ⟨u, hu, v, hv, heq⟩
            refine ⟨u, hu, -(a' - a) + v, (mem_addStab_iff.mp (addStab B |>.neg_mem hs) v).mp hv, ?_⟩
            calc u + (-(a' - a) + v) = -(a' - a) + (u + v) := by abel
              _ = -(a' - a) + ((a' - a) + x) := by rw [heq]
              _ = x := by abel
        have : a' - a = 0 := by rwa [hK, AddSubgroup.mem_bot] at hmemK
        exact hne (sub_eq_zero.mp this).symm
      -- Find b ∈ B with b + (a' - a) ∉ B
      have hb_ex : ∃ b ∈ B, (a' - a) + b ∉ B := by
        by_contra hall
        push Not at hall
        apply hnot_stab
        rw [mem_addStab_iff]
        have hsub : B.image ((a' - a) + ·) ⊆ B := by
          intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; exact hall b hb
        have heq : B.image ((a' - a) + ·) = B :=
          Finset.eq_of_subset_of_card_le hsub (card_add_singleton_left _ _).ge
        intro x; constructor
        · exact hall x
        · intro hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq.symm ▸ hx)
          exact (add_left_cancel hyx) ▸ hy
      obtain ⟨b₀, hb₀, hb₀_out⟩ := hb_ex
      -- Shift B to B' = B.image ((a - b₀) + ·), preserving all cardinalities and stabilizer!
      let g₀ := a - b₀
      let B' := B.image (g₀ + ·)
      have hB'_card : B'.card = B.card := card_add_singleton_left g₀ B
      have hAB'_eq : A + B' = (A + B).image (g₀ + ·) := by
        ext x; simp only [Finset.mem_add, Finset.mem_image, B']
        constructor
        · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by abel⟩
        · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
          exact ⟨u, hu, g₀ + v, ⟨v, hv, rfl⟩, by abel⟩
      have hAB'_card : (A + B').card = (A + B).card := by
        rw [hAB'_eq, card_add_singleton_left]
      have hstab_AB' : addStab (A + B') = ⊥ := by
        rw [hAB'_eq, addStab_shift]; exact hK
      have hB'_ne : B'.Nonempty := hB.image _
      have ha_inter : a ∈ A ∩ B' :=
        Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨b₀, hb₀, by simp [g₀]⟩⟩
      have ha'_not : a' ∉ A ∩ B' := by
        intro hmem
        obtain ⟨v, hv, hva'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem).2
        have hv_eq : v = (a' - a) + b₀ := by
          have : a - b₀ + v = a' := hva'
          calc v = (a - b₀ + v) - (a - b₀) := by abel
            _ = a' - (a - b₀) := by rw [this]
            _ = (a' - a) + b₀ := by abel
        exact hb₀_out (hv_eq ▸ hv)
      -- Now work with A and B' (replace B by B')
      clear_value K
      have hI_ne : (A ∩ B').Nonempty := ⟨a, ha_inter⟩
      have hI_lt : (A ∩ B').card < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => ha'_not ((Finset.ext_iff.mp heq a').mpr ha')⟩
      have hU_ne : (A ∪ B').Nonempty := hA.mono Finset.subset_union_left
      have hbad' : (A + B').card + 1 < A.card + B'.card := by omega
      -- Define convergent: C ⊆ A + B' ∧ |A ∩ B'| + |(A ∪ B') + S(C)| ≤ |C| + |S(C)|
      let isConv (C : Finset G) : Prop :=
        C ⊆ A + B' ∧ (A ∩ B').card + ((A ∪ B') + subgroupFinset (addStab C)).card ≤
          C.card + (subgroupFinset (addStab C)).card
      -- Existence: C₀ = (A ∩ B') + (A ∪ B') is a convergent
      let C₀ := (A ∩ B') + (A ∪ B')
      have hC₀_sub : C₀ ⊆ A + B' := by
        intro x hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        have ⟨huA, huB⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_union.mp hv with hvA | hvB
        · exact Finset.mem_add.mpr ⟨v, hvA, u, huB, add_comm v u⟩
        · exact Finset.mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
      have hC₀_conv : isConv C₀ := by
        refine ⟨hC₀_sub, ?_⟩
        have hlt_c₀ : C₀.card + (A ∩ B').card ≤ m := by
          have : C₀.card ≤ (A + B').card := Finset.card_le_card hC₀_sub
          omega
        have hi := ih (A ∩ B') (A ∪ B') hI_ne hU_ne hlt_c₀
        change (A ∩ B' + subgroupFinset (addStab C₀)).card +
            (A ∪ B' + subgroupFinset (addStab C₀)).card ≤
          C₀.card + (subgroupFinset (addStab C₀)).card at hi
        have h1 : (A ∩ B').card ≤ (A ∩ B' + subgroupFinset (addStab C₀)).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        omega
      -- Pick a convergent C minimizing (subgroupFinset (addStab C)).card
      let convSizes : Finset ℕ := (Finset.univ : Finset (Finset G)).filter isConv |>.image
        (fun C => (subgroupFinset (addStab C)).card)
      have hcs_ne : convSizes.Nonempty := ⟨_, Finset.mem_image.mpr ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀_conv⟩, rfl⟩⟩
      let hmin := convSizes.min' hcs_ne
      obtain ⟨C, hC_filt, hC_hmin⟩ := Finset.mem_image.mp (Finset.min'_mem convSizes hcs_ne)
      have hC_conv : isConv C := (Finset.mem_filter.mp hC_filt).2
      set H : AddSubgroup G := addStab C
      have hH_min : ∀ C' : Finset G, isConv C' → (subgroupFinset H).card ≤ (subgroupFinset (addStab C')).card := by
        intro C' hC'
        rw [hC_hmin]
        exact Finset.min'_le convSizes _ (Finset.mem_image.mpr ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩, rfl⟩)
      -- If H = ⊥, contradiction immediately!
      have hH_ne : H ≠ ⊥ := by
        intro hbot
        have hci : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_conv.2
        have hH1 : (subgroupFinset H).card = 1 := by rw [hbot, card_subgroupFinset_bot]
        have hC_le : C.card ≤ (A + B').card := Finset.card_le_card hC_conv.1
        have hU_le : (A ∪ B').card ≤ ((A ∪ B') + subgroupFinset H).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        have hIU : (A ∩ B').card + (A ∪ B').card = A.card + B'.card :=
          Finset.card_inter_add_card_union A B'
        omega
      -- Choose a₁ ∈ A, b₁ ∈ B' such that (a₁ + b₁) + H ⊄ A + B'
      obtain ⟨x₀, hx₀, hx₀_not⟩ := exists_coset_not_subset hstab_AB' hH_ne
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Finset.mem_add.mp hx₀
      let cos := (subgroupFinset H).image ((a₁ + b₁) + ·)
      have hC_disj : Disjoint C cos := by
        rw [Finset.disjoint_left]
        intro x hxC hxcos
        apply hx₀_not
        intro y hycos
        have hyx : y - x ∈ H := by
          have h1 := mem_coset_iff.mp hycos
          have h2 := mem_coset_iff.mp hxcos
          have heq : y - x = (y - (a₁ + b₁)) - (x - (a₁ + b₁)) := by abel
          rw [heq]; exact H.sub_mem h1 h2
        have hyx' : y - x ∈ addStab C := hyx
        have hyC := (mem_addStab_iff.mp hyx' x).mp hxC
        exact hC_conv.1 (by rwa [sub_add_cancel] at hyC)
      -- Note C is nonempty
      have hC_ne : C.Nonempty := by
        by_contra he
        have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        have hci : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_conv.2
        have h1 : (subgroupFinset H).card ≤ ((A ∪ B') + subgroupFinset H).card := by
          obtain ⟨u, hu⟩ := hU_ne
          calc (subgroupFinset H).card = ((subgroupFinset H).image (u + ·)).card := (card_coset_eq u H).symm
            _ ≤ ((A ∪ B') + subgroupFinset H).card := Finset.card_le_card fun x hx => by
              obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_add.mpr ⟨u, hu, h, hh, rfl⟩
        have h2 := hI_ne.card_pos
        rw [hempty, Finset.card_empty] at hci; omega
      -- Define A₁, A₂, B₁, B₂
      let cA := (subgroupFinset H).image (a₁ + ·)
      let cB := (subgroupFinset H).image (b₁ + ·)
      let A₁ := A ∩ cA
      let A₂ := A ∩ cB
      let B₁ := B' ∩ cB
      let B₂ := B' ∩ cA
      have hA₁_ne : A₁.Nonempty := ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, mem_coset_iff.mpr (by simp [H.zero_mem])⟩⟩
      have hB₁_ne : B₁.Nonempty := ⟨b₁, Finset.mem_inter.mpr ⟨hb₁, mem_coset_iff.mpr (by simp [H.zero_mem])⟩⟩
      -- Generic helper for i = 1, 2
      have heq1_fn : ∀ (Ai Bi : Finset G) (ca cb : G),
          Ai = A ∩ (subgroupFinset H).image (ca + ·) →
          Bi = B' ∩ (subgroupFinset H).image (cb + ·) →
          ca + cb = a₁ + b₁ → Ai.Nonempty → Bi.Nonempty →
          let Hi := addStab (Ai + Bi)
          Hi < H ∧
          ((A ∪ B') + subgroupFinset H).card - ((A ∪ B') + subgroupFinset Hi).card +
            (Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card <
            (subgroupFinset H).card ∧
          Ai.card + Bi.card + (subgroupFinset Hi).card ≤ (subgroupFinset H).card ∧
          ((A ∪ B') + subgroupFinset H).card + (A ∩ B').card + (Ai + Bi).card ≤
            (A + B').card + (subgroupFinset H).card ∧
          ((A ∪ B') + subgroupFinset H).card + (A ∩ B').card + Ai.card + Bi.card ≤
            (A + B').card + (subgroupFinset H).card + (subgroupFinset Hi).card := by
        intro Ai Bi ca cb hAi_def hBi_def hsum_ab hAi_ne hBi_ne
        let Hi := addStab (Ai + Bi)
        have hAiBi_sub_cos : Ai + Bi ⊆ cos := by
          rw [hAi_def, hBi_def]
          intro x hx
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
          rw [mem_coset_iff]
          have h1 := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
          have h2 := mem_coset_iff.mp (Finset.mem_inter.mp hv).2
          have heq : u + v - (a₁ + b₁) = (u - ca) + (v - cb) := by
            rw [← hsum_ab]; abel
          rw [heq]; exact H.add_mem h1 h2
        have hAiBi_sub_AB' : Ai + Bi ⊆ A + B' := by
          intro x hx
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
          rw [hAi_def] at hu; rw [hBi_def] at hv
          exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
        have hAiBi_lt_cos : (Ai + Bi).card < (subgroupFinset H).card := by
          have hne_cos : Ai + Bi ≠ cos := fun heq => hx₀_not (by
            change cos ⊆ A + B'; rw [← heq]; exact hAiBi_sub_AB')
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAiBi_sub_cos, hne_cos⟩)
          rwa [card_coset_eq] at this
        have hC_disj_i : Disjoint C (Ai + Bi) := Finset.disjoint_of_subset_right hAiBi_sub_cos hC_disj
        have ⟨hstab_Ci, hHi_lt_H⟩ := stab_union_partial_coset rfl hC_disj hAiBi_sub_cos
          (hAi_ne.add hBi_ne) hAiBi_lt_cos
        let Ci := C ∪ (Ai + Bi)
        have hCi_sub : Ci ⊆ A + B' := Finset.union_subset hC_conv.1 hAiBi_sub_AB'
        have hCi_not_conv : ¬ isConv Ci := fun hconv =>
          not_lt_of_ge (hH_min Ci hconv) (by rw [hstab_Ci]; exact card_subgroupFinset_lt_of_lt hHi_lt_H)
        have hCi_ineq : Ci.card + (subgroupFinset Hi).card <
            (A ∩ B').card + ((A ∪ B') + subgroupFinset Hi).card := by
          by_contra hge; push Not at hge
          exact hCi_not_conv ⟨hCi_sub, by rwa [hstab_Ci]⟩
        have hCi_card : Ci.card = C.card + (Ai + Bi).card :=
          Finset.card_union_of_disjoint hC_disj_i
        have hAiBi_lt_AB' : (Ai + Bi).card < (A + B').card := by
          have hC_le_sum : C.card + (Ai + Bi).card ≤ (A + B').card :=
            hCi_card ▸ Finset.card_le_card hCi_sub
          have := hC_ne.card_pos; omega
        have hAi_le_A : Ai.card ≤ A.card := by
          rw [hAi_def]; exact Finset.card_le_card Finset.inter_subset_left
        have hIH_i := ih Ai Bi hAi_ne hBi_ne (by omega)
        change (Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card ≤
          (Ai + Bi).card + (subgroupFinset Hi).card at hIH_i
        have hUH_ge : ((A ∪ B') + subgroupFinset Hi).card ≤ ((A ∪ B') + subgroupFinset H).card :=
          Finset.card_le_card (add_subgroupFinset_mono Finset.Subset.rfl hHi_lt_H.le)
        have hc : (A ∩ B').card + ((A ∪ B') + subgroupFinset H).card ≤
            C.card + (subgroupFinset H).card := hC_conv.2
        have heq1 : ((A ∪ B') + subgroupFinset H).card - ((A ∪ B') + subgroupFinset Hi).card +
            (Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card <
            (subgroupFinset H).card := by omega
        -- eq2 via divisibility by |Hi|
        have hdvdH : (subgroupFinset Hi).card ∣ (subgroupFinset H).card := by
          rw [card_subgroupFinset, card_subgroupFinset]
          exact AddSubgroup.card_dvd_of_le hHi_lt_H.le
        have hdvdAi : (subgroupFinset Hi).card ∣ (Ai + subgroupFinset Hi).card :=
          card_subgroupFinset_dvd_of_le_stab (addStab_add_subgroupFinset_ge Ai Hi)
        have hdvdBi : (subgroupFinset Hi).card ∣ (Bi + subgroupFinset Hi).card :=
          card_subgroupFinset_dvd_of_le_stab (addStab_add_subgroupFinset_ge Bi Hi)
        have hlt_sum : (Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card < (subgroupFinset H).card := by
          omega
        have hdvd_diff : (subgroupFinset Hi).card ∣
            ((subgroupFinset H).card - ((Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card)) :=
          Nat.dvd_sub hdvdH (dvd_add hdvdAi hdvdBi)
        have hdiff_pos : 0 < (subgroupFinset H).card -
            ((Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card) := by omega
        have hdiff_ge : (subgroupFinset Hi).card ≤ (subgroupFinset H).card -
            ((Ai + subgroupFinset Hi).card + (Bi + subgroupFinset Hi).card) :=
          Nat.le_of_dvd hdiff_pos hdvd_diff
        have hAi_le : Ai.card ≤ (Ai + subgroupFinset Hi).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        have hBi_le : Bi.card ≤ (Bi + subgroupFinset Hi).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        have heq2 : Ai.card + Bi.card + (subgroupFinset Hi).card ≤ (subgroupFinset H).card := by omega
        have heq3_raw : ((A ∪ B') + subgroupFinset H).card + (A ∩ B').card + (Ai + Bi).card ≤
            (A + B').card + (subgroupFinset H).card := by
          have hC_le : Ci.card ≤ (A + B').card := Finset.card_le_card hCi_sub
          omega
        have heq3 : ((A ∪ B') + subgroupFinset H).card + (A ∩ B').card + Ai.card + Bi.card ≤
            (A + B').card + (subgroupFinset H).card + (subgroupFinset Hi).card := by omega
        exact ⟨hHi_lt_H, heq1, heq2, heq3_raw, heq3⟩
      -- Now derive B₂ ≠ ∅, A₂ ≠ ∅, cA ≠ cB, and final contradiction!
      have ⟨hH1_lt, heq1_1, heq2_1, _, heq3_1⟩ := heq1_fn A₁ B₁ a₁ b₁ rfl rfl rfl hA₁_ne hB₁_ne
      set H₁ := addStab (A₁ + B₁)
      have hB₂_ne : B₂.Nonempty := by
        by_contra hB₂e
        rw [Finset.not_nonempty_iff_eq_empty] at hB₂e
        have hdiff_sub : cA \ (A₁ + subgroupFinset H₁) ⊆
            ((A ∪ B') + subgroupFinset H) \ ((A ∪ B') + subgroupFinset H₁) := by
          intro x hx
          have ⟨hxcA, hxnot⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [mem_coset_iff] at hxcA
            exact Finset.mem_add.mpr ⟨a₁, Finset.mem_union_left _ ha₁, x - a₁,
              mem_subgroupFinset.mpr hxcA, add_sub_cancel a₁ x⟩
          · intro hmem
            obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hmem
            have hu_cA : u ∈ cA := by
              rw [mem_coset_iff]
              have := mem_coset_iff.mp hxcA
              have hH' := hH1_lt.le (mem_subgroupFinset.mp hh)
              have heq : u - a₁ = (u + h - a₁) - h := by abel
              rw [heq]; exact H.sub_mem this hH'
            rcases Finset.mem_union.mp hu with huA | huB
            · exact hxnot (Finset.mem_add.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, hu_cA⟩, h, hh, rfl⟩)
            · have : u ∈ B₂ := Finset.mem_inter.mpr ⟨huB, hu_cA⟩
              simp [hB₂e] at this
        have hA₁H₁_sub_cA : A₁ + subgroupFinset H₁ ⊆ cA := by
          intro x hx
          obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hx
          rw [mem_coset_iff]
          have := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
          have heq : u + h - a₁ = (u - a₁) + h := by abel
          rw [heq]; exact H.add_mem this (hH1_lt.le (mem_subgroupFinset.mp hh))
        have hsub_le := Finset.card_le_card hdiff_sub
        rw [Finset.card_sdiff_of_subset hA₁H₁_sub_cA, card_coset_eq,
            Finset.card_sdiff_of_subset (add_subgroupFinset_mono Finset.Subset.rfl hH1_lt.le)] at hsub_le
        omega
      have hA₂_ne : A₂.Nonempty := by
        by_contra hA₂e
        rw [Finset.not_nonempty_iff_eq_empty] at hA₂e
        have hdiff_sub : cB \ (B₁ + subgroupFinset H₁) ⊆
            ((A ∪ B') + subgroupFinset H) \ ((A ∪ B') + subgroupFinset H₁) := by
          intro x hx
          have ⟨hxcB, hxnot⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [mem_coset_iff] at hxcB
            exact Finset.mem_add.mpr ⟨b₁, Finset.mem_union_right _ hb₁, x - b₁,
              mem_subgroupFinset.mpr hxcB, add_sub_cancel b₁ x⟩
          · intro hmem
            obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hmem
            have hu_cB : u ∈ cB := by
              rw [mem_coset_iff]
              have := mem_coset_iff.mp hxcB
              have hH' := hH1_lt.le (mem_subgroupFinset.mp hh)
              have heq : u - b₁ = (u + h - b₁) - h := by abel
              rw [heq]; exact H.sub_mem this hH'
            rcases Finset.mem_union.mp hu with huA | huB
            · have : u ∈ A₂ := Finset.mem_inter.mpr ⟨huA, hu_cB⟩
              simp [hA₂e] at this
            · exact hxnot (Finset.mem_add.mpr ⟨u, Finset.mem_inter.mpr ⟨huB, hu_cB⟩, h, hh, rfl⟩)
        have hB₁H₁_sub_cB : B₁ + subgroupFinset H₁ ⊆ cB := by
          intro x hx
          obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hx
          rw [mem_coset_iff]
          have := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
          have heq : u + h - b₁ = (u - b₁) + h := by abel
          rw [heq]; exact H.add_mem this (hH1_lt.le (mem_subgroupFinset.mp hh))
        have hsub_le := Finset.card_le_card hdiff_sub
        rw [Finset.card_sdiff_of_subset hB₁H₁_sub_cB, card_coset_eq,
            Finset.card_sdiff_of_subset (add_subgroupFinset_mono Finset.Subset.rfl hH1_lt.le)] at hsub_le
        omega
      -- cA and cB are disjoint!
      have hcAB_disj : Disjoint cA cB := by
        by_contra hndisj
        obtain ⟨z, hzA, hzB⟩ := Finset.not_disjoint_iff.mp hndisj
        have hab_H : a₁ - b₁ ∈ H := by
          have h1 := mem_coset_iff.mp hzA
          have h2 := mem_coset_iff.mp hzB
          have heq : a₁ - b₁ = (z - b₁) - (z - a₁) := by abel
          rw [heq]; exact H.sub_mem h2 h1
        have hcAB_eq : cA = cB := by
          ext x; simp only [cA, cB, mem_coset_iff]
          constructor
          · intro hx
            have heq : x - b₁ = (x - a₁) + (a₁ - b₁) := by abel
            rw [heq]; exact H.add_mem hx hab_H
          · intro hx
            have heq : x - a₁ = (x - b₁) - (a₁ - b₁) := by abel
            rw [heq]; exact H.sub_mem hx hab_H
        have hB₁_eq_B₂ : B₁ = B₂ := by simp only [B₁, B₂, hcAB_eq]
        have hdiff_sub : cA \ ((A₁ + subgroupFinset H₁) ∪ (B₁ + subgroupFinset H₁)) ⊆
            ((A ∪ B') + subgroupFinset H) \ ((A ∪ B') + subgroupFinset H₁) := by
          intro x hx
          have ⟨hxcA, hxnot⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [mem_coset_iff] at hxcA
            exact Finset.mem_add.mpr ⟨a₁, Finset.mem_union_left _ ha₁, x - a₁,
              mem_subgroupFinset.mpr hxcA, add_sub_cancel a₁ x⟩
          · intro hmem
            obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hmem
            have hu_cA : u ∈ cA := by
              rw [mem_coset_iff]
              have := mem_coset_iff.mp hxcA
              have hH' := hH1_lt.le (mem_subgroupFinset.mp hh)
              have heq : u - a₁ = (u + h - a₁) - h := by abel
              rw [heq]; exact H.sub_mem this hH'
            rcases Finset.mem_union.mp hu with huA | huB
            · exact hxnot (Finset.mem_union_left _ (Finset.mem_add.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, hu_cA⟩, h, hh, rfl⟩))
            · exact hxnot (Finset.mem_union_right _ (Finset.mem_add.mpr ⟨u,
                hB₁_eq_B₂.symm ▸ Finset.mem_inter.mpr ⟨huB, hu_cA⟩, h, hh, rfl⟩))
        have hsub_cA : (A₁ + subgroupFinset H₁) ∪ (B₁ + subgroupFinset H₁) ⊆ cA := by
          apply Finset.union_subset
          · intro x hx
            obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hx
            rw [mem_coset_iff]
            have := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
            rw [show u + h - a₁ = (u - a₁) + h by abel]
            exact H.add_mem this (hH1_lt.le (mem_subgroupFinset.mp hh))
          · intro x hx
            obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_add.mp hx
            rw [mem_coset_iff]
            have := mem_coset_iff.mp (Finset.mem_inter.mp (hB₁_eq_B₂ ▸ hu)).2
            rw [show u + h - a₁ = (u - a₁) + h by abel]
            exact H.add_mem this (hH1_lt.le (mem_subgroupFinset.mp hh))
        have hsub_le := Finset.card_le_card hdiff_sub
        rw [Finset.card_sdiff_of_subset hsub_cA, card_coset_eq,
            Finset.card_sdiff_of_subset (add_subgroupFinset_mono Finset.Subset.rfl hH1_lt.le)] at hsub_le
        have hunion_le := Finset.card_union_le (A₁ + subgroupFinset H₁) (B₁ + subgroupFinset H₁)
        omega
      -- Apply heq1_fn for i = 2
      have ⟨_, _, heq2_2, _, heq3_2⟩ := heq1_fn A₂ B₂ b₁ a₁ rfl rfl (add_comm b₁ a₁) hA₂_ne hB₂_ne
      set H₂ := addStab (A₂ + B₂)
      -- Define S = cA \ (A₁ ∪ B₂) and T = cB \ (A₂ ∪ B₁)
      let S := cA \ (A₁ ∪ B₂)
      let T := cB \ (A₂ ∪ B₁)
      have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun _ hx1 hx2 =>
        Finset.disjoint_left.mp hcAB_disj (Finset.sdiff_subset hx1) (Finset.sdiff_subset hx2)
      have hS_disj_U : Disjoint S (A ∪ B') := by
        rw [Finset.disjoint_left]
        intro x hxS hxU
        have ⟨hxcA, hxnot⟩ := Finset.mem_sdiff.mp hxS
        rcases Finset.mem_union.mp hxU with hxA | hxB
        · exact hxnot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, hxcA⟩))
        · exact hxnot (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxB, hxcA⟩))
      have hT_disj_U : Disjoint T (A ∪ B') := by
        rw [Finset.disjoint_left]
        intro x hxT hxU
        have ⟨hxcB, hxnot⟩ := Finset.mem_sdiff.mp hxT
        rcases Finset.mem_union.mp hxU with hxA | hxB
        · exact hxnot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, hxcB⟩))
        · exact hxnot (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxB, hxcB⟩))
      have hST_sub_UH : S ∪ T ∪ (A ∪ B') ⊆ (A ∪ B') + subgroupFinset H := by
        apply Finset.union_subset
        · apply Finset.union_subset
          · intro x hx
            have hxcA := mem_coset_iff.mp (Finset.mem_sdiff.mp hx).1
            exact Finset.mem_add.mpr ⟨a₁, Finset.mem_union_left _ ha₁, x - a₁,
              mem_subgroupFinset.mpr hxcA, add_sub_cancel a₁ x⟩
          · intro x hx
            have hxcB := mem_coset_iff.mp (Finset.mem_sdiff.mp hx).1
            exact Finset.mem_add.mpr ⟨b₁, Finset.mem_union_right _ hb₁, x - b₁,
              mem_subgroupFinset.mpr hxcB, add_sub_cancel b₁ x⟩
        · exact subset_add_subgroupFinset _ _
      have hUH_ge : S.card + T.card + (A ∪ B').card ≤ ((A ∪ B') + subgroupFinset H).card := by
        have h1 := Finset.card_le_card hST_sub_UH
        have h2 : (S ∪ T ∪ (A ∪ B')).card = (S ∪ T).card + (A ∪ B').card :=
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS_disj_U, hT_disj_U⟩)
        have h3 : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
        omega
      have hIU : (A ∩ B').card + (A ∪ B').card = A.card + B'.card :=
        Finset.card_inter_add_card_union A B'
      have hcA_card : (subgroupFinset H).card ≤ S.card + A₁.card + B₂.card := by
        have hcov : cA = S ∪ (A₁ ∪ B₂) := by
          rw [Finset.sdiff_union_of_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)]
        calc (subgroupFinset H).card = cA.card := (card_coset_eq a₁ H).symm
          _ = (S ∪ (A₁ ∪ B₂)).card := by rw [← hcov]
          _ ≤ S.card + (A₁ ∪ B₂).card := Finset.card_union_le _ _
          _ ≤ S.card + (A₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = S.card + A₁.card + B₂.card := by omega
      have hcB_card : (subgroupFinset H).card ≤ T.card + A₂.card + B₁.card := by
        have hcov : cB = T ∪ (A₂ ∪ B₁) := by
          rw [Finset.sdiff_union_of_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)]
        calc (subgroupFinset H).card = cB.card := (card_coset_eq b₁ H).symm
          _ = (T ∪ (A₂ ∪ B₁)).card := by rw [← hcov]
          _ ≤ T.card + (A₂ ∪ B₁).card := Finset.card_union_le _ _
          _ ≤ T.card + (A₂.card + B₁.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = T.card + A₂.card + B₁.card := by omega
      -- Wait: heq3_1 and heq3_2 above didn't include |S| + |T|; derive directly from hC_conv + hUH_ge!
      have hAiBi_bound1 : S.card + T.card + A₁.card + B₁.card <
          (subgroupFinset H).card + (subgroupFinset H₁).card := by
        have hc := hC_conv.2
        have hCi_le : C.card + (A₁ + B₁).card ≤ (A + B').card := by
          have hdisj1 : Disjoint C (A₁ + B₁) :=
            Finset.disjoint_of_subset_right add_inter_coset_subset hC_disj
          rw [← Finset.card_union_of_disjoint hdisj1]
          exact Finset.card_le_card (Finset.union_subset hC_conv.1 fun x hx => by
            obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
            exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩)
        have hlt1 : (A₁ + B₁).card < (A + B').card := by
          have := hC_ne.card_pos; omega
        have hA₁_le_A : A₁.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        have hIH1 := ih A₁ B₁ hA₁_ne hB₁_ne (by omega)
        have hA₁_le : A₁.card ≤ (A₁ + subgroupFinset H₁).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        have hB₁_le : B₁.card ≤ (B₁ + subgroupFinset H₁).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        omega
      have hAiBi_bound2 : S.card + T.card + A₂.card + B₂.card <
          (subgroupFinset H).card + (subgroupFinset H₂).card := by
        have hc := hC_conv.2
        have hsub2 : A₂ + B₂ ⊆ cos := by
          intro x hx
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
          rw [mem_coset_iff]
          have h1 := mem_coset_iff.mp (Finset.mem_inter.mp hu).2
          have h2 := mem_coset_iff.mp (Finset.mem_inter.mp hv).2
          rw [show u + v - (a₁ + b₁) = (u - b₁) + (v - a₁) by abel]
          exact H.add_mem h1 h2
        have hCi_le : C.card + (A₂ + B₂).card ≤ (A + B').card := by
          have hdisj2 : Disjoint C (A₂ + B₂) := Finset.disjoint_of_subset_right hsub2 hC_disj
          rw [← Finset.card_union_of_disjoint hdisj2]
          exact Finset.card_le_card (Finset.union_subset hC_conv.1 fun x hx => by
            obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
            exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩)
        have hlt2 : (A₂ + B₂).card < (A + B').card := by
          have := hC_ne.card_pos; omega
        have hA₂_le_A : A₂.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        have hIH2 := ih A₂ B₂ hA₂_ne hB₂_ne (by omega)
        have hA₂_le : A₂.card ≤ (A₂ + subgroupFinset H₂).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        have hB₂_le : B₂.card ≤ (B₂ + subgroupFinset H₂).card :=
          Finset.card_le_card (subset_add_subgroupFinset _ _)
        omega
      omega

section Corollaries

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- If every prime factor of `|G|` exceeds `w`, `0 ∈ B`, and `|G| ≤ w * |B|`, then adding `B`
to any nonempty `A ⊆ G` either fills all of `G` or adds at least `|B| / 2` elements. -/
theorem card_add_ge_half {w : ℕ} (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → w < p)
    {A B : Finset G} (hA : A.Nonempty) (hB0 : (0 : G) ∈ B)
    (hBbig : Fintype.card G ≤ w * B.card) :
    A + B = Finset.univ ∨ 2 * A.card + B.card ≤ 2 * (A + B).card := by
  set H := addStab (A + B)
  by_cases htop : H = ⊤
  · exact Or.inl (eq_univ_of_addStab_eq_top (hA.add ⟨0, hB0⟩) htop)
  · right
    have hk := kneser A B hA ⟨0, hB0⟩
    change (A + subgroupFinset H).card + (B + subgroupFinset H).card ≤
      (A + B).card + (subgroupFinset H).card at hk
    have hA_le : A.card ≤ (A + subgroupFinset H).card :=
      Finset.card_le_card (subset_add_subgroupFinset _ _)
    have hB_le : B.card ≤ (B + subgroupFinset H).card :=
      Finset.card_le_card (subset_add_subgroupFinset _ _)
    have hdvdH : (subgroupFinset H).card ∣ Fintype.card G := card_subgroupFinset_dvd_card H
    obtain ⟨idx, hidx⟩ := hdvdH
    have hidx_gt1 : 1 < idx := by
      have hH_lt : (subgroupFinset H).card < Fintype.card G := by
        rw [← Finset.card_univ]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => htop ?_⟩
        ext g; simp only [AddSubgroup.mem_top, iff_true]
        exact mem_subgroupFinset.mp (heq.symm ▸ Finset.mem_univ g)
      have hpos := card_subgroupFinset_pos H
      nlinarith
    obtain ⟨p, hpr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : idx ≠ 1)
    have hp_gt_w : w < p := hp p hpr (hidx ▸ dvd_mul_of_dvd_right hp_dvd _)
    have hp_le_idx : p ≤ idx := Nat.le_of_dvd (by omega) hp_dvd
    have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨0, hB0⟩
    have hH_lt_B : (subgroupFinset H).card < B.card := by nlinarith
    have hdvdBH : (subgroupFinset H).card ∣ (B + subgroupFinset H).card :=
      card_subgroupFinset_dvd_of_le_stab (addStab_add_subgroupFinset_ge B H)
    obtain ⟨t, ht⟩ := hdvdBH
    have ht_ge2 : 2 ≤ t := by nlinarith
    nlinarith

/-- Iterated `k`-fold sumset `nSum k B` starting at `{0}` (with `nSum 0 B = {0}`). -/
def nSum : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | k + 1, B => nSum k B + B

omit [Fintype G] in
lemma zero_mem_nSum {B : Finset G} (hB0 : (0 : G) ∈ B) : ∀ k : ℕ, (0 : G) ∈ nSum k B
  | 0 => Finset.mem_singleton_self 0
  | k + 1 => Finset.mem_add.mpr ⟨0, zero_mem_nSum hB0 k, 0, hB0, add_zero 0⟩

omit [Fintype G] in
lemma nSum_nonempty {B : Finset G} (hB0 : (0 : G) ∈ B) (k : ℕ) : (nSum k B).Nonempty :=
  ⟨0, zero_mem_nSum hB0 k⟩

lemma card_nSum_ge {w : ℕ} (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → w < p)
    {B : Finset G} (hB0 : (0 : G) ∈ B) (hBbig : Fintype.card G ≤ w * B.card) :
    ∀ k : ℕ, nSum k B = Finset.univ ∨ 2 + k * B.card ≤ 2 * (nSum k B).card
  | 0 => Or.inr (by simp [nSum])
  | k + 1 => by
    rcases card_nSum_ge hp hB0 hBbig k with huniv | hle
    · left
      ext x; simp only [Finset.mem_univ, iff_true, nSum, huniv]
      exact Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0, hB0, add_zero x⟩
    · rcases card_add_ge_half hp (nSum_nonempty hB0 k) hB0 hBbig with huniv | hstep
      · exact Or.inl huniv
      · right; change 2 + (k + 1) * B.card ≤ 2 * (nSum k B + B).card
        rw [add_mul, one_mul]; omega

/-- Iterated sum of a list of finsets containing `0` of size at least `|G| / 4` reaches `univ`. -/
lemma sum_list_eq_univ (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → 4 < p)
    (l : List (Finset G)) (h0 : ∀ U ∈ l, (0 : G) ∈ U)
    (hbig : ∀ U ∈ l, Fintype.card G ≤ 4 * U.card) (hlen : 8 ≤ l.length) :
    l.foldl (· + ·) {0} = Finset.univ := by
  have haux : ∀ (ts : List (Finset G)) (A : Finset G), A.Nonempty →
      (∀ U ∈ ts, (0 : G) ∈ U) → (∀ U ∈ ts, Fintype.card G ≤ 4 * U.card) →
      ts.foldl (· + ·) A = Finset.univ ∨
        8 * A.card + ts.length * Fintype.card G ≤ 8 * (ts.foldl (· + ·) A).card := by
    intro ts
    induction ts with
    | nil => intro A _ _ _; exact Or.inr (by simp)
    | cons U ts ih =>
      intro A hA ht0 htbig
      have hU0 : (0 : G) ∈ U := ht0 U (by simp)
      have hUbig : Fintype.card G ≤ 4 * U.card := htbig U (by simp)
      have ht0' : ∀ V ∈ ts, (0 : G) ∈ V := fun V hV => ht0 V (by simp [hV])
      have htbig' : ∀ V ∈ ts, Fintype.card G ≤ 4 * V.card := fun V hV => htbig V (by simp [hV])
      change ts.foldl (· + ·) (A + U) = Finset.univ ∨ _
      rcases card_add_ge_half hp hA hU0 hUbig with huniv | hstep
      · left
        have hpres : ∀ (rs : List (Finset G)), (∀ V ∈ rs, (0 : G) ∈ V) →
            rs.foldl (· + ·) Finset.univ = Finset.univ := by
          intro rs
          induction rs with
          | nil => intro _; rfl
          | cons V rs ihr =>
            intro hr0
            change rs.foldl (· + ·) (Finset.univ + V) = Finset.univ
            have heq : Finset.univ + V = Finset.univ := by
              ext x; simp only [Finset.mem_univ, iff_true]
              exact Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0, hr0 V (by simp), add_zero x⟩
            rw [heq]; exact ihr fun W hW => hr0 W (by simp [hW])
        rw [huniv]; exact hpres ts ht0'
      · rcases ih (A + U) (hA.add ⟨0, hU0⟩) ht0' htbig' with huniv | hrest
        · exact Or.inl huniv
        · right
          change 8 * A.card + (ts.length + 1) * Fintype.card G ≤ 8 * (ts.foldl (· + ·) (A + U)).card
          rw [add_mul, one_mul]; omega
  rcases haux l {0} ⟨0, Finset.mem_singleton_self 0⟩ h0 hbig with huniv | hle
  · exact huniv
  · exfalso
    have hcard_le : (l.foldl (· + ·) {0}).card ≤ Fintype.card G := Finset.card_le_univ _
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    simp only [Finset.card_singleton] at hle
    nlinarith

end Corollaries

end JSP000699Kneser
