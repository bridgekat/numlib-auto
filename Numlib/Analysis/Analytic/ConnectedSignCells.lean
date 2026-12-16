/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Sign.Basic
import Numlib.Analysis.Analytic.OrderedRoots

/-!
# Connected vertical sign cells
-/

open Set SignType
open scoped BigOperators Topology

namespace RealAnalyticGeometry

variable {A : Type*} [TopologicalSpace A]

/-- A continuous section joins the preconnected vertical fibers over a
preconnected base. -/
theorem isPreconnected_of_vertical_section {S : Set A} (hS : IsPreconnected S)
    {C : Set (A × ℝ)} (hbase : C ⊆ S ×ˢ univ)
    (hfiber : ∀ x ∈ S, IsPreconnected {y | (x, y) ∈ C})
    {f : A → ℝ} (hf : ContinuousOn f S) (hmem : ∀ x ∈ S, (x, f x) ∈ C) :
    IsPreconnected C := by
  rcases C.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact h ▸ isPreconnected_empty
  let G := (fun x ↦ (x, f x)) '' S
  have hG : IsPreconnected G := hS.image _ (continuousOn_id.prodMk hf)
  let B (x : S) := G ∪ (fun y ↦ ((x : A), y)) '' {y | ((x : A), y) ∈ C}
  have hB (x : S) : IsPreconnected (B x) := by
    have hxG : ((x : A), f x) ∈ G := ⟨x, x.2, rfl⟩
    have hxF : ((x : A), f x) ∈ (fun y ↦ ((x : A), y)) '' {y | ((x : A), y) ∈ C} :=
      ⟨f x, hmem x x.2, rfl⟩
    exact hG.union _ hxG hxF
      ((hfiber x x.2).image _ (continuous_const.prodMk continuous_id).continuousOn)
  have hCG : G ⊆ C := by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx
  have hEq : C = ⋃ x : S, B x := by
    ext w
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨⟨w.1, (hbase hw).1⟩, Or.inr ⟨w.2, hw, Prod.eta _⟩⟩
    · rintro ⟨x, hG' | ⟨y, hy, rfl⟩⟩
      · exact hCG hG'
      · exact hy
  rw [hEq]
  exact isPreconnected_iUnion ⟨(p.1, f p.1), mem_iInter.mpr fun _ ↦
    Or.inl ⟨p.1, (hbase hp).1, rfl⟩⟩ hB

private theorem sign_sub_eq_at_root {n : ℕ} {u v : Fin n → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) (i j : Fin n) :
    sign (u i - u j) = sign (v i - v j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sign_neg (sub_neg.mpr (hu h)), sign_neg (sub_neg.mpr (hv h))]
  · simp
  · rw [sign_pos (sub_pos.mpr (hu h)), sign_pos (sub_pos.mpr (hv h))]

/-- A fixed pattern of comparisons against strictly ordered continuous curves
defines a preconnected subset of the vertical cylinder. -/
theorem isPreconnected_vertical_comparison_cell {S : Set A} (hS : IsPreconnected S)
    {n : ℕ} {b : A → Fin n → ℝ} (hb : ContinuousOn b S)
    (hmono : ∀ x ∈ S, StrictMono (b x)) (σ : Fin n → SignType) :
    IsPreconnected {p : A × ℝ | p.1 ∈ S ∧ ∀ i, sign (p.2 - b p.1 i) = σ i} := by
  classical
  let C : Set (A × ℝ) := {p | p.1 ∈ S ∧ ∀ i, sign (p.2 - b p.1 i) = σ i}
  change IsPreconnected C
  rcases C.eq_empty_or_nonempty with h | ⟨⟨x₀, y₀⟩, hx₀, hσ⟩
  · exact h ▸ isPreconnected_empty
  have hbase : C ⊆ S ×ˢ univ := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hfiber (x : A) (hx : x ∈ S) : IsPreconnected {y | (x, y) ∈ C} := by
    apply Set.OrdConnected.isPreconnected
    refine ⟨?_⟩
    intro u hu v hv y hy
    refine ⟨hx, fun i ↦ ?_⟩
    have hu' := hu.2 i
    have hv' := hv.2 i
    cases hs : σ i with
    | zero =>
      rw [hs, SignType.zero_eq_zero, sign_eq_zero_iff, sub_eq_zero] at hu' hv'
      rw [SignType.zero_eq_zero, sign_eq_zero_iff, sub_eq_zero]
      exact le_antisymm (hy.2.trans_eq hv') (hu'.symm.trans_le hy.1)
    | pos =>
      rw [hs, SignType.pos_eq_one, sign_eq_one_iff, sub_pos] at hu'
      rw [SignType.pos_eq_one, sign_eq_one_iff, sub_pos]
      exact hu'.trans_le hy.1
    | neg =>
      rw [hs, SignType.neg_eq_neg_one, sign_eq_neg_one_iff, sub_neg] at hv'
      rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, sub_neg]
      exact hy.2.trans_lt hv'
  have hcont (i : Fin n) : ContinuousOn (fun x ↦ b x i) S :=
    (continuous_apply i).comp_continuousOn hb
  by_cases hzero : ∃ i, σ i = 0
  · obtain ⟨i, hi⟩ := hzero
    refine isPreconnected_of_vertical_section hS hbase hfiber (hcont i) fun x hx ↦ ⟨hx, ?_⟩
    have he : y₀ = b x₀ i := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hσ i).trans hi))
    intro j
    exact (sign_sub_eq_at_root (hmono x hx) (hmono x₀ hx₀) i j).trans (he ▸ hσ j)
  have hsign (i : Fin n) : σ i = 1 ∨ σ i = -1 := by
    cases e : σ i with
    | zero => exact (hzero ⟨i, e⟩).elim
    | pos => exact Or.inl rfl
    | neg => exact Or.inr rfl
  let L := Finset.univ.filter fun i ↦ σ i = 1
  let U := Finset.univ.filter fun i ↦ σ i = -1
  have hL (i : Fin n) : i ∈ L ↔ σ i = 1 := by simp [L]
  have hU (i : Fin n) : i ∈ U ↔ σ i = -1 := by simp [U]
  have hLU (i j : Fin n) (hi : i ∈ L) (hj : j ∈ U) : i < j := by
    have hiy := sub_pos.mp (sign_eq_one_iff.mp ((hσ i).trans ((hL i).mp hi)))
    have hyj := sub_neg.mp (sign_eq_neg_one_iff.mp ((hσ j).trans ((hU j).mp hj)))
    exact (hmono x₀ hx₀).lt_iff_lt.mp (hiy.trans hyj)
  have hpoint {f : A → ℝ} {x : A} (hx : x ∈ S)
      (hbelow : ∀ i ∈ L, b x i < f x) (habove : ∀ i ∈ U, f x < b x i) :
      (x, f x) ∈ C := by
    refine ⟨hx, fun i ↦ ?_⟩
    rcases hsign i with hi | hi
    · exact (sign_pos (sub_pos.mpr (hbelow i ((hL i).mpr hi)))).trans hi.symm
    · exact (sign_neg (sub_neg.mpr (habove i ((hU i).mpr hi)))).trans hi.symm
  by_cases hLn : L.Nonempty
  · let i := L.max' hLn
    have hi : i ∈ L := Finset.max'_mem _ _
    by_cases hUn : U.Nonempty
    · let j := U.min' hUn
      have hj : j ∈ U := Finset.min'_mem _ _
      let f (x : A) := (b x i + b x j) / 2
      refine isPreconnected_of_vertical_section hS hbase hfiber
        (((hcont i).add (hcont j)).div_const 2) fun x hx ↦ hpoint (f := f) hx ?_ ?_
      · intro k hk
        have hki := (hmono x hx).monotone (L.le_max' k hk)
        have hij := hmono x hx (hLU i j hi hj)
        dsimp [f]
        linarith
      · intro k hk
        have hjk := (hmono x hx).monotone (U.min'_le k hk)
        have hij := hmono x hx (hLU i j hi hj)
        dsimp [f]
        linarith
    · let f (x : A) := b x i + 1
      refine isPreconnected_of_vertical_section hS hbase hfiber
        ((hcont i).add continuousOn_const) fun x hx ↦
          hpoint (f := f) hx ?_ (fun k hk ↦ (hUn ⟨k, hk⟩).elim)
      intro k hk
      exact ((hmono x hx).monotone (L.le_max' k hk)).trans_lt
        (lt_add_of_pos_right (b x i) zero_lt_one)
  · by_cases hUn : U.Nonempty
    · let j := U.min' hUn
      let f (x : A) := b x j - 1
      refine isPreconnected_of_vertical_section hS hbase hfiber
        ((hcont j).sub continuousOn_const) fun x hx ↦
          hpoint (f := f) hx (fun k hk ↦ (hLn ⟨k, hk⟩).elim) ?_
      intro k hk
      exact (sub_lt_self _ zero_lt_one).trans_le ((hmono x hx).monotone (U.min'_le k hk))
    · exact isPreconnected_of_vertical_section hS hbase hfiber
        (continuousOn_const (c := (0 : ℝ))) fun x hx ↦
          hpoint (f := fun _ ↦ 0) hx (fun k hk ↦ (hLn ⟨k, hk⟩).elim) (fun k hk ↦ (hUn ⟨k, hk⟩).elim)

private theorem sign_eq_on_preconnected_of_ne_zero {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsPreconnected T) {f : X → ℝ} (hf : ContinuousOn f T)
    (hn : ∀ x ∈ T, f x ≠ 0) {x y : X} (hx : x ∈ T) (hy : y ∈ T) :
    sign (f x) = sign (f y) := by
  have himage := (hT.image f hf).ordConnected
  have habs : (0 : ℝ) ∉ f '' T := by rintro ⟨z, hz, hzero⟩; exact hn z hz hzero
  rcases lt_or_gt_of_ne (hn x hx) with hxn | hxp <;>
    rcases lt_or_gt_of_ne (hn y hy) with hyn | hyp
  · rw [sign_neg hxn, sign_neg hyn]
  · exact (habs (himage.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hxn.le, hyp.le⟩)).elim
  · exact (habs (himage.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hyn.le, hxp.le⟩)).elim
  · rw [sign_pos hxp, sign_pos hyp]

/-- The accepted vertical sign formula is exactly the union of finitely
many labelled ordered comparison cells. -/
theorem exists_finset_cover_by_vertical_comparison_cells {S : Set A} (hS : IsPreconnected S)
    {n : ℕ} {b : A → Fin n → ℝ} (hb : ContinuousOn b S)
    (hmono : ∀ x ∈ S, StrictMono (b x)) {ι : Type*} (f : ι → A × ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (S ×ˢ univ))
    (hzero : ∀ i p, p.1 ∈ S → f i p = 0 → ∃ j, p.2 = b p.1 j)
    (hbranch : ∀ i j, (∀ x ∈ S, f i (x, b x j) = 0) ∨ (∀ x ∈ S, f i (x, b x j) ≠ 0))
    (P : (ι → SignType) → Prop) :
    ∃ I : Finset (Fin n → SignType),
      {p | p.1 ∈ S ∧ P (fun i ↦ sign (f i p))} =
        ⋃ σ ∈ I, {p : A × ℝ | p.1 ∈ S ∧ ∀ j, sign (p.2 - b p.1 j) = σ j} := by
  classical
  let C (σ : Fin n → SignType) := {p : A × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  have hC (σ : Fin n → SignType) : IsPreconnected (C σ) :=
    isPreconnected_vertical_comparison_cell hS hb hmono σ
  have hsub (σ : Fin n → SignType) : C σ ⊆ S ×ˢ univ := fun _ h ↦ ⟨h.1, mem_univ _⟩
  have hconst (σ : Fin n → SignType) {p q : A × ℝ} (hp : p ∈ C σ) (hq : q ∈ C σ) :
      (fun i ↦ sign (f i p)) = fun i ↦ sign (f i q) := by
    funext i
    by_cases h : ∃ j, σ j = 0
    · obtain ⟨j, hj⟩ := h
      have hpj (z : A × ℝ) (hz : z ∈ C σ) : z.2 = b z.1 j :=
        sub_eq_zero.mp (sign_eq_zero_iff.mp ((hz.2 j).trans hj))
      have he (z : A × ℝ) (hz : z ∈ C σ) : (z.1, b z.1 j) = z :=
        Prod.ext rfl (hpj z hz).symm
      rcases hbranch i j with hz | hn
      · rw [← he p hp, ← he q hq, hz p.1 hp.1, hz q.1 hq.1]
      · exact sign_eq_on_preconnected_of_ne_zero (hC σ) ((hf i).mono (hsub σ))
          (fun z hz ↦ he z hz ▸ hn z.1 hz.1) hp hq
    · refine sign_eq_on_preconnected_of_ne_zero (hC σ) ((hf i).mono (hsub σ)) ?_ hp hq
      intro z hz hzi
      obtain ⟨j, hj⟩ := hzero i z hz.1 hzi
      apply h
      refine ⟨j, ?_⟩
      simpa only [hj, sub_self, sign_zero] using (hz.2 j).symm
  let I := Finset.univ.filter fun σ ↦ ∃ p ∈ C σ, P (fun i ↦ sign (f i p))
  refine ⟨I, ?_⟩
  ext p
  simp only [mem_ofPred_eq, mem_iUnion₂]
  constructor
  · rintro ⟨hp, hP⟩
    let σ (j : Fin n) := sign (p.2 - b p.1 j)
    have hpC : p ∈ C σ := ⟨hp, fun _ => rfl⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpC, hP⟩, hpC⟩
  · rintro ⟨σ, hσ, hp⟩
    obtain ⟨q, hq, hP⟩ := (Finset.mem_filter.mp hσ).2
    exact ⟨hp.1, (hconst σ hq hp) ▸ hP⟩

/-- The image of a finite set of sign patterns on `n` labels has at most
`3 ^ n` elements. -/
theorem card_image_finset_sign_patterns_le {n : ℕ} {Z : Type*} [DecidableEq Z]
    (I : Finset (Fin n → SignType)) (f : (Fin n → SignType) → Z) :
    (I.image f).card ≤ 3 ^ n := by
  classical
  have hc : Fintype.card SignType = 3 := rfl
  simpa [Fintype.card_fun, hc] using
    (Finset.card_image_le.trans (Finset.card_le_univ I) : (I.image f).card ≤
      Fintype.card (Fin n → SignType))

/-- The vertical sign formula has a preconnected cover with at most
`3 ^ n` pieces, where `n` is the number of ordered curves. -/
theorem exists_finset_preconnected_cover_of_vertical_sign_cell_with_card_bound
    {S : Set A} (hS : IsPreconnected S)
    {n : ℕ} {b : A → Fin n → ℝ} (hb : ContinuousOn b S)
    (hmono : ∀ x ∈ S, StrictMono (b x)) {ι : Type*} (f : ι → A × ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (S ×ˢ univ))
    (hzero : ∀ i p, p.1 ∈ S → f i p = 0 → ∃ j, p.2 = b p.1 j)
    (hbranch : ∀ i j, (∀ x ∈ S, f i (x, b x j) = 0) ∨ (∀ x ∈ S, f i (x, b x j) ≠ 0))
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), D.card ≤ 3 ^ n ∧ (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i ↦ sign (f i p))} = ⋃ T ∈ D, T := by
  classical
  obtain ⟨I, he⟩ := exists_finset_cover_by_vertical_comparison_cells hS hb hmono f hf
    hzero hbranch P
  let C (σ : Fin n → SignType) := {p : A × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro T hT
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hT
    exact isPreconnected_vertical_comparison_cell hS hb hmono σ
  · rw [Finset.set_biUnion_finset_image]
    exact he

/-- A vertical sign cell has a finite preconnected cover when all zero sets are
carried by finitely many ordered continuous curves, and each evaluation either
vanishes everywhere or nowhere on each curve. -/
theorem exists_finset_preconnected_cover_of_vertical_sign_cell {S : Set A} (hS : IsPreconnected S)
    {n : ℕ} {b : A → Fin n → ℝ} (hb : ContinuousOn b S)
    (hmono : ∀ x ∈ S, StrictMono (b x)) {ι : Type*} (f : ι → A × ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (S ×ˢ univ))
    (hzero : ∀ i p, p.1 ∈ S → f i p = 0 → ∃ j, p.2 = b p.1 j)
    (hbranch : ∀ i j, (∀ x ∈ S, f i (x, b x j) = 0) ∨ (∀ x ∈ S, f i (x, b x j) ≠ 0))
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i ↦ sign (f i p))} = ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ := exists_finset_preconnected_cover_of_vertical_sign_cell_with_card_bound
    hS hb hmono f hf hzero hbranch P
  exact ⟨D, hD, he⟩

/-- The sign cell of a continuous monic polynomial family over a preconnected base
has a finite preconnected cover when its real root count is constant both with and
without multiplicity.
The cover uses at most one piece per sign pattern. -/
theorem exists_finset_preconnected_cover_of_monic_sign_cell_with_card_bound
    {S : Set A} (hS : IsPreconnected S)
    (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (Polynomial.monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (Polynomial.monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    (P : SignType → Prop) :
    ∃ D : Finset (Set (A × ℝ)), D.card ≤ 3 ^ m ∧ (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (sign ((Polynomial.monicWithLowerCoefficients d (a · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  obtain ⟨b, hb, hroots⟩ := Polynomial.exists_continuousOn_ordered_distinct_real_roots d ha hk hm
  let f (p : A × ℝ) := (Polynomial.monicWithLowerCoefficients d (a · p.1)).eval p.2
  have hproj : MapsTo (Prod.fst : A × ℝ → A) (S ×ˢ univ) S := fun _ h ↦ h.1
  have hf : ContinuousOn f (S ×ˢ univ) := by
    simp only [f, Polynomial.eval_monicWithLowerCoefficients]
    refine (continuous_snd.continuousOn.pow d).fun_add (continuousOn_finsetSum _ fun j hj ↦ ?_)
    exact ((ha j (Finset.mem_range.mp hj)).comp continuous_fst.continuousOn hproj).mul
      (continuous_snd.continuousOn.pow j)
  have hmem (p : A × ℝ) (hp : p.1 ∈ S) : f p = 0 ↔ p.2 ∈ range (b p.1) := by
    rw [(hroots _ hp).2, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.monic_monicWithLowerCoefficients d _).ne_zero]
    rfl
  exact exists_finset_preconnected_cover_of_vertical_sign_cell_with_card_bound hS hb
    (fun x hx ↦ (hroots x hx).1) (fun _ : Unit ↦ f) (fun _ ↦ hf)
    (fun _ p hp h ↦ by simpa only [mem_range, eq_comm] using (hmem p hp).mp h)
    (fun _ j ↦ Or.inl fun x hx ↦ (hmem (x, b x j) hx).mpr (mem_range_self j))
    (fun s ↦ P (s ()))

/-- The sign cell of a continuous monic polynomial family over a preconnected base
has a finite preconnected cover when its real root count is constant both with and
without multiplicity. -/
theorem exists_finset_preconnected_cover_of_monic_sign_cell {S : Set A} (hS : IsPreconnected S)
    (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (Polynomial.monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (Polynomial.monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    (P : SignType → Prop) :
    ∃ D : Finset (Set (A × ℝ)), (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (sign ((Polynomial.monicWithLowerCoefficients d (a · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ := exists_finset_preconnected_cover_of_monic_sign_cell_with_card_bound
    hS d ha hk hm P
  exact ⟨D, hD, he⟩

end RealAnalyticGeometry
