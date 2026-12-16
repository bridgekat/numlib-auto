/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedRegularAnalytic
import Numlib.Analysis.Analytic.PreparedSignFamilies

/-!
# Local decompositions of semianalytic sets into regular pieces
-/

open Bornology Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

universe u

private theorem exists_finite_regular_analytic_covers_near_of_induction
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (F : Finset (Set E)) (hF : ∀ S ∈ F, IsSemianalytic S)
    (x : E) {V : Set E} (hV : V ∈ 𝓝 x)
    (hbase : ∀ (C : Finset (Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))),
      (∀ T ∈ C, IsSemianalytic T) →
      ∀ V₀ ∈ 𝓝 0, ∃ W : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))),
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ V₀ ∧ ∀ T ∈ C, (T ∩ W).HasFiniteRegularAnalyticCover) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ S ∈ F, (S ∩ W).HasFiniteRegularAnalyticCover := by
  classical
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  obtain ⟨A, P, hA, hRep⟩ := exists_analytic_sign_germs (fun S : F => S.val)
    (fun S => hF S.val S.property) x
  obtain ⟨e, d, a, σ, ha, hsign⟩ := exists_prepared_sign_family (fun i : A => i.val) x hA
  let φ : H × ℝ ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight x)
  have hφ (z : H × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by change φ 0 = x; simp [hφ]
  have hφt : Tendsto φ (𝓝 ((0, 0) : H × ℝ)) (𝓝 x) :=
    hφ₀ ▸ φ.continuous.continuousAt.tendsto
  have hEq : ∀ᶠ z : H × ℝ in 𝓝 (0, 0), φ z ∈ V ∧ ∀ S : F,
      φ z ∈ S.val ↔ P S (fun i =>
        σ i * sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)) := by
    filter_upwards [hφt.eventually hRep, hsign, hφt.eventually hV] with z hz hs hzV
    have he : (fun i : A => sign ((i : E → ℝ) (φ z))) = (fun i =>
        σ i * sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)) :=
      funext fun i => by rw [hφ]; exact hs i
    exact ⟨hzV, fun S => he ▸ hz S⟩
  have hcoeff : ∀ᶠ y in 𝓝 (0 : H), ∀ i : A, ∀ j ∈ Finset.range (d i),
      AnalyticAt ℝ (a i j) y :=
    eventually_all.mpr fun i => (eventually_all_finset (Finset.range (d i))).mpr
      fun j _ => (ha i j).eventually_analyticAt
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp hEq
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp hcoeff
  let r := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hr₁' : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr₂' : r < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
  let T := closedBall (0 : H) r
  have hT : IsSemianalytic T := isSemianalytic_closedBall _ _
  have hTa (i : A) (j : ℕ) (hj : j < d i) : AnalyticOnNhd ℝ (a i j) T :=
    fun y hy => hB₂ (closedBall_subset_ball hr₂' hy) i j (Finset.mem_range.mpr hj)
  let b (i : A) (j : ℕ) : analyticOnNhdSubring T :=
    if h : j < d i then ⟨a i j, hTa i j h⟩ else 0
  have hpoly (z : H × ℝ) (i : A) :
      (monicWithLowerCoefficients (d i) (fun j => (b i j).val z.1)).eval z.2 =
        (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
    simp only [eval_monicWithLowerCoefficients]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [b, dite_eq_left (Finset.mem_range.mp hj)]
  obtain ⟨W, hW, hW₀, hWT, hCov⟩ := exists_regular_analytic_covers_of_bounded_monic_signs
    isClosed_closedBall hT (-r) r d b (fun C hC => by
      obtain ⟨W, hW, hW₀, hWT, hCov⟩ := hbase C hC _ (closedBall_mem_nhds _ hr)
      exact ⟨W, hW, hW₀, hWT, isBounded_closedBall.subset hWT, hCov⟩)
  let Q := W ×ˢ Ioo (-r) r
  have hQ (z : H × ℝ) (hz : z ∈ Q) : z ∈ ball (0, 0) r₁ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(hWT hz.1).trans_lt hr₁', ?_⟩
    simpa only [Real.dist_0_eq_abs] using (abs_lt.mpr hz.2).trans hr₁'
  let U := φ '' Q
  have hU : IsOpen U := φ.isOpenMap _ (hW.prod isOpen_Ioo)
  have hxU : x ∈ U := hφ₀ ▸ mem_image_of_mem φ (show (0, 0) ∈ Q from
    ⟨hW₀, neg_lt_zero.mpr hr, hr⟩)
  refine ⟨U, hU, hxU, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hB₁ (hQ z hz)).1
  · intro S hS
    let R := {z : H × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo (-r) r ∧
      P ⟨S, hS⟩ (fun i => σ i *
        sign ((monicWithLowerCoefficients (d i) (fun j => (b i j).val z.1)).eval z.2))}
    have hR : R.HasFiniteRegularAnalyticCover := hCov (fun s => P ⟨S, hS⟩ (fun i => σ i * s i))
    have he : φ '' R = S ∩ U := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzQ : z ∈ Q := ⟨hz.1, hz.2.1⟩
        refine ⟨((hB₁ (hQ z hzQ)).2 ⟨S, hS⟩).mpr ?_, mem_image_of_mem φ hzQ⟩
        simpa only [hpoly] using hz.2.2
      · rintro ⟨hy, z, hz, rfl⟩
        refine ⟨z, ⟨hz.1, hz.2, ?_⟩, rfl⟩
        simpa only [hpoly] using ((hB₁ (hQ z hz)).2 ⟨S, hS⟩).mp hy
    exact he ▸ hR.image_affine e x

/-- Finitely many semianalytic sets in a finite-dimensional real normed
space admit finite regular analytic covers in a common open neighborhood of
any point. The neighborhood can be chosen inside any prescribed neighborhood. -/
theorem exists_finite_regular_analytic_covers_near
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Finset (Set E)) (hF : ∀ S ∈ F, IsSemianalytic S)
    (x : E) {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ S ∈ F, (S ∩ W).HasFiniteRegularAnalyticCover := by
  have hInd : ∀ n : ℕ, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
      ∀ (I : Finset (Set X)), (∀ S ∈ I, IsSemianalytic S) →
      ∀ y : X, ∀ V' ∈ 𝓝 y, ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ⊆ V' ∧
        ∀ S ∈ I, (S ∩ W).HasFiniteRegularAnalyticCover := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ _ _ hdim I hI y V' hV'
      by_cases hX : Nontrivial X
      · let _ : Nontrivial X := hX
        have hn : 0 < n := hdim ▸ Module.finrank_pos
        refine exists_finite_regular_analytic_covers_near_of_induction I hI y hV' ?_
        let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ X - 1))
        have hdimH : Module.finrank ℝ H = n - 1 := by simp [H, hdim]
        intro C hC V₀ hV₀
        exact ih (n - 1) (by omega) H hdimH C hC 0 V₀ hV₀
      · let _ : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
        have hy : y ∈ V' := mem_of_mem_nhds hV'
        have hU : (univ : Set X) ⊆ V' := fun z _ => (Subsingleton.elim y z) ▸ hy
        refine ⟨univ, isOpen_univ, mem_univ _, hU, ?_⟩
        intro S hS
        rw [inter_univ]
        have hopen : IsOpen S := by
          rcases S.eq_empty_or_nonempty with he | ⟨z, hz⟩
          · rw [he]
            exact isOpen_empty
          · have he : S = univ := eq_univ_of_forall fun w => (Subsingleton.elim z w) ▸ hz
            rw [he]
            exact isOpen_univ
        have hclosed : IsClosed S := by
          rcases S.eq_empty_or_nonempty with he | ⟨z, hz⟩
          · rw [he]
            exact isClosed_empty
          · have he : S = univ := eq_univ_of_forall fun w => (Subsingleton.elim z w) ▸ hz
            rw [he]
            exact isClosed_univ
        refine .of_piece ⟨hI S hS,
          Set.Subsingleton.isPreconnected (fun a _ b _ => Subsingleton.elim a b),
          hopen.isEmbeddedAnalytic, hopen.hasRegularAnalyticEquations, .of_isClosed hclosed, ?_⟩
        refine ⟨0, ?_, fun _ => ?_⟩
        · intro z hz
          simpa only [Module.finrank_zero_of_subsingleton] using
            hopen.hasEmbeddedAnalyticChartAtWithDimension hz
        · rw [hclosed.closure_eq, sdiff_self]
          exact HasFiniteEmbeddedAnalyticCoverOfDimensionLE.empty 0
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E := (LinearEquiv.ofFinrankEq H E (by simp [H])).toContinuousLinearEquiv
  classical
  let I := F.image (fun S => e ⁻¹' S)
  have hI (S : Set H) (hS : S ∈ I) : IsSemianalytic S := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact (hF T hT).preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hV' : e ⁻¹' V ∈ 𝓝 (e.symm x) :=
    e.continuous.continuousAt.tendsto.eventually ((e.apply_symm_apply x).symm ▸ hV)
  obtain ⟨W, hW, hxW, hWV, hCover⟩ := hInd _ H rfl I hI (e.symm x) (e ⁻¹' V) hV'
  refine ⟨e '' W, e.toHomeomorph.isOpenMap _ hW, ?_, ?_, ?_⟩
  · exact ⟨e.symm x, hxW, e.apply_symm_apply x⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hWV hz
  · intro S hS
    have h := (hCover _ (Finset.mem_image_of_mem _ hS)).image_affine e 0
    simp only [add_zero] at h
    convert h using 1
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨z, ⟨hy, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
      exact ⟨hz, mem_image_of_mem _ hw⟩

/-- A semianalytic set with compact closure is a finite union of
regular semianalytic pieces. -/
theorem IsSemianalytic.hasFiniteRegularAnalyticCover_of_isCompact_closure
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) (hc : IsCompact (_root_.closure S)) :
    S.HasFiniteRegularAnalyticCover := by
  classical
  apply HasFiniteRegularAnalyticCover.of_isCompact_closure hc
  intro x _
  obtain ⟨W, hW, hxW, _, h⟩ :=
    exists_finite_regular_analytic_covers_near {S} (by simpa using hS) x univ_mem
  exact ⟨W, hW.mem_nhds hxW, h S (Finset.mem_singleton_self S)⟩

end RealAnalyticGeometry
