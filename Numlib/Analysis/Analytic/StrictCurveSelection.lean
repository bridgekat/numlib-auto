/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.NativeVerticalPreparation
import Numlib.Analysis.Analytic.OpenPreparedArcs
import Numlib.Analysis.Analytic.RegularCoordinates

/-!
# Curve selection for strict analytic inequalities in finite dimension
-/

open Filter Set Topology Polynomial
open scoped Polynomial

namespace RealAnalyticGeometry

/-- A nonzero analytic unit in a Weierstrass preparation has constant local sign.
Therefore the strict positivity germ is determined by a signed prepared polynomial. -/
theorem _root_.AnalyticAt.exists_signed_prepared_vertical_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) (hfinite : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 ≠ ⊤) :
    ∃ (d : ℕ) (a : ℕ → E → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z : E × ℝ in 𝓝 (0, 0), 0 < f z ↔
        0 < σ * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
  let d := analyticOrderNatAt (fun t : ℝ ↦ f (0, t)) 0
  have horder : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  obtain ⟨u, a, hu, hu₀, ha, ha₀, he⟩ := hf.exists_weierstrass_preparation_vertical horder
  have he' : ∀ᶠ z : E × ℝ in 𝓝 (0, 0),
      f z = u z * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
    simpa only [eval_monicWithLowerCoefficients] using he
  rcases lt_or_gt_of_ne hu₀ with hneg | hpos
  · refine ⟨d, a, -1, Or.inr rfl, ha, ha₀, ?_⟩
    have hn : ∀ᶠ z : E × ℝ in 𝓝 (0, 0), u z < 0 :=
      hu.continuousAt.eventually_mem (Iio_mem_nhds hneg)
    filter_upwards [he', hn] with z hz hzu
    rw [hz, ← neg_mul_neg (u z), mul_pos_iff_of_pos_left (neg_pos.mpr hzu), neg_mul, one_mul]
  · refine ⟨d, a, 1, Or.inl rfl, ha, ha₀, ?_⟩
    have hp : ∀ᶠ z : E × ℝ in 𝓝 (0, 0), 0 < u z :=
      hu.continuousAt.eventually_mem (Ioi_mem_nhds hpos)
    filter_upwards [he', hp] with z hz hzu
    rw [hz, one_mul, mul_pos_iff_of_pos_left hzu]

/-- Thin semianalytic curve selection at a point transfers through a homeomorphism
whose inverse map is analytic. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_thin_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set E} (hT : IsSemianalytic T)
    {x : E} (hInt : interior T = ∅) (hcl : x ∈ closure T) (hmiss : x ∉ T)
    (φ : E ≃ₜ F) (hφinv : AnalyticOnNhd ℝ φ.symm univ)
    (hthin : ∀ {S : Set F}, IsSemianalytic S → interior S = ∅ →
      φ x ∈ closure S → φ x ∉ S → HasAnalyticArcWithinAt S (φ x)) :
    HasAnalyticArcWithinAt T x := by
  let S := φ.symm ⁻¹' T
  have hS : IsSemianalytic S := hT.preimage hφinv
  have hSInt : interior S = ∅ := by
    change interior (φ.symm ⁻¹' T) = ∅
    rw [← φ.symm.preimage_interior, hInt, preimage_empty]
  have hScl : φ x ∈ closure S := by
    change φ x ∈ closure (φ.symm ⁻¹' T)
    rwa [← φ.symm.preimage_closure, mem_preimage, φ.symm_apply_apply]
  have hSmiss : φ x ∉ S := by
    change φ.symm (φ x) ∉ T
    rwa [φ.symm_apply_apply]
  have hArc := (hthin hS hSInt hScl hSmiss).mapsTo hφinv (fun _ hz ↦ hz : MapsTo φ.symm S T)
  rwa [φ.symm_apply_apply] at hArc

/-- Given lower-dimensional curve selection and thin curve selection at the
base point, a punctured germ defined by finitely many strict analytic inequalities
admits an analytic arc. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_strict_analytic_germ_of_curve_selection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS : IsSemianalytic S) {x : E} (hcl : x ∈ closure S) (hmiss : x ∉ S)
    {ι : Type*} (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, AnalyticAt ℝ (f i) x)
    (hRep : ∀ᶠ z in 𝓝 x, z ∈ S ↔ ∀ i ∈ I, 0 < f i z)
    (hbase : ∀ {T : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))},
      IsSemianalytic T → 0 ∈ closure T → 0 ∉ T → HasAnalyticArcWithinAt T 0)
    (hthin : ∀ {T : Set E}, IsSemianalytic T → interior T = ∅ →
      x ∈ closure T → x ∉ T → HasAnalyticArcWithinAt T x) :
    HasAnalyticArcWithinAt S x := by
  classical
  let : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hNonzero (i : ι) (hi : i ∈ I) : ¬ f i =ᶠ[𝓝 x] 0 := by
    intro hzero
    have hmem : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
    obtain ⟨z, hzs, hP, h0⟩ := (hmem.and ((hRep.and hzero).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hP.mp hzs) i hi).ne' h0
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  obtain ⟨e, ho⟩ := AnalyticAt.exists_regular_vertical_chart hf hNonzero
  let φ : H × ℝ ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight x)
  have hφ (z : H × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by
    change φ 0 = x
    simp [hφ]
  have hφA : AnalyticOnNhd ℝ φ univ := by
    intro z _
    rw [show (φ : H × ℝ → E) = fun w ↦ x + e w from funext hφ]
    exact analyticAt_const.add (e.toContinuousLinearMap.analyticAt z)
  have hφinv (z : E) : φ.symm z = e.symm (z - x) := by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, e.apply_symm_apply]
    abel
  have hφinvA : AnalyticOnNhd ℝ φ.symm univ := by
    intro z _
    rw [show (φ.symm : E → H × ℝ) = fun w ↦ e.symm (w - x) from funext hφinv]
    exact (e.symm.toContinuousLinearMap.analyticAt _).fun_comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl
  let T := φ ⁻¹' S
  have hT : IsSemianalytic T := hS.preimage hφA
  have hclT : (0, 0) ∈ closure T := by
    change (0, 0) ∈ closure (φ ⁻¹' S)
    rwa [← φ.preimage_closure, mem_preimage, hφ₀]
  have hmt : (0, 0) ∉ T := by
    change φ (0, 0) ∉ S
    rwa [hφ₀]
  let g (i : ι) (z : H × ℝ) := f i (φ z)
  have hsign (i : ι) :
      ∃ (d : ℕ) (a : ℕ → H → ℝ) (σ : ℝ), i ∈ I → (σ = 1 ∨ σ = -1) ∧
        (∀ j, AnalyticAt ℝ (a j) 0) ∧
        ∀ᶠ z : H × ℝ in 𝓝 (0, 0), 0 < g i z ↔
          0 < σ * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
    by_cases hi : i ∈ I
    · have hg : AnalyticAt ℝ (g i) (0, 0) := (hf i hi).fun_comp_of_eq (hφA _ (mem_univ _)) hφ₀
      have hVert : analyticOrderAt (fun t : ℝ ↦ g i (0, t)) 0 ≠ ⊤ := by
        simpa only [g, hφ] using ho i hi
      obtain ⟨d, a, σ, hs, ha, _, hp⟩ := hg.exists_signed_prepared_vertical_germ hVert
      exact ⟨d, a, σ, fun _ ↦ ⟨hs, ha, hp⟩⟩
    · exact ⟨0, fun _ _ ↦ 0, 1, fun hh ↦ (hi hh).elim⟩
  choose d a σ hs using hsign
  have hφT : Tendsto φ (𝓝 ((0, 0) : H × ℝ)) (𝓝 x) := by
    simpa only [hφ₀] using (φ.continuous.continuousAt (x := ((0, 0) : H × ℝ))).tendsto
  have hP := (eventually_all_finset I).mpr (fun i hi ↦ (hs i hi).2.2)
  have hEq : ∀ᶠ z : H × ℝ in 𝓝 (0, 0), z ∈ T ↔ ∀ i ∈ I,
      0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
    filter_upwards [hφT.eventually hRep, hP] with z hz hp
    exact hz.trans ⟨fun h i hi ↦ (hp i hi).mp (h i hi), fun h i hi ↦ (hp i hi).mpr (h i hi)⟩
  have hArc := hT.hasAnalyticArcWithinAt_of_prepared_inequalities_of_curve_selection
    hclT hmt I d a σ
    (fun i hi j _ ↦ (hs i hi).2.1 j)
    (fun i hi ↦ by rcases (hs i hi).1 with h | h <;> rw [h] <;> norm_num) hEq hbase
    (fun hR hInt hclR hmissR ↦ hR.hasAnalyticArcWithinAt_of_thin_chart hInt hclR hmissR φ hφinvA
      (by
        intro A hA hIntA hclA hmissA
        rw [hφ₀] at hclA hmissA ⊢
        exact hthin hA hIntA hclA hmissA))
  have hImg := hArc.mapsTo hφA (fun _ hz ↦ hz : MapsTo φ T S)
  rwa [hφ₀] at hImg

end RealAnalyticGeometry
