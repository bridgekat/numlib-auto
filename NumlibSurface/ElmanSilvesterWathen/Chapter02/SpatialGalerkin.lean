/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.DirichletRitz
import Numlib.Analysis.Sobolev.FirstOrderSeminorm
import Numlib.FiniteElement.AffineNodalHomogeneous
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialMassBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralHomogeneous
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SpatialSobolevBoundary

/-! # Gradient approximation of the weak Poisson problem on spatial meshes -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 MeasureTheory Set TopologicalSpace SobolevMultiIndex EuclideanSpace
open scoped ENNReal

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The conforming affine brick Galerkin error inherits the gradient
interpolation error for continuous homogeneous data. -/
theorem poissonBrickTensorGalerkin_gradient_bound {k : ℕ} (hk : 1 ≤ k)
    (F : PoissonBrickNodalFamily k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I) [Finite I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (s : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ v : V → ℝ, MemSobolev v (k + 1) 2 Ω volume → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v 0 (frontier (Ω : Set V)) →
        ∀ u : SobolevEuclidean 3 1 2 Ω,
          fn u =ᵐ[volume.restrict (Ω : Set V)] v →
          ∀ uh : (M.nodalAssembly F).space (by decide),
            (∀ z : (M.nodalAssembly F).space (by decide),
              Elliptic.dirichletForm Ω (u - uh.val.val) z.val.val = 0) →
            gradNorm (u - uh.val.val) ≤ C * β * h ^ k *
              (sobolevSeminorm v (k + 1) 2 Ω volume).toReal := by
  obtain ⟨C, hC, hI⟩ := poissonBrickTensorInterpolate_gradient_bound.{u} hk F
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h β hh hβ s ρ hρ hb hd hs v hv hcont hz u hu uh horth
  let E := M.nodalAssembly F
  obtain ⟨w, hw⟩ := E.interpolate_exists_mem_space (by decide) v hz
  have hbest := Elliptic.gradNorm_error_le_of_orthogonal (u := u) (v := uh.val.val)
    (w := w.val.val) (horth (uh - w))
  have hrep : fn (u - w.val.val) =ᵐ[volume.restrict (Ω : Set V)] v - E.interpolate v :=
    (fn_sub _ _).trans (hu.sub hw)
  apply hbest.trans
  rw [← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm, sobolevSeminorm_congr_ae hrep]
  exact hI M h β hh hβ s ρ hρ hb hd hs v hv hcont


/-- The conforming tetrahedral $P_1$ Galerkin estimate in the physical gradient norm. -/
theorem poissonTetrahedralP1Galerkin_gradient_bound_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (s : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ v : V → ℝ, MemSobolev v 2 2 Ω volume → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v 0 (frontier (Ω : Set V)) →
        ∀ u : SobolevEuclidean 3 1 2 Ω,
          fn u =ᵐ[volume.restrict (Ω : Set V)] v →
          ∀ uh : M.p1NodalSpace,
            (∀ z : M.p1NodalSpace,
              Elliptic.dirichletForm Ω (u - uh.val.val) z.val.val = 0) →
            gradNorm (u - uh.val.val) ≤ C * β * h ^ 1 *
              (sobolevSeminorm v 2 2 Ω volume).toReal := by
  obtain ⟨C, hC, hI⟩ := PoissonTetrahedralMesh.p1Interpolate_gradient_bound_uniform.{u}
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h β hh hβ s ρ hρ hb hd hs v hv hcont hz u hu uh horth
  obtain ⟨w, hw⟩ := M.p1Interpolate_exists_mem_space v hz
  have hbest := Elliptic.gradNorm_error_le_of_orthogonal (u := u) (v := uh.val.val)
    (w := w.val.val) (horth (uh - w))
  have hrep : fn (u - w.val.val) =ᵐ[volume.restrict (Ω : Set V)] v - M.p1Interpolate v :=
    (fn_sub _ _).trans (hu.sub hw)
  apply hbest.trans
  rw [← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm, sobolevSeminorm_congr_ae hrep]
  simpa only [pow_one] using hI M h β hh hβ s ρ hρ hb hd hs v hv hcont

/-- The conforming tetrahedral P₁ gradient estimate for one fixed mesh index type. -/
theorem poissonTetrahedralP1Galerkin_gradient_bound {Ω : Opens V} {I : Type u} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (s : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ v : V → ℝ, MemSobolev v 2 2 Ω volume → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v 0 (frontier (Ω : Set V)) →
        ∀ u : SobolevEuclidean 3 1 2 Ω,
          fn u =ᵐ[volume.restrict (Ω : Set V)] v →
          ∀ uh : M.p1NodalSpace,
            (∀ z : M.p1NodalSpace,
              Elliptic.dirichletForm Ω (u - uh.val.val) z.val.val = 0) →
            gradNorm (u - uh.val.val) ≤ C * β * h ^ 1 *
              (sobolevSeminorm v 2 2 Ω volume).toReal := by
  obtain ⟨C, hC, h⟩ := poissonTetrahedralP1Galerkin_gradient_bound_uniform.{u}
  exact ⟨C, hC, fun M _ => h M⟩

/-- The conforming tetrahedral $P_2$ Galerkin estimate in the physical gradient norm. -/
theorem poissonTetrahedralP2Galerkin_gradient_bound {Ω : Opens V} {I : Type u} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (s : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (s i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ v : V → ℝ, MemSobolev v 3 2 Ω volume → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v 0 (frontier (Ω : Set V)) →
        ∀ u : SobolevEuclidean 3 1 2 Ω,
          fn u =ᵐ[volume.restrict (Ω : Set V)] v →
          ∀ uh : M.p2NodalSpace,
            (∀ z : M.p2NodalSpace,
              Elliptic.dirichletForm Ω (u - uh.val.val) z.val.val = 0) →
            gradNorm (u - uh.val.val) ≤ C * β * h ^ 2 *
              (sobolevSeminorm v 3 2 Ω volume).toReal := by
  obtain ⟨C, hC, hI⟩ := PoissonTetrahedralMesh.p2Interpolate_gradient_bound (Ω := Ω) (I := I)
  refine ⟨C, hC, ?_⟩
  intro M _ h β hh hβ s ρ hρ hb hd hs v hv hcont hz u hu uh horth
  obtain ⟨w, hw⟩ := M.p2Interpolate_exists_mem_space v hz
  have hbest := Elliptic.gradNorm_error_le_of_orthogonal (u := u) (v := uh.val.val)
    (w := w.val.val) (horth (uh - w))
  have hrep : fn (u - w.val.val) =ᵐ[volume.restrict (Ω : Set V)] v - M.p2Interpolate v :=
    (fn_sub _ _).trans (hu.sub hw)
  apply hbest.trans
  rw [← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm, sobolevSeminorm_congr_ae hrep]
  exact hI M h β hh hβ s ρ hρ hb hd hs v hv hcont

/-- A first-order weak Poisson gradient estimate on a conforming homogeneous space. -/
def PoissonH2GradientBound {Ω : Opens V}
    (S : Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω)) (A : ℝ) : Prop :=
  ∀ (f : poissonL2 Ω) (u : SobolevEuclidean 3 2 2 Ω) (uh : S),
    poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 Ω →
    Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) (SobolevEuclideanZero 3 1 2 Ω)
      (poissonH2InEnergy u) f →
    (∀ z : S, Elliptic.dirichletForm Ω uh.val.val z.val.val = Elliptic.load Ω f z.val.val) →
    gradNorm (poissonH2InEnergy u - uh.val.val) ≤ A * ‖u‖

private def spatialH2SeminormFactor : ℝ :=
  ∑ m : Fin 2 → Fin 3, ‖basisCoordProd (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis m‖

private theorem spatialH2SeminormFactor_nonneg : 0 ≤ spatialH2SeminormFactor :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem spatialH2_gradient_bound_of_rep {Ω : Opens V}
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    {S : Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω)} {A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ v : V → ℝ, MemSobolev v 2 2 Ω volume → ContinuousOn v (closure (Ω : Set V)) →
      EqOn v 0 (frontier (Ω : Set V)) → ∀ u : SobolevEuclidean 3 1 2 Ω,
      fn u =ᵐ[volume.restrict (Ω : Set V)] v → ∀ uh : S,
      (∀ z : S, Elliptic.dirichletForm Ω (u - uh.val.val) z.val.val = 0) →
      gradNorm (u - uh.val.val) ≤ A * (sobolevSeminorm v 2 2 Ω volume).toReal) :
    PoissonH2GradientBound S (A * spatialH2SeminormFactor) := by
  intro f u uh hu hw hh
  obtain ⟨v, hv, hae, hz⟩ := poissonH2_continuous_zeroBoundary hΩ hExt u hu
  have hO (z : S) :
      Elliptic.dirichletForm Ω (poissonH2InEnergy u - uh.val.val) z.val.val = 0 := by
    have hexact : Elliptic.dirichletForm Ω (poissonH2InEnergy u) z.val.val =
        Elliptic.load Ω f z.val.val := hw z.val.val z.val.property
    rw [map_sub, sub_apply, hexact, hh z, sub_self]
  have hM : MemSobolev v 2 2 Ω volume := (memSobolev_fn u).congr_ae hae
  have hgrad := hG v hM hv.continuousOn hz (poissonH2InEnergy u) hae uh hO
  have hsemi : (sobolevSeminorm v 2 2 Ω volume).toReal ≤ spatialH2SeminormFactor * ‖u‖ := by
    rw [← sobolevSeminorm_congr_ae hae]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (sobolevSeminorm_fn_le u (n := 2) le_rfl)
    have hK : 0 ≤ ∑ m : Fin 2 → Fin 3,
        ‖basisCoordProd (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis m‖ :=
      spatialH2SeminormFactor_nonneg
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
      ENNReal.toReal_ofReal (norm_nonneg u), spatialH2SeminormFactor] using hb
  exact hgrad.trans ((mul_le_mul_of_nonneg_left hsemi hA).trans_eq (mul_assoc _ _ _).symm)

/-- The homogeneous Poisson Galerkin gradient error is uniformly first order
on the conforming tetrahedral $P_1$ and brick $Q_1$ families. -/
theorem poissonGalerkinGradientEstimate_threeDimensional_uniform {Ω : Opens V}
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {I : Type u} (M : PoissonTetrahedralMesh Ω I) [Fintype I] {h : ℝ},
        SpatialMeshScale M.partition θ h → PoissonH2GradientBound M.p1NodalSpace (C * h)) ∧
      (∀ {I : Type u} (M : PoissonBrickMesh Ω I) [Finite I] {h : ℝ},
        SpatialMeshScale M.partition θ h →
          PoissonH2GradientBound ((M.nodalAssembly poissonQ1BrickFamily).space (by decide))
            (C * h)) := by
  obtain ⟨CT, hCT, hT⟩ := poissonTetrahedralP1Galerkin_gradient_bound_uniform.{u}
  obtain ⟨CB, hCB, hB⟩ := poissonBrickTensorGalerkin_gradient_bound.{u}
    (by decide) poissonQ1BrickFamily
  let A := max CT CB
  let K := spatialH2SeminormFactor
  let C := A * θ⁻¹ * K
  have hA : 0 ≤ A := hCT.trans (le_max_left _ _)
  have hC : 0 ≤ C := by
    dsimp [C, K]
    exact mul_nonneg (mul_nonneg hA (inv_nonneg.mpr hθ.le)) spatialH2SeminormFactor_nonneg
  refine ⟨C, hC, ?_, ?_⟩
  · intro I M _ h hs
    have hAh : 0 ≤ A * θ⁻¹ * h := mul_nonneg (mul_nonneg hA (inv_nonneg.mpr hθ.le)) hs.positive.le
    have heq : C * h = A * θ⁻¹ * h * K := by dsimp [C]; ring
    rw [heq]
    apply spatialH2_gradient_bound_of_rep hΩ hExt hAh
    choose s hb using hs.inball
    have hd (i : I) : Metric.diam (M.partition.cell i : Set V) ≤ θ⁻¹ * (θ * h) := by
      rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
      exact hs.diameter_le i
    intro v hv hc hz u hu uh ho
    have ht := hT M h θ⁻¹ hs.positive.le (by positivity) s (fun _ => θ * h)
      (fun _ => mul_pos hθ hs.positive) hb hs.diameter_le hd v hv hc hz u hu uh ho
    simp only [pow_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left CT CB)
        (inv_nonneg.mpr hθ.le)) hs.positive.le) ENNReal.toReal_nonneg)
  · intro I M _ h hs
    have hAh : 0 ≤ A * θ⁻¹ * h := mul_nonneg (mul_nonneg hA (inv_nonneg.mpr hθ.le)) hs.positive.le
    have heq : C * h = A * θ⁻¹ * h * K := by dsimp [C]; ring
    rw [heq]
    apply spatialH2_gradient_bound_of_rep hΩ hExt hAh
    choose s hb using hs.inball
    have hd (i : I) : Metric.diam (M.partition.cell i : Set V) ≤ θ⁻¹ * (θ * h) := by
      rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
      exact hs.diameter_le i
    intro v hv hc hz u hu uh ho
    have hq := hB M h θ⁻¹ hs.positive.le (by positivity) s (fun _ => θ * h)
      (fun _ => mul_pos hθ hs.positive) hb hs.diameter_le hd v hv hc hz u hu uh ho
    simp only [pow_one] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right CT CB)
        (inv_nonneg.mpr hθ.le)) hs.positive.le) ENNReal.toReal_nonneg)

/-- The spatial weak Galerkin gradient estimates for one fixed mesh index type. -/
theorem poissonGalerkinGradientEstimate_threeDimensional {Ω : Opens V}
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    {θ : ℝ} (hθ : 0 < θ) {I : Type u} :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I] {h : ℝ},
        SpatialMeshScale M.partition θ h → PoissonH2GradientBound M.p1NodalSpace (C * h)) ∧
      (∀ (M : PoissonBrickMesh Ω I) [Finite I] {h : ℝ},
        SpatialMeshScale M.partition θ h →
          PoissonH2GradientBound ((M.nodalAssembly poissonQ1BrickFamily).space (by decide))
            (C * h)) := by
  obtain ⟨C, hC, hT, hB⟩ := poissonGalerkinGradientEstimate_threeDimensional_uniform.{u} hΩ hExt hθ
  exact ⟨C, hC, fun M _ => hT M, fun M _ => hB M⟩

end
end ElmanSilvesterWathen.Chapter02
