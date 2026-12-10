/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.BranchRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-!
# Elman, Silvester and Wathen, Chapter 8: Second-order approximation on the Q₂–Q₁ pair

The assembled conforming tensor functions approximate the $H^3$ velocity in gradient norm.
Orthogonal projection onto the assembled bilinear pressure space gives the $H^2$ pressure estimate
in the physical mean-zero gauge. This material accompanies Chapter 8 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

variable {Ω : Opens V} {I : Type*}

/-- The physical homogeneous Q₂ velocity carrier consists of the assembled
tensor functions in each component with zero boundary trace. -/
def stokesRectangleQ2ZeroBoundarySpace (M : PoissonRectangleQ1Mesh Ω I) :
    Submodule ℝ (StokesVelocity Ω) where
  carrier := {v | ∀ a, v a ∈ M.tensorSpace G₂ ∧ v a ∈ SobolevEuclideanZero 2 1 2 Ω}
  zero_mem' a := ⟨(M.tensorSpace G₂).zero_mem, (SobolevEuclideanZero 2 1 2 Ω).zero_mem⟩
  add_mem' hu hv a := ⟨(M.tensorSpace G₂).add_mem (hu a).1 (hv a).1,
    (SobolevEuclideanZero 2 1 2 Ω).add_mem (hu a).2 (hv a).2⟩
  smul_mem' c _ hv a := ⟨(M.tensorSpace G₂).smul_mem c (hv a).1,
    (SobolevEuclideanZero 2 1 2 Ω).smul_mem c (hv a).2⟩

/-- The assembled homogeneous Q₂ velocities belong to the continuous
homogeneous velocity space. -/
theorem stokesRectangleQ2ZeroBoundarySpace_le (M : PoissonRectangleQ1Mesh Ω I) :
    stokesRectangleQ2ZeroBoundarySpace M ≤ stokesZeroBoundaryVelocity Ω :=
  fun _ hv a => (hv a).2

instance (M : PoissonRectangleQ1Mesh Ω I) [Finite I] :
    FiniteDimensional ℝ (stokesRectangleQ2ZeroBoundarySpace M) := by
  let T := stokesRectangleQ2ZeroBoundarySpace M
  let : Fintype (M.TensorNode G₂) := M.tensorNodeFintype G₂
  let : FiniteDimensional ℝ (M.tensorSpace G₂) := (M.tensorNodalInterpolation G₂).finiteDimensional
  let L : T →ₗ[ℝ] Fin 2 → M.tensorSpace G₂ := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[1,Ω]) a).toLinearMap).comp T.subtype).codRestrict
      (M.tensorSpace G₂) (fun v => (v.property a).1)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun f : Fin 2 → M.tensorSpace G₂ => (f a : H[1,Ω])) he

/-- Componentwise physical Q₂ nodal interpolation on the fitted rectangular mesh. -/
def stokesRectangleQ2VelocityInterpolant (M : PoissonRectangleQ1Mesh Ω I)
    (f : Fin 2 → V → ℝ) : StokesVelocity Ω :=
  WithLp.toLp 2 fun a => M.tensorInterp G₂ (f a)

/-- A continuous nodal datum that vanishes on the exterior induces an
admissible zero-boundary Q₂ velocity interpolant. -/
theorem stokesRectangleQ2VelocityInterpolant_mem_zeroBoundary [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R))
    (f : Fin 2 → V → ℝ) (hf : ∀ a, EqOn (f a) 0 (frontier (Ω : Set V))) :
    stokesRectangleQ2VelocityInterpolant M f ∈ stokesRectangleQ2ZeroBoundarySpace M := by
  intro a
  refine ⟨M.tensorInterp_mem G₂ _, ?_⟩
  change M.tensorInterp G₂ (f a) ∈ SobolevEuclideanZero 2 1 2 Ω
  refine SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top _
    (M.fn_tensorInterp G₂ (f a)) (M.continuousOn_tensorGlued G₂ (f a)) ?_
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hcover hx)
  have hB : PoissonRectangleEssentialBoundary M R (poissonRectangleDirichletSides M R) := by
    intro j hj
    simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using hj
  have hside : (M.cells e.1).edge e.2 ⊆ frontier (Ω : Set V) := fun y hy =>
    poissonRectangleEssentialSides_subset_frontier M R (poissonRectangleDirichletSides M R)
      hB (mem_iUnion₂.mpr ⟨e, he, hy⟩)
  have hdata (i : Fin 3) : f a ((M.cells e.1).sideNode G₂ e.2 i) = 0 :=
    hf a (hside ((M.cells e.1).sideNode_mem_edge G₂ e.2 i))
  have heq := PoissonRectangle.tensorInterpolate_eqOn_shared_edge G₂
    (T := M.cells e.1) (S := M.cells e.1) (e := e.2) (f := e.2) (u := f a)
    (v := (0 : V → ℝ)) rfl rfl hdata hxe
  rw [M.tensorGlued_on_cell G₂ _ e.1 ((M.cells e.1).edge_subset_closure_cell e.2 hxe), heq]
  simp [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
    PoissonRectangle.pullback]

private theorem rectangle_meshSize_nonneg [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh Ω I) : 0 ≤ M.meshSize := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)

set_option maxHeartbeats 3300000 in
-- The componentwise Sobolev inclusions are elaborated with the fitted tensor assembly.
/-- The assembled rectangular Q₂ velocity interpolant has second-order
physical gradient error for componentwise $H^3$ data. -/
theorem exists_stokesRectangleQ2VelocityInterpolation_gradNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} {J : Type*} [Fintype J] [Nonempty J]
      (M : PoissonRectangleQ1Mesh D J) (u : Fin 2 → H[3,D]) (f : Fin 2 → V → ℝ),
      (∀ a, fn (u a) =ᵐ[μ[D]] f a) → (∀ a, ContinuousOn (f a) (closure (D : Set V))) →
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ j, (M.cells j).aspect ≤ ρ) →
      stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) -
        stokesRectangleQ2VelocityInterpolant M f) ≤
        C * ρ * M.meshSize ^ 2 * Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) := by
  obtain ⟨C, hC, hC₂⟩ := poissonTensorInterpolation_gradNorm_le_of_order
    (j := 2) (k := 2) (by decide) le_rfl (G₂).axis (G₂).injective (G₂).mem_interval
  refine ⟨C / 4, by positivity, ?_⟩
  intro D J _ _ M u f hf hc ρ hρ ha
  let e := H3to1 (WithLp.toLp 2 u) - stokesRectangleQ2VelocityInterpolant M f
  have he (a : Fin 2) : e a = poissonHigherToH1 (u a) - M.tensorInterp G₂ (f a) := rfl
  have hcomp (a : Fin 2) : gradNorm (e a) ≤
      (C / 4) * ρ * M.meshSize ^ 2 * Real.sqrt (poissonTopDerivativeSq (u a)) := by
    rw [he]
    have hh := hC₂ M.toPoissonRectanglePartition (u a) (f a) (hf a) (hc a)
      (M.tensorInterp G₂ (f a)) (M.fn_tensorInterp_on_cell G₂ (f a))
      ρ M.meshSize hρ (rectangle_meshSize_nonneg M) ha M.size_le_meshSize
    convert hh using 1
    ring
  change stokesVelocityGradientNorm e ≤ _
  rw [stokesVelocityGradientNorm]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => poissonTopDerivativeSq_nonneg (u a)), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hh := (sq_le_sq₀ (gradNorm_nonneg _) (by positivity)).mpr (hcomp a)
  rwa [mul_pow, Real.sq_sqrt (poissonTopDerivativeSq_nonneg (u a))] at hh


private theorem stokesVelocityGradientNorm_sq {D : Opens V} (v : StokesVelocity D) :
    stokesVelocityGradientNorm v ^ 2 = stokesVelocityForm D v v := by
  rw [stokesVelocityGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]

set_option maxHeartbeats 3300000 in
-- The homogeneous Sobolev subtypes and full norm occur together in the coercivity argument.
/-- The same interpolant bounds the best $H^1$ velocity error in the
continuous homogeneous carrier. The coercivity constant accounts for
passing from its gradient estimate to the full Sobolev norm. -/
theorem exists_stokesRectangleQ2Velocity_secondOrder_infDist_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} {J : Type*} [Fintype J] [Nonempty J]
      (M : PoissonRectangleQ1Mesh D J) (R : PoissonRectangleSideRefinement M),
      frontier (D : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R) →
      ∀ {α : ℝ}, 0 < α →
      (∀ v : stokesZeroBoundaryVelocity D, α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v) →
      ∀ (u : Fin 2 → H[3,D]) (hu : H3to1 (WithLp.toLp 2 u) ∈ stokesZeroBoundaryVelocity D)
        (f : Fin 2 → V → ℝ),
      (∀ a, fn (u a) =ᵐ[μ[D]] f a) → (∀ a, ContinuousOn (f a) (closure (D : Set V))) →
      (∀ a, EqOn (f a) 0 (frontier (D : Set V))) →
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ j, (M.cells j).aspect ≤ ρ) →
      Metric.infDist (⟨H3to1 (WithLp.toLp 2 u), hu⟩ : stokesZeroBoundaryVelocity D)
        (Set.range (Submodule.inclusion (stokesRectangleQ2ZeroBoundarySpace_le M))) ≤
        (C * ρ / Real.sqrt α) * M.meshSize ^ 2 * Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) := by
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleQ2VelocityInterpolation_gradNorm_le
  refine ⟨C, hC, ?_⟩
  intro D J _ _ M R hcover α hα hcoer u hu f hf hc hz ρ hρ ha
  let u₁ := H3to1 (WithLp.toLp 2 u)
  let iv := stokesRectangleQ2VelocityInterpolant M f
  have hiv := stokesRectangleQ2VelocityInterpolant_mem_zeroBoundary M R hcover f hz
  let vi : stokesRectangleQ2ZeroBoundarySpace M := ⟨iv, hiv⟩
  let e : stokesZeroBoundaryVelocity D := ⟨u₁ - iv,
    (stokesZeroBoundaryVelocity D).sub_mem hu (stokesRectangleQ2ZeroBoundarySpace_le M hiv)⟩
  have hE : ‖e‖ ≤ (Real.sqrt α)⁻¹ * stokesVelocityGradientNorm (e : StokesVelocity D) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, stokesVelocityGradientNorm_sq, inv_mul_eq_div,
      le_div_iff₀ hα, mul_comm]
    exact hcoer e
  have hd := Metric.infDist_le_dist_of_mem
    (x := (⟨u₁, hu⟩ : stokesZeroBoundaryVelocity D))
    (Set.mem_range_self (f := Submodule.inclusion (stokesRectangleQ2ZeroBoundarySpace_le M)) vi)
  rw [dist_eq_norm] at hd
  refine hd.trans (hE.trans ?_)
  have hg := happ M u f hf hc ρ hρ ha
  have h := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr (Real.sqrt_nonneg α))
  convert h using 1
  rw [div_eq_mul_inv]
  ring

section Pressure

variable [IsFiniteMeasure μ[Ω]]

/-- The physical bilinear pressure carrier in the mean-zero gauge is finite
dimensional. -/
theorem finiteDimensional_stokesRectangleQ1MeanZero [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) : FiniteDimensional ℝ (stokesRectangleQ1MeanZero M) := by
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  exact Submodule.finiteDimensional_of_le (show stokesRectangleQ1MeanZero M ≤
    M.q1Space.map (fnL ℝ basis 1 2 Ω volume).toLinearMap from inf_le_left)

/-- Orthogonal projection of a gauged pressure onto the assembled bilinear
volume space preserves the gauge and minimizes the physical $L^2$ error. -/
theorem exists_stokesRectangleQ1MeanZero_bestApproximation [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (p : stokesMeanZeroPressure Ω) :
    ∃ q : stokesRectangleQ1MeanZero M, ∀ v ∈ M.q1Space,
      ‖(p : StokesPressure Ω) - (q : StokesPressure Ω)‖ ≤
        ‖(p : StokesPressure Ω) - fnL ℝ basis 1 2 Ω volume v‖ := by
  let : Fintype I := Fintype.ofFinite I
  let F := fnL ℝ basis 1 2 Ω volume
  let S := M.q1Space.map F.toLinearMap
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ S := inferInstance
  let p₀ := (p : StokesPressure Ω)
  let q := S.starProjection p₀
  have hconst : stokesConstantPressure Ω ∈ S := stokesConstantPressure_mem_rectangleQ1 M
  have horth := S.starProjection_inner_eq_zero p₀ (stokesConstantPressure Ω) hconst
  have hq : q ∈ stokesMeanZeroPressure Ω := by
    change ⟪stokesConstantPressure Ω, q⟫_ℝ = 0
    rw [real_inner_comm, inner_sub_right] at horth
    have hp₀ : ⟪stokesConstantPressure Ω, p₀⟫_ℝ = 0 := p.property
    change ⟪stokesConstantPressure Ω, p₀⟫_ℝ - ⟪stokesConstantPressure Ω, q⟫_ℝ = 0 at horth
    linarith only [horth, hp₀]
  refine ⟨⟨q, S.starProjection_apply_mem _, hq⟩, fun v hv => ?_⟩
  change ‖p₀ - S.starProjection p₀‖ ≤ ‖p₀ - F v‖
  rw [S.starProjection_minimal]
  exact ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ (⟨F v, v, hv, rfl⟩ : S)

set_option maxHeartbeats 3300000 in
-- Elaborate the restricted measure and the gauge-preserving approximation together.
/-- Orthogonal projection onto the conforming Q₁ pressure space preserves
mean zero and gives second-order physical $L^2$ approximation of $H^2$ data. -/
theorem exists_stokesRectangleQ1MeanZero_secondOrder_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} [IsFiniteMeasure μ[D]] {J : Type*} [Fintype J] [Nonempty J]
      (M : PoissonRectangleQ1Mesh D J) (p : H[2,D]) (g : V → ℝ),
      weakDeriv p 0 ∈ stokesMeanZeroPressure D →
      fn p =ᵐ[μ[D]] g → ContinuousOn g (closure (D : Set V)) →
      ∃ q : stokesRectangleQ1MeanZero M,
        ‖weakDeriv p 0 - (q : StokesPressure D)‖ ≤
          C * M.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
  obtain ⟨C, hC, hvol⟩ := poissonQ1Interpolation_L2_le
  refine ⟨C, hC, ?_⟩
  intro D _ J _ _ M p g hp hg hc
  obtain ⟨q, hq⟩ := exists_stokesRectangleQ1MeanZero_bestApproximation M ⟨weakDeriv p 0, hp⟩
  refine ⟨q, (hq (M.q1Interp g) (M.q1Interp_mem g)).trans ?_⟩
  have he := hvol M.toPoissonRectanglePartition p g hg hc (M.q1Interp g)
    (M.fn_q1Interp_on_cell g) M.meshSize M.size_le_meshSize
  change ‖fnL ℝ basis 1 2 D volume (poissonH2ToH1 p - M.q1Interp g)‖ ≤ _ at he
  rw [map_sub] at he
  exact he

end Pressure
end
end ElmanSilvesterWathen.Chapter08
