/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.MMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FittedQ1Transfer
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinRectangularInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinVolumeApproximation

/-! # The physical Galerkin coarse–fine inverse estimate on rectangles

The estimate uses the coefficient Euclidean norm in §7.3.2 and bounds the
inverse defect in §7.3.4. The two factors of the fine mesh width in the
volume error cancel the mass scaling of the input and output coefficients.
-/

open Matrix MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06

noncomputable section
universe u

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "V₂" => poissonVolumeValue

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V}

section Assembly

variable {E I : Type*} [Fintype E] [Fintype I]

/-- The physical free-node matrix of a bilinear form assembled on the fitted
rectangular mesh. -/
def fittedQ1Matrix (D : PoissonQ1MeshData Ω E) (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ) :
    Matrix (fittedQ1FreeNode D) (fittedQ1FreeNode D) ℝ :=
  Matrix.of fun i j => a (fittedQ1FreeBasis D j).val (fittedQ1FreeBasis D i).val

private theorem reconstruct_basis {J : Type*} [Fintype J] {S : Submodule ℝ H₁[Ω]}
    (b : Module.Basis J ℝ S) (x : J → ℝ) :
    convectionDiffusionReconstruct (fun j => (b j).val) x = (b.equivFun.symm x).val := by
  have h := congrArg Subtype.val (b.sum_repr (b.equivFun.symm x))
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  simpa only [convectionDiffusionReconstruct, LinearMap.coe_mk, AddHom.coe_mk,
    show ∀ j, b.repr (b.equivFun.symm x) j = x j from
      fun j => congrFun (b.equivFun.apply_symm_apply x) j] using h

private theorem fittedQ1Prolongation_expansion {F : PoissonQ1MeshData Ω E}
    {C : PoissonQ1MeshData Ω I} (h : FittedQ1Refines F C) (j : fittedQ1FreeNode C) :
    (fittedQ1FreeBasis C j).val =
      convectionDiffusionReconstruct (fun i => (fittedQ1FreeBasis F i).val)
        (fun i => fittedQ1Prolongation h i j) := by
  let b := fittedQ1FreeBasis F
  let u := Submodule.inclusion h.free_le (fittedQ1FreeBasis C j)
  have hcol : (fun i => fittedQ1Prolongation h i j) = b.equivFun u := by
    funext i
    rw [fittedQ1Prolongation, poissonBasisProlongation, LinearMap.toMatrix_apply]
    rfl
  rw [hcol, reconstruct_basis, LinearEquiv.symm_apply_apply]
  rfl

/-- With the same form at both levels the actual coarse matrix is exactly the
Galerkin compression by physical prolongation. -/
theorem fittedQ1Matrix_galerkin {F : PoissonQ1MeshData Ω E} {C : PoissonQ1MeshData Ω I}
    (h : FittedQ1Refines F C) (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ) :
    fittedQ1Matrix C a =
      (fittedQ1Prolongation h)ᵀ * fittedQ1Matrix F a * fittedQ1Prolongation h := by
  have he := galerkinCoarse_eq_rediscretization a (fun i => (fittedQ1FreeBasis F i).val)
    (fittedQ1Prolongation h)
  unfold fittedQ1Matrix
  rw [← he]
  ext i j
  simp only [Matrix.of_apply]
  rw [fittedQ1Prolongation_expansion h i, fittedQ1Prolongation_expansion h j]
  rfl

private theorem fittedQ1Matrix_mulVec (D : PoissonQ1MeshData Ω E)
    (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ) (x : fittedQ1FreeNode D → ℝ)
    (i : fittedQ1FreeNode D) :
    (fittedQ1Matrix D a *ᵥ x) i =
      a ((fittedQ1FreeBasis D).equivFun.symm x).val (fittedQ1FreeBasis D i).val := by
  rw [← reconstruct_basis]
  simp only [fittedQ1Matrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    convectionDiffusionReconstruct,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A coercive real form assembles to a strictly positive coefficient
quadratic form on the fitted free nodal basis. -/
theorem fittedQ1Matrix_dotProduct_pos (D : PoissonQ1MeshData Ω E)
    (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ) {ε L : ℝ} (hε : 0 < ε)
    (hcoer : ∀ v ∈ D.free, ε * gradNorm v ^ 2 ≤ a v v)
    (hPoincare : ∀ v ∈ D.free, ‖V₂ v‖ ≤ L * gradNorm v)
    (x : fittedQ1FreeNode D → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (fittedQ1Matrix D a *ᵥ x) := by
  let b := fittedQ1FreeBasis D
  let u := b.equivFun.symm x
  have hu : u.val ≠ 0 := by
    intro hn
    apply hx (b.equivFun.symm.injective _)
    rw [map_zero]
    exact Subtype.ext hn
  have hg : 0 < gradNorm u.val := by
    by_contra! hn
    have hz := le_antisymm hn (gradNorm_nonneg _)
    have h := hPoincare u.val u.property
    rw [hz, mul_zero, norm_le_zero_iff] at h
    exact hu (fnL_injective (h.trans
      (map_zero (poissonVolumeValue : H₁[Ω] →L[ℝ] poissonL2 Ω)).symm))
  have hsum : (∑ i, x i • (b i).val) = u.val := by
    rw [← reconstruct_basis]
    rfl
  have hquad : x ⬝ᵥ (fittedQ1Matrix D a *ᵥ x) = a u.val u.val := by
    simp only [dotProduct, fittedQ1Matrix_mulVec]
    conv_rhs => arg 2; rw [← hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hquad]
  exact (mul_pos hε (sq_pos_of_pos hg)).trans_le (hcoer u.val u.property)

private theorem fittedQ1Matrix_weak (D : PoissonQ1MeshData Ω E)
    {a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ} (ℓ : H₁[Ω] →ₗ[ℝ] ℝ)
    {x : fittedQ1FreeNode D → ℝ}
    (hx : fittedQ1Matrix D a *ᵥ x = fun i => ℓ (fittedQ1FreeBasis D i).val) (v : D.free) :
    a ((fittedQ1FreeBasis D).equivFun.symm x).val v.val = ℓ v.val := by
  let b := fittedQ1FreeBasis D
  let u := b.equivFun.symm x
  have hi (i : fittedQ1FreeNode D) : a u.val (b i).val = ℓ (b i).val :=
    (fittedQ1Matrix_mulVec D a x i).symm.trans (congrFun hx i)
  have hv := congrArg Subtype.val (b.sum_repr v)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hv
  change a u.val v.val = ℓ v.val
  rw [← hv]
  simp only [map_sum, map_smul, hi]

/-- A gradient-coercive form assembles to an invertible matrix when the
volume Poincaré bound holds on the physical free space. -/
theorem fittedQ1Matrix_isUnit (D : PoissonQ1MeshData Ω E)
    {a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ} {ε L : ℝ} (hε : 0 < ε)
    (hcoer : ∀ v ∈ D.free, ε * gradNorm v ^ 2 ≤ a v v)
    (hPoincare : ∀ v ∈ D.free, ‖V₂ v‖ ≤ L * gradNorm v) :
    IsUnit (fittedQ1Matrix D a) :=
  isUnit_of_forall_dotProduct_mulVec_pos (fittedQ1Matrix_dotProduct_pos D a hε hcoer hPoincare)

private theorem fittedQ1Matrix_inverse_weak (D : PoissonQ1MeshData Ω E)
    {a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ} (hunit : IsUnit (fittedQ1Matrix D a))
    (ℓ : H₁[Ω] →ₗ[ℝ] ℝ) (v : D.free) :
    a ((fittedQ1FreeBasis D).equivFun.symm
      ((fittedQ1Matrix D a)⁻¹ *ᵥ fun i => ℓ (fittedQ1FreeBasis D i).val)).val v.val = ℓ v.val := by
  apply fittedQ1Matrix_weak D ℓ _ v
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hunit), one_mulVec]

end Assembly

private theorem coarseFineCoefficientBound {I : Type*} [Fintype I]
    (φ : I → H₁[Ω]) (x y : I → ℝ) (f : poissonL2 Ω) {c h T : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hT : 0 ≤ T)
    (hm : c * h ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ (convectionDiffusionMassMatrix Ω φ *ᵥ x))
    (hload : h * ‖f‖ ≤ ‖WithLp.toLp 2 y‖ / Real.sqrt c)
    (hvol : ‖V₂ (convectionDiffusionReconstruct φ x)‖ ≤ T * h ^ 2 * ‖f‖) :
    ‖WithLp.toLp 2 x‖ ≤ (T / c) * ‖WithLp.toLp 2 y‖ := by
  have hsq : (Real.sqrt c * h * ‖WithLp.toLp 2 x‖) ^ 2 ≤
      ‖V₂ (convectionDiffusionReconstruct φ x)‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, ← convectionDiffusionMassMatrix_quadratic]
    exact hm
  have hcoeff := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt c * h * ‖WithLp.toLp 2 x‖)
    (norm_nonneg (V₂ (convectionDiffusionReconstruct φ x)))).mp hsq
  have hsqrt := Real.sqrt_pos.2 hc
  refine le_of_mul_le_mul_left ?_ (mul_pos hsqrt hh)
  calc
    Real.sqrt c * h * ‖WithLp.toLp 2 x‖ ≤ ‖V₂ (convectionDiffusionReconstruct φ x)‖ := hcoeff
    _ ≤ T * h ^ 2 * ‖f‖ := hvol
    _ = (T * h) * (h * ‖f‖) := by ring
    _ ≤ (T * h) * (‖WithLp.toLp 2 y‖ / Real.sqrt c) :=
      mul_le_mul_of_nonneg_left hload (by positivity)
    _ = (Real.sqrt c * h) * ((T / c) * ‖WithLp.toLp 2 y‖) := by
      field_simp [hsqrt.ne', hc.ne']
      nlinarith only [congrArg (fun t => T * ‖WithLp.toLp 2 y‖ * t) (Real.sq_sqrt hc.le)]

/-- The volume Poincaré and gradient coercivity hypotheses follow from positive
essential boundary measure and nonnegative outflow for a smooth divergence-free
wind. The compact embedding and trace are those of the physical domain. -/
theorem fittedQ1ConvectionDiffusion_energyControls {B : BoundaryData Ω}
    (trace : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hΩ : IsPreconnected (Ω : Set V))
    (hcompact : IsCompactEmbedding (V₂ : H₁[Ω] →L[ℝ] poissonL2 Ω).toLinearMap)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set V)] 0)
    {ΓD : Set V} (hΓ : MeasurableSet ΓD) (hσ : B.σ ΓD ≠ 0)
    (hout : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set V) \ ΓD), 0 ≤ ⟪W x, B.ν x⟫_ℝ) (ε : ℝ) :
    let K := (poissonBoundaryTrace trace ΓD).ker
    ∃ L : ℝ, 0 < L ∧ (∀ v ∈ K, ‖V₂ v‖ ≤ L * gradNorm v) ∧
      ∀ v ∈ K, ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW₀) v v := by
  obtain ⟨L, hL, hP⟩ := lemma_1_2 trace hσ hΩ hcompact
  exact ⟨L, hL, hP, fun v hv => convectionDiffusion_coercive trace hd hW₀ hW hdiv hΓ hout ε v hv⟩

set_option maxHeartbeats 1300000 in
-- The proof relates two weak solutions to their assembled coefficient inverses.
/-- **Section 7.3.4** of [elman2014finite]. For the physical Galerkin
discretization on fitted quasi-uniform rectangular Q₁ pairs, the
coefficient Euclidean inverse defect is uniformly bounded under continuous
primal and adjoint Hessian regularity on the fixed homogeneous trace space.
The bound is uniform over mesh widths with fixed physical and shape
constants. If the homogeneous interpolation coefficient is `B * β`, the
proof gives the constant $5(\epsilon+L\|w\|)^2(B\beta)^2 C_a C_p/(\epsilon c)$,
where $c=\rho^2/(36\beta)$ is the fine mass coefficient. -/
theorem coarseFineInverseDifference_meshInstantiation
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (K : Submodule ℝ H₁[Ω])
    {ε L Cp Ca β ρ : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hCp : 0 ≤ Cp) (hCa : 0 ≤ Ca)
    (hβ : 0 < β) (hρ : 0 < ρ)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V)))
    (hPoincare : ∀ v ∈ K, ‖V₂ v‖ ≤ L * gradNorm v)
    (hcoer : ∀ v ∈ K, ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v)
    (hreg : GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂ (convectionDiffusionForm Ω ε w)) K Cp Ca) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {E I : Type u} [Fintype E] [Nonempty E] [Fintype I] [Nonempty I]
      {F : PoissonQ1MeshData Ω E} {C : PoissonQ1MeshData Ω I} (refines : FittedQ1Refines F C),
      F.traceD.ker = K →
      (∀ e, ρ * F.mesh.meshSize ≤ (F.mesh.cells e).size) →
      (∀ e, (F.mesh.cells e).aspect ≤ β) →
      (∀ i, (C.mesh.cells i).aspect ≤ β) →
      C.mesh.meshSize ≤ 2 * F.mesh.meshSize →
      let a := ContinuousLinearMap.toLinearMap₁₂ (convectionDiffusionForm Ω ε w)
      let fine := fittedQ1Matrix F a
      let coarse := fittedQ1Matrix C a
      let P := fittedQ1Prolongation refines
      IsUnit fine ∧ IsUnit coarse ∧
      HasNonsymmetricApproximationProperty fine⁻¹.toEuclideanLin
        (P * coarse⁻¹ * Pᵀ).toEuclideanLin A := by
  obtain ⟨B, hB, hI⟩ := fittedQ1HomogeneousInterpolation
  let M := ε + L * ‖w‖
  let c := (1 / (36 * β)) * ρ ^ 2
  let T := (M ^ 2 / ε) * (B * β) ^ 2 * Ca * Cp
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨5 * T / c, by positivity, ?_⟩
  intro E I _ _ _ _ F C href hF hsize hshapeF hshapeC hcsize a fine coarse P
  have hC : C.traceD.ker = K := href.trace_ker_eq.trans hF
  have hSF : F.free ≤ K := by rw [← hF]; exact inf_le_right
  have hSC : C.free ≤ K := by rw [← hC]; exact inf_le_right
  have hunitF : IsUnit fine := fittedQ1Matrix_isUnit F (a := a) hε
    (fun v hv => hcoer v (hSF hv)) (fun v hv => hPoincare v (hSF hv))
  have hunitC : IsUnit coarse := fittedQ1Matrix_isUnit C (a := a) hε
    (fun v hv => hcoer v (hSC hv)) (fun v hv => hPoincare v (hSC hv))
  refine ⟨hunitF, hunitC, ?_⟩
  intro y
  let r := WithLp.ofLp y
  let h := F.mesh.meshSize
  have hh : 0 < h := by
    obtain ⟨e⟩ := (inferInstance : Nonempty E)
    exact (F.mesh.cells e).width_pos.trans_le ((le_max_left _ _).trans (F.mesh.size_le_meshSize e))
  obtain ⟨f, hf, hload⟩ :=
    coarseFineInverseDifference_rectangular_volume_load F.mesh (fittedQ1FreeEmbedding F)
      hβ hρ hsize hshapeF r
  let ℓ := (Elliptic.load Ω f).toLinearMap
  have hℓ (v : H₁[Ω]) : ℓ v = ⟪f, V₂ v⟫_ℝ := Elliptic.load_apply_inner Ω f v
  have hr : (fun i => ℓ (fittedQ1FreeBasis F i).val) = r := by
    funext i
    rw [hℓ, fittedQ1FreeBasis_val, hf]
  have hrc : (fun i => ℓ (fittedQ1FreeBasis C i).val) = Pᵀ *ᵥ r := by
    rw [← hr]
    exact (fittedQ1Prolongation_transpose_load href ℓ).symm
  let uf := (fittedQ1FreeBasis F).equivFun.symm (fine⁻¹ *ᵥ r)
  let uc := (fittedQ1FreeBasis C).equivFun.symm (coarse⁻¹ *ᵥ (Pᵀ *ᵥ r))
  have hgalF (v : H₁[Ω]) (hv : v ∈ F.free) : a uf.val v = ⟪f, V₂ v⟫_ℝ := by
    rw [← hℓ]
    simpa only [hr] using fittedQ1Matrix_inverse_weak F (a := a) hunitF ℓ ⟨v, hv⟩
  have hgalC (v : H₁[Ω]) (hv : v ∈ C.free) : a uc.val v = ⟪f, V₂ v⟫_ℝ := by
    rw [← hℓ]
    simpa only [hrc] using fittedQ1Matrix_inverse_weak C (a := a) hunitC ℓ ⟨v, hv⟩
  obtain ⟨u, hu, hweak, hhex⟩ := hreg.primal f
  have hcont (v : H₁[Ω]) (_hv : v ∈ K) (z : H₁[Ω]) (hz : z ∈ K) :
      |a v z| ≤ M * gradNorm v * gradNorm z :=
    convectionDiffusion_continuous Ω hε.le w v z (hPoincare z hz)
  have hrateF := convectionDiffusionGalerkin_volumeError a hSF hε hM
    (show 0 ≤ B * β * h by positivity) hCa hcoer hcont
    (fun z hz => hI F hExt hβ.le hh.le hshapeF le_rfl z (hF.symm ▸ hz))
    hreg.adjoint f u uf.val hu hweak uf.property hgalF
  have hrateC := convectionDiffusionGalerkin_volumeError a hSC hε hM
    (show 0 ≤ B * β * (2 * h) by positivity) hCa hcoer hcont
    (fun z hz => hI C hExt hβ.le (by positivity) hshapeC hcsize z (hC.symm ▸ hz))
    hreg.adjoint f u uc.val hu hweak uc.property hgalC
  have hvol : ‖V₂ (uf.val - uc.val)‖ ≤ 5 * T * h ^ 2 * ‖f‖ := by
    rw [map_sub]
    calc
      ‖V₂ uf.val - V₂ uc.val‖ ≤
          ‖V₂ uf.val - V₂ (poissonH2ToH1 u)‖ + ‖V₂ (poissonH2ToH1 u) - V₂ uc.val‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (M ^ 2 / ε) * ((B * β * h) ^ 2 + (B * β * (2 * h)) ^ 2) * Ca *
          Real.sqrt (poissonHessianSq u) := by
        rw [norm_sub_rev (V₂ uf.val)]
        simp only [map_sub] at hrateF hrateC
        apply (add_le_add hrateF hrateC).trans_eq
        ring
      _ ≤ 5 * T * h ^ 2 * ‖f‖ := by
        refine (mul_le_mul_of_nonneg_left hhex (show 0 ≤
          (M ^ 2 / ε) * ((B * β * h) ^ 2 + (B * β * (2 * h)) ^ 2) * Ca by positivity)).trans_eq ?_
        dsimp [T]
        ring
  let x := (fine⁻¹ - P * coarse⁻¹ * Pᵀ) *ᵥ r
  let φ (i : fittedQ1FreeNode F) : H₁[Ω] := (fittedQ1FreeBasis F i).val
  let ψ (i : fittedQ1FreeNode C) : H₁[Ω] := (fittedQ1FreeBasis C i).val
  have hx : convectionDiffusionReconstruct φ x = uf.val - uc.val := by
    simp only [x, sub_mulVec, ← mulVec_mulVec, map_sub,
      convectionDiffusionReconstruct_prolongation φ ψ P (fittedQ1Prolongation_expansion href),
      reconstruct_basis, φ, ψ, uf, uc]
  have hm := coarseFineInverseDifference_rectangular_mass F.mesh (fittedQ1FreeEmbedding F)
    hβ hρ hsize hshapeF x
  have hφ : φ = fun i => (poissonQ1MassBasis F.mesh (fittedQ1FreeEmbedding F i) : H₁[Ω]) := by
    funext i
    exact fittedQ1FreeBasis_val F i
  have hy := coarseFineCoefficientBound φ x r f hc hh
    (show 0 ≤ 5 * T by positivity) (hφ.symm ▸ hm) hload (hx.symm ▸ hvol)
  change ‖(fine⁻¹.toEuclideanLin - (P * coarse⁻¹ * Pᵀ).toEuclideanLin) y‖ ≤ _
  rw [← map_sub, Matrix.toEuclideanLin_apply]
  exact hy

end

end ElmanSilvesterWathen.Chapter07
