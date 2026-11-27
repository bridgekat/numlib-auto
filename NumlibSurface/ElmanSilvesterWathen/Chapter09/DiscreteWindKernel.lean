/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-! # Exact and pressure-tested divergence in an enclosed velocity space -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter06 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}

local notation "V" => FlowSpace d
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "𝔟" => OrthonormalBasis.toBasis (basisFun (Fin d) ℝ)
local notation "val" => fnL ℝ 𝔟 1 2 Ω volume

set_option maxHeartbeats 1600000 in
-- The linear coordinate field has constant divergence one.
/-- In a bounded enclosed domain with the physical Green identity, vanishing
of any one coordinate weak derivative forces a zero-trace function to be zero. -/
theorem enclosedScalar_eq_zero_of_partial_eq_zero
    (T : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (i : Fin d) (u : H) (ht : T.traceL 2 ENNReal.ofNat_ne_top u = 0)
    (hu : weakDeriv u (MultiIndexLE.single i) = 0) : u = 0 := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
  let W : V → V := fun x => L x • EuclideanSpace.single i 1
  have hW : ContDiff ℝ 1 W := L.contDiff.smul contDiff_const
  have hWc : ContinuousOn W (closure (Ω : Set V)) := hW.continuous.continuousOn
  have hdiv (x : V) : EuclideanSpace.div W x = 1 := by
    unfold W
    rw [EuclideanSpace.div_const_smul_single L.differentiable.differentiableAt, L.fderiv]
    simp [L]
  have hc : convectionForm Ω (closureWindLp BD hWc) u u = 0 := by
    rw [convectionForm_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [coeFn_closureWindLp BD hWc, Lp.eq_zero_iff_ae_eq_zero.mp hu] with x hx hy
    rw [hx]
    change ⟪L x • EuclideanSpace.single i (1 : ℝ), gradFn u x⟫_ℝ * fn u x = 0
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [gradFn_apply, hy, Pi.zero_apply, mul_zero, zero_mul]
  have hz := convectionForm_green BD T hd hWc
    (hW.contDiffOn.contDiffOnClosure Ω.isOpen) u u
  rw [hc, zero_add, zero_add, ht] at hz
  have hflux : (∫ x, (↑↑(0 : Lp ℝ 2 BD.σ) : V → ℝ) x *
      (↑↑(0 : Lp ℝ 2 BD.σ) : V → ℝ) x * ⟪W x, BD.ν x⟫_ℝ ∂BD.σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 BD.σ] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  rw [hflux] at hz
  simp only [hdiv, one_mul] at hz
  have hL : ‖val u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    exact hz
  apply fnL_injective (p := 2)
  rw [map_zero, ← norm_eq_zero]
  exact sq_eq_zero_iff.mp hL

set_option maxHeartbeats 1800000 in
-- Matching the Sobolev representatives identifies their weak derivatives with the classical ones.
/-- An enclosed conservative PCD wind represented by a Sobolev velocity has
zero exact weak divergence in volume. -/
theorem discreteWind_exactDivergence_zero_of_enclosedPCD (W : EnclosedPCDWind BD) (u : U)
    (hu : ∀ i, fn (u i) =ᵐ[μ] fun x => W.field x i) : stokesDivergence Ω u = 0 := by
  let F (i : Fin d) : V →L[ℝ] ℝ := EuclideanSpace.proj i
  have hW : ContDiffOn ℝ 1 W.field (Ω : Set V) := W.contDiffOnClosure.contDiffOn
  have hcoeff (i : Fin d) : ContDiffOn ℝ 1 (fun x => W.field x i) (Ω : Set V) :=
    (F i).contDiff.comp_contDiffOn hW
  have hder (i : Fin d) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω (hcoeff i) (hu i) i
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  rw [stokesDivergence_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.2 hder, W.divergence_zero,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hd hΩ
  have hdiff : DifferentiableAt ℝ W.field x :=
    ((hW.differentiableOn (by norm_num)) x hΩ).differentiableAt (Ω.isOpen.mem_nhds hΩ)
  have hcomp (i : Fin d) : fderiv ℝ (fun y => W.field y i) x =
      (F i).comp (fderiv ℝ W.field x) := by
    have hi : HasFDerivAt (F i : V → ℝ) (F i) (W.field x) := (F i).hasFDerivAt
    exact (hi.comp x hdiff.hasFDerivAt).fderiv
  calc
    _ = ∑ i : Fin d, fderiv ℝ (fun y => W.field y i) x (EuclideanSpace.single i 1) :=
      Finset.sum_congr rfl fun i _ => hx i
    _ = EuclideanSpace.div W.field x := by
      unfold EuclideanSpace.div
      exact Finset.sum_congr rfl fun i _ => by rw [hcomp]; rfl
    _ = 0 := hd

end

end ElmanSilvesterWathen.Chapter09
