/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Numlib.Optimization.FischerBurmeister.Differential

/-!
# Semismoothness of Fischer–Burmeister merit residuals
-/

open Numlib.Optimization Set
open scoped NNReal Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

/-- A continuously differentiable field gives a semismooth FB residual. -/
theorem isSemismoothAt_fischerBurmeisterResidual (hF : ContDiffAt ℝ 1 F x) :
    IsSemismoothAt (fischerBurmeisterResidual F) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  have h (i : ι) : IsSemismoothAt (fun y : E ↦ fischerBurmeister (y i) (F y i)) x := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP : ContDiffAt ℝ 1 (fun y : E ↦ (y i, F y i)) x :=
      P.contDiff.contDiffAt.prodMk (P.contDiff.contDiffAt.comp x hF)
    exact IsSemismoothAt.comp (f := fun y : E ↦ (y i, F y i))
      (isStronglySemismoothAt_fischerBurmeister (x i, F x i)).isSemismoothAt hP.isSemismoothAt
  exact (L.isStronglySemismoothAt _).isSemismoothAt.comp (IsSemismoothAt.pi h)

/-- A continuously differentiable field with locally Lipschitz derivative
gives a strongly semismooth FB residual. -/
theorem isStronglySemismoothAt_fischerBurmeisterResidual (hF : ContDiffAt ℝ 1 F x)
    {K : ℝ≥0} {U : Set E} (hU : U ∈ 𝓝 x) (hD : LipschitzOnWith K (fderiv ℝ F) U) :
    IsStronglySemismoothAt (fischerBurmeisterResidual F) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  have hSF : IsStronglySemismoothAt F x := hF.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hU hD
  have h (i : ι) : IsStronglySemismoothAt (fun y : E ↦ fischerBurmeister (y i) (F y i)) x := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi := (P.isStronglySemismoothAt x).prodMk ((P.isStronglySemismoothAt (F x)).comp hSF)
    exact IsStronglySemismoothAt.comp (f := fun y : E ↦ (y i, F y i))
      (isStronglySemismoothAt_fischerBurmeister (x i, F x i)) hi
  exact (L.isStronglySemismoothAt _).comp (IsStronglySemismoothAt.pi h)

end Complementarity
