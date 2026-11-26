/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramAssembledBalances

/-!
# Broken cell data for the mapped Q₁–P₀ Stokes estimator

The physical Sobolev cell representatives are supplied by the
actual conforming nodal velocity and the physical cellwise pressure.
The mapped discrete Laplacian is retained in the momentum residual.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter MeasureTheory Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

set_option maxHeartbeats 2700000 in
-- The assembled interpolation and broken Sobolev realizations are on different open carriers.
/-- The assembled conforming $Q_1$ velocity and cellwise constant
pressure give compatible broken cell representatives for the physical
force-aware residual. -/
theorem exists_stokesParallelogramQ1PZeroCellData
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (w : StokesVelocity Ω) (ph : StokesPressure Ω) (c : I → ℝ)
    (hw : ∀ k, w k ∈ LinearMap.range (M.q1Assembly.sobolevInterpolate (by decide) 2))
    (hp : ∀ i, (ph : V → ℝ) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => c i) :
    ∃ (wT : ∀ i : I, Fin 2 → H₂[quadrilateralOpenCell (M.vertex i)])
      (pT : ∀ i : I, H[quadrilateralOpenCell (M.vertex i)]),
      (∀ i, stokesParallelogramRestrictVelocity M i w =
        stokesVelocityOfH2 (quadrilateralOpenCell (M.vertex i)) (wT i)) ∧
      (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
      ∀ i, fn (pT i) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => c i := by
  classical
  let K (i : I) := quadrilateralOpenCell (M.vertex i)
  choose g hg using hw
  let F (i : I) (k : Fin 2) := parallelogramQ1Interpolate (M.strictConvex i) (g k)
  have hb (i : I) : Bornology.IsBounded (K i : Set V) :=
    (compact_quadrilateralCell (M.vertex i)).isBounded.subset interior_subset
  have hF (i : I) (k : Fin 2) : ContDiff ℝ 2 (F i k) := by
    let f := poissonReferenceTensor q1Axis (g k ∘ quadrilateralElementMap (M.vertex i))
    have h : ContDiff ℝ 2 f := by
      dsimp only [f, poissonReferenceTensor, nodalInterp]
      exact ContDiff.sum fun j _ => (referenceTensorShape_contDiff q1Axis j 2).smul contDiff_const
    exact h.comp ((parallelogramLinearPart (M.strictConvex i)).symm.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hv (i : I) (k : Fin 2) : ∃ z : H₂[K i], fn z =ᵐ[μ[K i]] F i k :=
    (((hF i k).memSobolev_of_isBounded (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hq (i : I) : ∃ z : H[K i], fn z =ᵐ[μ[K i]] fun _ => c i :=
    (((contDiff_const : ContDiff ℝ 1 (fun _ : V => c i)).memSobolev_of_isBounded
      (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  choose wT hwT using hv
  choose pT hpT using hq
  refine ⟨wT, pT, ?_, ?_, hpT⟩
  · intro i
    apply PiLp.ext
    intro k
    apply ext_of_fn_ae_eq
    have ha := M.q1Assembly.fn_sobolevInterpolate (by decide) 2 (g k)
    rw [hg k] at ha
    have hcell := M.q1Interpolate_eqOn_parallelogram i (hpar i) (g k)
    rw [← closure_quadrilateralOpenCell (M.strictConvex i)] at hcell
    exact (stokesParallelogram_fn_restrictTest_of_rep M (w k) _ ha i _ hcell).trans
      (hwT i k).symm
  · intro i
    apply Lp.ext
    exact (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) ph).trans
      ((hp i).trans (hpT i).symm)

end

end ElmanSilvesterWathen.Chapter03
