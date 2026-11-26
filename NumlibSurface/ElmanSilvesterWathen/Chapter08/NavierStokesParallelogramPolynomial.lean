/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesParallelogramResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LowOrderResidual

/-! # Physical Laplacian in the affine-mapped Q₁–P₀ momentum row -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter06 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
open TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

private abbrev coord (L : V →L[ℝ] V) (j : Fin 2) : V →L[ℝ] ℝ := (EuclideanSpace.proj j).comp L

private theorem mappedBilinear_fderiv (L : V →L[ℝ] V) (o : V) (a b c d : ℝ) (x : V) :
    fderiv ℝ (fun y => rectangularQ1 a b c d (L (y - o))) x =
      (b + d * coord L 1 (x - o)) • coord L 0 + (c + d * coord L 0 (x - o)) • coord L 1 := by
  have h (j : Fin 2) : HasFDerivAt (fun y => coord L j (y - o)) (coord L j) x := by
    have hz := (coord L j).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hz
  have hg := ((((h 0).const_mul b).const_add a).add ((h 1).const_mul c)).add
    (((h 0).mul (h 1)).const_mul d)
  change HasFDerivAt (fun y => rectangularQ1 a b c d (L (y - o))) _ x at hg
  rw [hg.fderiv]
  ext z
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Laplacian of a reference bilinear profile after a physical affine
change of coordinates. The mixed coefficient contributes through the
dot product of the two inverse-coordinate derivative rows. -/
theorem navierStokesMappedBilinear_laplacian
    (L : V →L[ℝ] V) (o : V) (a b c d : ℝ) (x : V) :
    Laplacian.laplacian (fun y => rectangularQ1 a b c d (L (y - o))) x =
      2 * d * ∑ j : Fin 2, L (EuclideanSpace.single j 1) 0 * L (EuclideanSpace.single j 1) 1 := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single]
  rw [show fderiv ℝ (fun y => rectangularQ1 a b c d (L (y - o))) = _ from
    funext (mappedBilinear_fderiv L o a b c d)]
  let A : V →L[ℝ] V →L[ℝ] ℝ :=
    (coord L 1).smulRight (d • coord L 0) + (coord L 0).smulRight (d • coord L 1)
  have hA : (fun y : V =>
      (b + d * coord L 1 (y - o)) • coord L 0 + (c + d * coord L 0 (y - o)) • coord L 1) =
      fun y => A y + ((b - d * coord L 1 o) • coord L 0 + (c - d * coord L 0 o) • coord L 1) := by
    funext y
    ext z
    simp [A, map_sub]
    ring
  rw [hA, (A.hasFDerivAt.add_const _).fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [A, coord]
  ring

private theorem referenceQ1_as_bilinear (g : V → ℝ) :
    ∃ a b c d : ℝ, poissonReferenceTensor q1Axis g = rectangularQ1 a b c d := by
  let s (j : Fin 4) := g (quadrilateralReferenceVertex j)
  refine ⟨(s 0 + s 1 + s 2 + s 3) / 4, (-s 0 + s 1 + s 2 - s 3) / 4,
    (-s 0 - s 1 + s 2 + s 3) / 4, (s 0 - s 1 + s 2 - s 3) / 4, ?_⟩
  funext x
  rw [poissonReferenceQ1_eq_quadMap]
  have hshape (j : Fin 4) :
      quadrilateralShape j (fun i => x i) =
        quadrilateralShape j ![x 0, x 1] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold quadrilateralMap rectangularQ1
  change (∑ j : Fin 4, quadrilateralShape j (fun i => x i) • s j) = _
  simp only [hshape, Fin.sum_univ_four, equation_1_26, smul_eq_mul]
  simp
  ring

set_option maxHeartbeats 3900000 in
-- The mapped nodal realization is compared with the broken H² classes and their weak Laplacians.
/-- The physical momentum residual of an actual mapped Q₁–P₀ field contains
the force, the constant mapped viscous Laplacian, and the actual advection.
The physical pressure derivative vanishes on each open cell. -/
theorem navierStokesParallelogramQ1PZero_momentum_ae
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (ν : ℝ) (f : Fin 2 → StokesPressure Ω) (uh : StokesVelocity Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q1Assembly.sobolevInterpolate (by decide) 2))
    (i : I)
    (w : ∀ j, Fin 2 → H[2,quadrilateralOpenCell (M.vertex j)])
    (p : ∀ j, H[1,quadrilateralOpenCell (M.vertex j)])
    (hwi : stokesParallelogramRestrictVelocity M i uh =
      stokesVelocityOfH2 (quadrilateralOpenCell (M.vertex i)) (w i))
    (p₀ : ℝ) (hp : fn (p i) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => p₀) :
    let K := quadrilateralOpenCell (M.vertex i)
    let L := (parallelogramLinearPart (M.strictConvex i)).symm
    let o := quadrilateralElementMap (M.vertex i) 0
    ∃ a b c d : Fin 2 → ℝ, ∀ k : Fin 2,
      (fn (w i k) =ᵐ[μ[K]] fun x => rectangularQ1 (a k) (b k) (c k) (d k) (L (x - o))) ∧
      ((navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k : V → ℝ) =ᵐ[μ[K]]
        fun x => stokesParallelogramRestrictPressure M i (f k) x +
          ν * (2 * d k *
            ∑ j : Fin 2, L (EuclideanSpace.single j 1) 0 * L (EuclideanSpace.single j 1) 1) -
          ∑ j, fn (w i j) x *
            weakDeriv (stokesVelocityOfH2 K (w i) k) (MultiIndexLE.single j) x := by
  classical
  intro K L o
  choose g hg using hw
  have hpieces (k : Fin 2) := referenceQ1_as_bilinear (g k ∘ quadrilateralElementMap (M.vertex i))
  choose a b c d habcd using hpieces
  refine ⟨a, b, c, d, fun k => ?_⟩
  have hcell := M.q1Interpolate_eqOn_parallelogram i (hpar i) (g k)
  rw [← closure_quadrilateralOpenCell (M.strictConvex i)] at hcell
  have hu := M.q1Assembly.fn_sobolevInterpolate (by decide) 2 (g k)
  rw [hg k] at hu
  have hrep := stokesParallelogram_fn_restrictTest_of_rep M (uh k) _ hu i _ hcell
  have hwi' : stokesParallelogramRestrictH1 M i (uh k) =
      stokesVelocityOfH2 K (w i) k :=
    congrArg (fun v : StokesVelocity K => v k) hwi
  rw [hwi', stokesVelocityOfH2_fn] at hrep
  have hpoly : fn (w i k) =ᵐ[μ[K]]
      fun x => rectangularQ1 (a k) (b k) (c k) (d k) (L (x - o)) := by
    refine hrep.trans (Eventually.of_forall fun x => ?_)
    unfold parallelogramQ1Interpolate
    rw [Function.comp_apply, habcd k]
  refine ⟨hpoly, ?_⟩
  have hs : ContDiff ℝ 2 (fun x : V => rectangularQ1 (a k) (b k) (c k) (d k) (L (x - o))) := by
    unfold rectangularQ1
    fun_prop
  have hl := poissonLaplacian_ae_eq hs.contDiffOn hpoly
  have hderiv := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn K contDiffOn_const hp k
  have hrow := navierStokesCellResiduals_momentum_ae (navierStokesParallelogramEmbedding M hpar i)
    ν (fun j => stokesParallelogramRestrictPressure M i (f j)) (w i) (p i) k
  refine hrow.trans ?_
  filter_upwards [hl, hderiv] with x hl' hp'
  rw [hl', hp', fderiv_const_apply, zero_apply, sub_zero]
  have hL :
      Laplacian.laplacian (fun y : V => rectangularQ1 (a k) (b k) (c k) (d k) (L (y - o))) x =
        2 * d k * ∑ j : Fin 2, L (EuclideanSpace.single j 1) 0 * L (EuclideanSpace.single j 1) 1 :=
    navierStokesMappedBilinear_laplacian (L : V →L[ℝ] V) o (a k) (b k) (c k) (d k) x
  rw [hL]

end

end ElmanSilvesterWathen.Chapter08
