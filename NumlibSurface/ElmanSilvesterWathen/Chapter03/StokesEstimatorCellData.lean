/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementApproximation

/-! # Physical cell data for the low-order Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*}

/-- The volume momentum residual vanishes for physical bilinear velocity
and constant pressure with no volume force. The divergence can still be
affine on a rectangle. -/
theorem stokesCellMomentum_eq_zero_of_q1_pzero {T : Opens V}
    (u : Fin 2 → H₂[T]) (p : H[T]) (a b c d : Fin 2 → ℝ) (c₀ : ℝ)
    (hu : ∀ k, fn (u k) =ᵐ[μ[T]] Chapter06.rectangularQ1 (a k) (b k) (c k) (d k))
    (hp : fn p =ᵐ[μ[T]] fun _ => c₀) (k : Fin 2) :
    (stokesAposterioriResiduals u p).1 k = 0 := by
  let f := Chapter06.rectangularQ1 (a k) (b k) (c k) (d k)
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun x : V => a k + b k * x 0 + c k * x 1 + d k * (x 0 * x 1))
    fun_prop
  have hL : sobolevLaplacianL T (u k) = 0 := by
    apply Lp.ext
    have hzero : Laplacian.laplacian f =ᵐ[μ[T]] (0 : V → ℝ) :=
      Filter.Eventually.of_forall (Chapter06.laplacian_rectangularQ1 (a k) (b k) (c k) (d k))
    exact (poissonLaplacian_ae_eq hf.contDiffOn (hu k)).trans
      (hzero.trans (Lp.coeFn_zero ℝ 2 μ[T]).symm)
  have hP : weakDeriv p (MultiIndexLE.single k) = 0 := by
    apply Lp.ext
    filter_upwards [Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T contDiffOn_const hp k,
      Lp.coeFn_zero ℝ 2 μ[T]] with x hx hz
    rw [hx, hz]
    simp
  simp only [stokesAposterioriResiduals, hL, hP, sub_zero]

set_option maxHeartbeats 1800000 in
-- Assemble the cellwise Sobolev representatives and identify their weak classes.
/-- A conforming assembled Q₁ velocity and a physical P₀ pressure provide
the cellwise Sobolev representatives used by the residual estimator. -/
theorem exists_stokesRectangleQ1PZeroCellData [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (w : StokesVelocity Ω) (hw : ∀ k, w k ∈ M.q1Space) (c : I → ℝ) :
    ∃ (wT : ∀ j, Fin 2 → H₂[(M.cells j).cell]) (pT : ∀ j, H[(M.cells j).cell]),
      (∀ j, stokesRectangleRestrictVelocity M j w =
        stokesVelocityOfH2 (M.cells j).cell (wT j)) ∧
      (∀ j, stokesRectangleRestrictPressure M j (stokesRectanglePZeroExpansion M c) =
        weakDeriv (pT j) 0) ∧
      (∀ j, ∃ a b c d : Fin 2 → ℝ, ∀ k,
        fn (wT j k) =ᵐ[μ[(M.cells j).cell]] Chapter06.rectangularQ1 (a k) (b k) (c k) (d k)) ∧
      ∀ j, fn (pT j) =ᵐ[μ[(M.cells j).cell]] fun _ => c j := by
  let T (j : I) := (M.cells j).cell
  let q (j : I) (k : Fin 2) := poissonQ1CellPolynomial M ⟨w k, hw k⟩ j
  have hbounded (j : I) : Bornology.IsBounded (T j : Set V) :=
    M.triangulation.isBounded.subset (M.cell_le j)
  have hpoly (j : I) (k : Fin 2) : ContDiff ℝ 2 (q j k).eval := by
    unfold PoissonQ1CellPolynomial.eval Chapter06.rectangularQ1
    fun_prop
  have hW (j : I) (k : Fin 2) : ∃ v : H₂[T j], fn v =ᵐ[μ[T j]] (q j k).eval := by
    exact (((hpoly j k).memSobolev_of_isBounded (hbounded j) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hP (j : I) : ∃ p : H[T j], fn p =ᵐ[μ[T j]] (fun _ => c j) := by
    exact (((contDiff_const : ContDiff ℝ 1 (fun _ : V => c j)).memSobolev_of_isBounded
      (hbounded j) 2).memSobolevMultiIndex
        (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  choose wT hW using hW
  choose pT hP using hP
  refine ⟨wT, pT, ?_, ?_, ?_, hP⟩
  · intro j
    apply PiLp.ext
    intro k
    apply ext_of_fn_ae_eq
    exact (fn_restrictL (M.cell_le j) (w k)).trans
      ((poissonQ1CellPolynomial_ae_eq M ⟨w k, hw k⟩ j).trans (hW j k).symm)
  · intro j
    apply Lp.ext
    have h₁ := Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le j) le_rfl)
      (stokesRectanglePZeroExpansion M c)
    exact h₁.trans ((stokesRectanglePZeroExpansion_ae_cell c j).trans (hP j).symm)
  · intro j
    exact ⟨fun k => (q j k).constant, fun k => (q j k).horizontal, fun k => (q j k).vertical,
      fun k => (q j k).mixed, hW j⟩

end

end ElmanSilvesterWathen.Chapter03
