/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePerturbationVCycle
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-! # A physical square V-cycle with spatially varying solenoidal wind

The operator is the unstabilized variational convection–diffusion form in
the fitted bilinear spaces. The coarse condition uses the essential supremum
of the wind, and is common to all depths and independent of wind derivatives.
-/

open Matrix MeasureTheory Multigrid Set SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "B" => rectangularCavityBoundaryData zero_lt_one zero_lt_one
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "Wind" => Lp V ⊤ (volume.restrict (G : Set V))
local notation "L" => Matrix.toEuclideanLin
local notation "A[" m "," l "]" => poissonSquareLevelMatrix m l
local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "X[" m "," l "]" => EuclideanSpace ℝ N[m,l]
local notation "h[" m "," l "]" => poissonSquareLevelWidth m l 1

/-- The physical square matrix for the continuous variational wind. -/
def squareVariationalLevelMatrix (m l : ℕ) (ε : ℝ) (w : Wind) : Matrix N[m,l] N[m,l] ℝ :=
  ε • A[m,l] + squareVariationalWindMatrix m l w

/-- The matrix assembles the physical weak convection–diffusion operator
using the free nodal basis and the exact volume integrals. -/
theorem squareVariationalLevelMatrix_eq_gram (m l : ℕ) (ε : ℝ) (w : Wind) :
    squareVariationalLevelMatrix m l ε w =
      (convectionDiffusionForm G ε w).gramMatrix
        (fun i => (poissonSquareLevelBasis m l i).val) := by
  rw [squareVariationalLevelMatrix, ← poissonSquareLevelBasis_stiffness]
  ext i j
  simp only [poissonStiffness, squareVariationalWindMatrix, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, SesqForm.gramMatrix_apply, convectionDiffusionForm_apply]

/-- Coarse compression by exact physical bilinear inclusion agrees with
rediscretization of the common variable-wind form. -/
theorem squareVariationalLevelMatrix_galerkin (m l : ℕ) (ε : ℝ) (w : Wind) :
    let P := poissonSquareLevelProlong m l
    squareVariationalLevelMatrix m l ε w =
      Pᵀ * squareVariationalLevelMatrix m (l + 1) ε w * P := by
  intro P
  let b := poissonSquareLevelBasis m (l + 1)
  let c := poissonSquareLevelBasis m l
  let incl := Submodule.inclusion (poissonSquareLevelSpace_le_succ m l)
  let a := convectionDiffusionForm G ε w
  have hP (j : N[m,l]) : (c j).val = ∑ i, P i j • (b i).val := by
    have hcol (i : N[m,l + 1]) : P i j = b.repr (incl (c j)) i := by
      have hEq : P = poissonBasisProlongation c b incl :=
        (poissonSquareLevelBasis_prolong m l).symm
      rw [hEq, poissonBasisProlongation, LinearMap.toMatrix_apply]
    simp only [hcol, ← Submodule.coe_smul, ← Submodule.coe_sum, b.sum_repr]
    rfl
  have hg := galerkinCoarse_eq_rediscretization a.toLinearMap₁₂ (fun i => (b i).val) P
  simp_rw [← hP] at hg
  rw [squareVariationalLevelMatrix_eq_gram, squareVariationalLevelMatrix_eq_gram]
  exact hg

/-- The assembled weak convection matrix for a solenoidal wind is skew,
since the physical free basis has zero trace on every side. -/
theorem squareVariationalWindMatrix_transpose (m l : ℕ) {W : V → V}
    (hW₀ : ContinuousOn W (closure (G : Set V))) (hW : ContDiffOnClosure ℝ 1 W (G : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (G : Set V)] 0) :
    let K := squareVariationalWindMatrix m l (closureWindLp B hW₀)
    Kᵀ = -K := by
  intro K
  ext i j
  let v := poissonSquareLevelBasis m l j
  have hv : poissonBoundaryTrace T (frontier (G : Set V)) v.val = 0 := by
    have hz := (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      (poissonSquareLevelSpace_le_zero m l v.property)
    change Lp.monoMeasureL Measure.restrict_le_self ((T).traceL 2 ENNReal.ofNat_ne_top v.val) = 0
    rw [hz, map_zero]
  exact convectionForm_skew T (rectangularCavity_hasSmoothDensity zero_lt_one zero_lt_one)
    hW₀ hW hdiv (poissonSquareLevelBasis m l i).val v.val hv

/-- The solenoidal Galerkin matrix is invertible on every level. -/
theorem squareVariationalLevelMatrix_isUnit (m l : ℕ) {W : V → V}
    (hW₀ : ContinuousOn W (closure (G : Set V))) (hW : ContDiffOnClosure ℝ 1 W (G : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (G : Set V)] 0)
    {ε : ℝ} (hε : 0 < ε) :
    IsUnit (squareVariationalLevelMatrix m l ε (closureWindLp B hW₀)) :=
  squareSkewPerturbation_isUnit m l hε _
    (squareVariationalWindMatrix_transpose m l hW₀ hW hdiv)

/-- Solenoidality gives the actual matrix diagonal used by the point-Jacobi response. -/
theorem squareVariationalJacobi_eq_weightedDiagonal (m l : ℕ) (ε : ℝ) {W : V → V}
    (hW₀ : ContinuousOn W (closure (G : Set V))) (hW : ContDiffOnClosure ℝ 1 W (G : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (G : Set V)] 0) :
    let F := squareVariationalLevelMatrix m l ε (closureWindLp B hW₀)
    squarePerturbationJacobi m l ε = L ((8 / 9 : ℝ) • Matrix.diagonal fun i => (F i i)⁻¹) :=
  squareSkewPerturbationJacobi_eq_weightedDiagonal m l ε _
    (squareVariationalWindMatrix_transpose m l hW₀ hW hdiv)

/-- The width condition is attainable for each fixed bounded wind and positive diffusivity. -/
theorem squareVariational_exists_coarsest (w : Wind) {C ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 40 * (C + 1) * (3 * C ^ 2 + 1) * ‖w‖ * h[m,0] ≤ ε := by
  simpa only [abs_of_nonneg (norm_nonneg w)] using
    (squarePerturbation_exists_coarsest (C := C) hε ‖w‖)

/-- The recursive residual response for the physical variable-wind Galerkin hierarchy. -/
def squareVariationalVCycle (m : ℕ) (ε : ℝ) (w : Wind) (l : ℕ) : Module.End ℝ X[m,l] :=
  squareSkewPerturbationVCycle m ε (fun j => squareVariationalWindMatrix m j w) l

set_option maxHeartbeats 800000 in
-- Elaborate the physical Galerkin transfer and the solenoidal matrices in the abstract bound.
/-- With the coarsest-width condition, the actual solenoidal convection–diffusion
V-cycle reduces the physical gradient energy by a factor uniform over all levels.
The diffusivity and the wind are held fixed as the hierarchy is refined. -/
theorem convectionDiffusionSolenoidal_vCycle_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : V → V}
      (hW₀ : ContinuousOn W (closure (G : Set V))) (_hW : ContDiffOnClosure ℝ 1 W (G : Set V)),
      EuclideanSpace.div W =ᵐ[volume.restrict (G : Set V)] 0 →
      ∀ {ε : ℝ}, 0 < ε → ∀ m,
        let w := closureWindLp B hW₀
        40 * (C + 1) * (3 * C ^ 2 + 1) * ‖w‖ * h[m,0] ≤ ε →
        ∀ l k : ℕ, ∀ b u x : X[m,l],
          let F := L (squareVariationalLevelMatrix m l ε w)
          let S := squareVariationalVCycle m ε w l
          let ρ := (1 + 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2
          F u = b →
          energyNorm (L A[m,l]) (u - ((residualCorrection F S b)^[k]) x) ≤
            ρ ^ k * energyNorm (L A[m,l]) (u - x) ∧ ρ < 1 := by
  obtain ⟨C, hC, ha⟩ := poissonSquareQ1Approximation_uniform
  refine ⟨C, hC, ?_⟩
  intro W hW₀ hW hdiv ε hε m w hmesh
  exact squareSkewPerturbation_vCycle_bound m hC (ha m) hε (norm_nonneg w)
    (fun j => squareVariationalWindMatrix m j w)
    (fun j => squareVariationalWindMatrix_transpose m j hW₀ hW hdiv)
    (fun j => squareVariationalWindMatrix_l2_le m j w)
    (fun j => squareVariationalLevelMatrix_galerkin m j ε w) hmesh

end

end ElmanSilvesterWathen.Chapter07
