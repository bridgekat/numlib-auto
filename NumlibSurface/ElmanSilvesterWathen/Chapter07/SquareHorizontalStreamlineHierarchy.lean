/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FlowLineSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareStreamlineLevels
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineRegular

/-! # A horizontal streamline V-cycle on constructed square meshes -/

open Filter Matrix
open scoped Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter02 Chapter03 Chapter06

noncomputable section

local notation "N[" m "," l "]" => poissonSquareLevel m l

/-- Each level uses the forward horizontal sweep, the physical bilinear
prolongation, its transpose, and the exact coarsest solution. A constant
coefficient function gives the Galerkin hierarchy for the shared form. -/
def squareHorizontalStreamlineVCycle (m : ℕ) (ε speed : ℝ) (δ : ℕ → ℝ)
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[m,l]) :=
  let F k := squareStreamlineLevelMatrix m k ε speed (δ k)
  let line k := flowLineResponse Prod.snd (F k)
  convectionDiffusionMultigridHierarchy (fun k => (F k).toEuclideanLin) line line
    (fun k => convectionDiffusionGridTransfer (poissonSquareLevelProlong m k))
    preSteps postSteps (F 0)⁻¹.toEuclideanLin l

/-- A physical instance of §7.3.1 on the constructed dyadic square meshes
with homogeneous Dirichlet data and constant horizontal wind. The level
weights are the independently recomputed physical values in (6.44). -/
def convectionDiffusionStreamlineMeshHierarchy (m : ℕ) (ε speed : ℝ)
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[m,l]) :=
  squareHorizontalStreamlineVCycle m ε speed (fun k => squareStreamlineLevelWeight m k ε speed)
    preSteps postSteps l

/-- One iteration with the physical V-cycle response carries out the
presweeps, recursive coarse solve from zero, and postsweeps. -/
theorem convectionDiffusionStreamlineMeshHierarchy_step (m : ℕ) (ε speed : ℝ)
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) (b x : EuclideanSpace ℝ N[m,l + 1]) :
    let F := squareStreamlineLevelMatrix m (l + 1) ε speed
      (squareStreamlineLevelWeight m (l + 1) ε speed)
    let line := flowLineResponse Prod.snd F
    let T := convectionDiffusionGridTransfer (poissonSquareLevelProlong m l)
    let C := convectionDiffusionStreamlineMeshHierarchy m ε speed preSteps postSteps
    Multigrid.residualCorrection F.toEuclideanLin (C (l + 1)) b x =
      Multigrid.twoGridStep F.toEuclideanLin T (C l) 1
        line line (preSteps (l + 1)) (postSteps (l + 1)) b x := by
  intro F line T C
  let A (k : ℕ) := squareStreamlineLevelMatrix m k ε speed
    (squareStreamlineLevelWeight m k ε speed)
  let sweep (k : ℕ) := flowLineResponse Prod.snd (A k)
  exact convectionDiffusionMultigridHierarchy_step (fun k => (A k).toEuclideanLin) sweep sweep
    (fun k => convectionDiffusionGridTransfer (poissonSquareLevelProlong m k))
    preSteps postSteps (A 0)⁻¹.toEuclideanLin l b x

/-- The full physical level operator is invertible for nonnegative
stabilization and positive diffusivity. -/
theorem squareStreamlineLevelMatrix_isUnit (m l : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (speed : ℝ) :
    IsUnit (squareStreamlineLevelMatrix m l ε speed δ) :=
  isUnit_of_forall_dotProduct_mulVec_pos
    (squareStreamlineLevelMatrix_dotProduct_pos m l hε hδ speed)

/-- The coarsest response solves the physical equation, including when
the coarsest streamline weight is active. -/
theorem convectionDiffusionStreamlineMeshHierarchy_base_solves (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (speed : ℝ) (preSteps postSteps : ℕ → ℕ)
    (b : EuclideanSpace ℝ N[m,0]) :
    let F := squareStreamlineLevelMatrix m 0 ε speed (squareStreamlineLevelWeight m 0 ε speed)
    F.toEuclideanLin (convectionDiffusionStreamlineMeshHierarchy m ε speed preSteps postSteps 0 b)
      = b := by
  intro F
  have hδ := streamlineDiffusionParameter_nonneg speed _ ε (poissonSquareLevelWidth_pos m 0).le
  exact toEuclideanLin_mul_nonsing_inv_apply
    (squareStreamlineLevelMatrix_isUnit m 0 hε hδ speed) b

/-- At each level every physical horizontal line can be solved exactly.
The product sweep is ordered by the physical heights of those lines. -/
theorem squareStreamlineLevel_exact_sweep (m l : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (speed : ℝ) (b x : EuclideanSpace ℝ N[m,l]) :
    let F := squareStreamlineLevelMatrix m l ε speed δ
    ∃ hD : IsUnit (blockDiagPart Prod.snd F),
      Projection.multiplicativeStep F.toEuclideanLin b (EuclideanSpace.blockSubspace ℝ Prod.snd)
        (EuclideanSpace.blockSubspace ℝ Prod.snd) (isNondegeneratePair_blockSubspace hD)
        (Finset.sort (Finset.univ : Finset (Fin (poissonSquareLevelSize m l)))) x =
      Multigrid.residualCorrection F.toEuclideanLin (flowLineResponse Prod.snd F) b x := by
  intro F
  have hD := blockDiagPart_isUnit_of_positive_quadratic Prod.snd F
    (squareStreamlineLevelMatrix_dotProduct_pos m l hε hδ speed)
  exact ⟨hD, flowLineResponse_sweep Prod.snd F hD b x⟩

/-- The matrix solved on each physical horizontal line of the constructed
square hierarchy is tridiagonal, including with active stabilization. -/
theorem squareStreamlineLevel_horizontalBlock_isTridiagonal (m l : ℕ) (ε speed δ : ℝ)
    (j : Fin (poissonSquareLevelSize m l)) :
    ((squareStreamlineLevelMatrix m l ε speed δ).submatrix (fun i => (i, j))
      (fun i => (i, j))).IsTridiagonal := by
  refine isTridiagonal_iff_fin.2 fun i k hik => ?_
  exact squareStreamlineStencil_zero_of_far (poissonSquareLevelWidth m l 1) ε
    (planeVector speed 0) δ (i := (i, j)) (j := (k, j)) (by dsimp only; omega)

/-- The separately stabilized matrices satisfy the Galerkin relation
on the dyadic tail where both physical weights vanish. -/
theorem squareStreamlineRediscretization_eventually_galerkin (m : ℕ) (ε speed : ℝ) :
    ∀ᶠ l in atTop,
      let F (k : ℕ) := squareStreamlineLevelMatrix m k ε speed
        (squareStreamlineLevelWeight m k ε speed)
      let P := poissonSquareLevelProlong m l
      F l = Pᵀ * F (l + 1) * P := by
  have h := squareStreamlineLevelWeight_eventually_zero m ε speed
  have hs := (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [h, hs] with l h₀ h₁
  dsimp only
  rw [h₀, h₁]
  exact squareStreamlineLevelMatrix_galerkin m l ε speed 0

/-- At fixed positive diffusivity the actual level matrices are eventually
M-matrices, so the horizontal sweep reduces the residual at each such level. -/
theorem squareStreamlineRediscretization_eventually_isMMatrix (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (speed : ℝ) :
    ∀ᶠ l in atTop, (squareStreamlineLevelMatrix m l ε speed
      (squareStreamlineLevelWeight m l ε speed)).IsMMatrix := by
  have hz := squareStreamlineLevelWeight_eventually_zero m ε speed
  have hZ := squareQ1LineMatrix_eventually_isZMatrix (poissonSquareLevelSize m)
    (poissonSquareLevelWidth_pos m) (squareStreamlineLevelWidth_tendsto m)
    hε (planeVector speed 0)
  filter_upwards [hz, hZ] with l hl hzl
  rw [hl]
  exact isMMatrix_of_forall_dotProduct_mulVec_pos
    (squareStreamlineLevelMatrix_dotProduct_pos m l hε le_rfl speed)
    (squareStreamlineLevelMatrix_zero m l ε speed ▸ hzl)

/-- On every sufficiently fine physical dyadic pair, exact coarse
correction with enough forward sweeps contracts by the prescribed factor
in the Euclidean coefficient norm. The sweep count may depend on the level. -/
theorem squareStreamlineRediscretization_eventually_twoGrid_contraction (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (speed : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ l in atTop,
      let F (k : ℕ) := squareStreamlineLevelMatrix m k ε speed
        (squareStreamlineLevelWeight m k ε speed)
      ∀ᶠ k : ℕ in atTop, ∀ b u x : EuclideanSpace ℝ N[m,l + 1],
        (F (l + 1)).toEuclideanLin u = b →
        ‖multigridIterationError u
          (Multigrid.twoGridStep (F (l + 1)).toEuclideanLin
            (convectionDiffusionGridTransfer (poissonSquareLevelProlong m l))
            (F l)⁻¹.toEuclideanLin 1 (flowLineResponse Prod.snd (F (l + 1))) 0 k 0 b x)‖ ≤
          q * ‖multigridIterationError u x‖ := by
  have h := squareStreamlineRediscretization_eventually_isMMatrix m hε speed
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with l hl
  intro F
  have hδ := streamlineDiffusionParameter_nonneg speed _ ε
    (poissonSquareLevelWidth_pos m (l + 1)).le
  have hD := blockDiagPart_isUnit_of_positive_quadratic Prod.snd (F (l + 1))
    (squareStreamlineLevelMatrix_dotProduct_pos m (l + 1) hε hδ speed)
  exact flowLineTwoGrid_eventually_contraction Prod.snd (F (l + 1)) (F l)
    (poissonSquareLevelProlong m l) hD hl hq

/-- On a sufficiently fine dyadic level, enough forward presweeps on
the outer level contract the physical V-cycle in the Euclidean norm.
The lower levels may use any fixed presweep counts and no postsweeps. -/
theorem squareStreamlineRediscretization_eventually_vCycle_contraction (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (speed : ℝ) (preSteps : ℕ → ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ l in atTop,
      let F := squareStreamlineLevelMatrix m (l + 1) ε speed
        (squareStreamlineLevelWeight m (l + 1) ε speed)
      ∀ᶠ k : ℕ in atTop, ∀ b u x : EuclideanSpace ℝ N[m,l + 1], F.toEuclideanLin u = b →
        ‖multigridIterationError u (Multigrid.residualCorrection F.toEuclideanLin
          (convectionDiffusionStreamlineMeshHierarchy m ε speed
            (Function.update preSteps (l + 1) k) 0 (l + 1)) b x)‖ ≤
          q * ‖multigridIterationError u x‖ := by
  have h := squareStreamlineRediscretization_eventually_isMMatrix m hε speed
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with l hM
  intro F
  let T := convectionDiffusionGridTransfer (poissonSquareLevelProlong m l)
  let C := convectionDiffusionStreamlineMeshHierarchy m ε speed preSteps 0 l
  have hδ := streamlineDiffusionParameter_nonneg speed _ ε
    (poissonSquareLevelWidth_pos m (l + 1)).le
  have hD := blockDiagPart_isUnit_of_positive_quadratic Prod.snd F
    (squareStreamlineLevelMatrix_dotProduct_pos m (l + 1) hε hδ speed)
  filter_upwards [flowLineTwoGrid_eventually_contraction_with_coarse_response
    Prod.snd F hD hM T C hq] with k hk
  intro b u x hu
  have hbelow (j : ℕ) (hj : j ≤ l) :
      convectionDiffusionStreamlineMeshHierarchy m ε speed
        (Function.update preSteps (l + 1) k) 0 j =
      convectionDiffusionStreamlineMeshHierarchy m ε speed preSteps 0 j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j + 1 ≠ l + 1 := by omega
      have hi := ih (by omega)
      simp only [convectionDiffusionStreamlineMeshHierarchy, squareHorizontalStreamlineVCycle,
        convectionDiffusionMultigridHierarchy] at hi ⊢
      simp only [Multigrid.vCycleResponse, Function.update_of_ne hj', hi]
  rw [convectionDiffusionStreamlineMeshHierarchy_step, hbelow l le_rfl, Function.update_self]
  exact hk b u x hu

end

end ElmanSilvesterWathen.Chapter07
