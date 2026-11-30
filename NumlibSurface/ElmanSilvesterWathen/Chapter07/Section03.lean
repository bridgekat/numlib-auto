/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section02

/-!
# Elman, Silvester and Wathen, Section 7.3: Multigrid

The rediscretized convection–diffusion operator can change with the mesh and with the streamline
weights. The residual cycle and convergence estimate use whatever coarse operator the discretization
supplies. This material accompanies Chapter 7 of [elman2014finite].

## Not formalized

* **Sections 7.3.1–7.3.4, physical mesh-uniform cycles.** The general convergence claims require
  nonsymmetric smoothing and approximation estimates and mixed-outflow regularity.
-/

namespace ElmanSilvesterWathen.Chapter07

open Filter Matrix
open scoped Topology

section Hierarchy

variable {Grid : ℕ → Type*} [∀ l, AddCommGroup (Grid l)] [∀ l, Module ℝ (Grid l)]

/-- Section 7.3.1 of [elman2014finite]. The convection–diffusion V-cycle uses
the rediscretized operator on each level, a natural grid transfer, and the
chosen line or multidirectional smoother. The base response solves the
coarsest equation in the textbook hierarchy. -/
def convectionDiffusionMultigridHierarchy (F pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (preSteps postSteps : ℕ → ℕ) (base : Module.End ℝ (Grid 0)) (l : ℕ) :
    Module.End ℝ (Grid l) :=
  Multigrid.vCycleResponse F pre post transfer (fun _ => 1) preSteps postSteps base l

/-- The cycle is a linear preconditioner on the residual, including when
coarse stiffness is obtained by rediscretization. -/
theorem convectionDiffusionMultigridHierarchy_step
    (F pre post : ∀ l, Module.End ℝ (Grid l))
    (transfer : ∀ l, Multigrid.TransferPair ℝ (Grid (l + 1)) (Grid l))
    (preSteps postSteps : ℕ → ℕ) (base : Module.End ℝ (Grid 0))
    (l : ℕ) (b x : Grid (l + 1)) :
    Multigrid.residualCorrection (F (l + 1))
        (convectionDiffusionMultigridHierarchy F pre post transfer preSteps postSteps base (l + 1))
        b x =
      Multigrid.twoGridStep (F (l + 1)) (transfer l)
        (convectionDiffusionMultigridHierarchy F pre post transfer preSteps postSteps base l)
        1 (pre (l + 1)) (post (l + 1)) (preSteps (l + 1)) (postSteps (l + 1)) b x :=
  Multigrid.residualCorrection_vCycleResponse_succ _ _ _ _ _ _ _ _ _ _ _

end Hierarchy

section TwoGrid

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Section 7.3.3 of [elman2014finite]. The coefficient iteration error is the
exact discrete solution less the current multigrid iterate. -/
def multigridIterationError (solution iterate : V) : V := solution - iterate

/-- **Equation (7.39)** of [elman2014finite]. With presmoothing and one
coarse correction, the error is the inverse-approximation defect applied
to the smoothed residual. The transfer and coarse response can be supplied
independently of the fine operator. -/
theorem convectionDiffusionTwoGridError (F Finv pre : Module.End ℝ V)
    (hF : Function.LeftInverse Finv F) (transfer : Multigrid.TransferPair ℝ V W)
    (solve : Module.End ℝ W) (k : ℕ) {b solution : V} (hsol : F solution = b)
    (x : V) :
    multigridIterationError solution (Multigrid.twoGridStep F transfer solve 1 pre 0 k 0 b x) =
      (Finv - transfer.coarseResponse solve 1)
        (F ((Multigrid.residualError F pre ^ k) (multigridIterationError solution x))) := by
  rw [multigridIterationError, Multigrid.twoGridStep_error F transfer solve 1 pre 0 k 0 hsol]
  simp only [pow_zero, one_mul, Module.End.mul_apply, Multigrid.residualError_apply,
    LinearMap.sub_apply, multigridIterationError]
  rw [hF _]

end TwoGrid

section CoefficientGrids

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Natural inclusion by $P$ and restriction by $P^T$ in Euclidean coefficients. -/
noncomputable def convectionDiffusionGridTransfer (P : Matrix n m ℝ) :
    Multigrid.TransferPair ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) :=
  ⟨Pᵀ.toEuclideanLin, P.toEuclideanLin⟩

/-- In coordinates the prolonged independent coarse solve is $P\overline F^{-1}P^T$. -/
theorem convectionDiffusionGridTransfer_coarseResponse (P : Matrix n m ℝ)
    (Fc : Matrix m m ℝ) (r : EuclideanSpace ℝ n) :
    (convectionDiffusionGridTransfer P).coarseResponse (Fc⁻¹).toEuclideanLin 1 r =
      (P * Fc⁻¹ * Pᵀ).toEuclideanLin r := by
  rw [Multigrid.TransferPair.coarseResponse_apply, one_smul]
  simp only [convectionDiffusionGridTransfer, toEuclideanLin_mul_apply]

/-- Equation (7.39) in coefficient matrices, with an independently supplied
coarse operator and a stationary presmoothing split. Invertible coarse and
smoothing matrices make their inverse actions exact solves at each step. -/
theorem convectionDiffusionTwoGridError_matrix (F M : Matrix n n ℝ)
    (Fc : Matrix m m ℝ) (P : Matrix n m ℝ) (hF : IsUnit F) (k : ℕ)
    {b solution : EuclideanSpace ℝ n} (hs : F.toEuclideanLin solution = b)
    (x : EuclideanSpace ℝ n) :
    multigridIterationError solution
      (Multigrid.twoGridStep F.toEuclideanLin (convectionDiffusionGridTransfer P)
        (Fc⁻¹).toEuclideanLin 1 (M⁻¹).toEuclideanLin 0 k 0 b x) =
    (F⁻¹ - P * Fc⁻¹ * Pᵀ).toEuclideanLin
      ((F * (1 - M⁻¹ * F) ^ k).toEuclideanLin (multigridIterationError solution x)) := by
  rw [convectionDiffusionTwoGridError F.toEuclideanLin (F⁻¹).toEuclideanLin
    (M⁻¹).toEuclideanLin (toEuclideanLin_nonsing_inv_mul_apply hF)
    (convectionDiffusionGridTransfer P) (Fc⁻¹).toEuclideanLin k hs]
  have hpre : Multigrid.residualError F.toEuclideanLin (M⁻¹).toEuclideanLin =
      (1 - M⁻¹ * F).toEuclideanLin := by
    ext1 y
    simp only [Multigrid.residualError_apply, map_sub, toEuclideanLin_one,
      LinearMap.sub_apply, LinearMap.id_apply, toEuclideanLin_mul_apply]
  rw [hpre, ← toEuclideanLin_pow, ← toEuclideanLin_mul_apply, LinearMap.sub_apply,
    convectionDiffusionGridTransfer_coarseResponse, map_sub, LinearMap.sub_apply]

end CoefficientGrids

section Rediscretization

variable {n m V : Type*} [Fintype n] [AddCommGroup V] [Module ℝ V]

/-- **Problem 7.8** of [elman2014finite]. A coarse basis expressed in a fine
basis by the columns of $P$ gives the Galerkin coarse matrix when assembled
with the same bilinear form. A change of streamline weights changes that form. -/
theorem galerkinCoarse_eq_rediscretization (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : n → V) (P : Matrix n m ℝ) :
    let ψ (i : m) := ∑ j, P j i • φ j
    (Matrix.of fun i j => a (ψ j) (ψ i)) =
      Pᵀ * (Matrix.of fun i j => a (φ j) (φ i)) * P := by
  intro ψ
  ext i j
  simp only [ψ, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Rediscretization

section Convergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Equation (7.40)** of [elman2014finite]. The smoother reduces the
fine operator applied to the error at rates `η` tending to zero.
The same rate function may be used across an entire mesh family. -/
def HasNonsymmetricSmoothingProperty (F pre : Module.End ℝ V) (η : ℕ → ℝ) : Prop :=
  Tendsto η atTop (nhds 0) ∧
    ∀ k y, ‖F ((Multigrid.residualError F pre ^ k) y)‖ ≤ η k * ‖y‖

/-- The approximation bound controls the difference between the inverse
of the fine operator and the prolonged coarse response in coefficient norm. -/
def HasNonsymmetricApproximationProperty (Finv coarse : Module.End ℝ V) (C : ℝ) : Prop :=
  ∀ y, ‖(Finv - coarse) y‖ ≤ C * ‖y‖

/-- The two-grid response propagates the error with norm at most $C\eta(k)$.
The sign condition on the approximation constant permits composition of the bounds. -/
theorem twoGrid_contraction_of_smoothing_approximation (F Finv pre coarse : Module.End ℝ V)
    (η : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hs : HasNonsymmetricSmoothingProperty F pre η)
    (ha : HasNonsymmetricApproximationProperty Finv coarse C)
    (k : ℕ) (e : V) :
    ‖(Finv - coarse) (F ((Multigrid.residualError F pre ^ k) e))‖ ≤ (C * η k) * ‖e‖ := by
  exact (ha _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs.2 k e) hC)

/-- When the smoothing rates and the approximation constant are common to all
levels, one fixed amount of presmoothing gives a common contraction factor. -/
theorem twoGrid_uniform_contraction_of_smoothing_approximation
    {H : Type*} {Level : H → Type*} [∀ h, NormedAddCommGroup (Level h)]
    [∀ h, NormedSpace ℝ (Level h)] (F Finv pre coarse : ∀ h, Module.End ℝ (Level h))
    (η : ℕ → ℝ) (hη : Tendsto η atTop (nhds 0)) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hs : ∀ h, HasNonsymmetricSmoothingProperty (F h) (pre h) η)
    (ha : ∀ h, HasNonsymmetricApproximationProperty (Finv h) (coarse h) C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ h (e : Level h),
      ‖(Finv h - coarse h) (F h ((Multigrid.residualError (F h) (pre h) ^ k) e))‖ ≤ ρ * ‖e‖ := by
  have hlim : Tendsto (fun k => C * η k) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hη
  have he := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hρ))
  obtain ⟨k₀, hk₀⟩ := he
  exact ⟨k₀, fun k hk h e =>
    (twoGrid_contraction_of_smoothing_approximation _ _ _ _ η hC (hs h) (ha h) k e).trans
      (mul_le_mul_of_nonneg_right (hk₀ k hk).le (norm_nonneg e))⟩

end Convergence

end ElmanSilvesterWathen.Chapter07
