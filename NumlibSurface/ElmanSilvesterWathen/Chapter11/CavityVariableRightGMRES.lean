/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityBoundaryLSCGMRES

/-! # Restarted weighted residual iteration with variable cavity block solves -/

namespace ElmanSilvesterWathen.Chapter11

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

section VariableRight

variable {i : Type*} [Fintype i] [DecidableEq i]

local notation "E" => EuclideanSpace ℝ i

/-- A common weighted residual rate for minimum-residual steps that
restart after one direction and use a possibly different right inverse
application at every step. -/
def BoussinesqVariableRightGMRESBound (K P : Matrix i i ℝ) (tol rate : ℝ) : Prop :=
  ∃ W : Matrix i i ℝ, IsUnit W ∧ IsUnit P ∧
    ∀ (Y : ℕ → Matrix i i ℝ) (b : E) (x : ℕ → E),
      (∀ n, ‖1 - W * (P * Y n) * W⁻¹‖ ≤ tol) →
      let residual (n : ℕ) := b - K.toEuclideanLin (x n)
      (∀ (n : ℕ) (t : ℝ),
        ‖W.toEuclideanLin (residual (n + 1))‖ ≤
          ‖W.toEuclideanLin (residual n -
            t • K.toEuclideanLin ((Y n).toEuclideanLin (residual n)))‖) →
      ∀ m, ‖W.toEuclideanLin (residual m)‖ ≤ rate ^ m * ‖W.toEuclideanLin (residual 0)‖

set_option maxHeartbeats 2900000 in
-- Compare each minimum-residual step with the same scalar relaxation in fixed coordinates.
/-- The exact relaxed residual contraction gives a weighted rate for
one-direction restarted minimum-residual steps with variable approximate
inverse applications and a common scaled defect tolerance. -/
theorem BoussinesqRelaxedRightContraction.variableRightGMRES
    {K P : Matrix i i ℝ} {ω q tol : ℝ} (h : BoussinesqRelaxedRightContraction K P ω q)
    (hq : q ≤ 1) : BoussinesqVariableRightGMRESBound K P tol (q + 2 * tol) := by
  obtain ⟨W, hW, hP, hn⟩ := h
  refine ⟨W, hW, hP, ?_⟩
  intro Y b x hY residual hmin m
  have hcancel (r : E) : (W⁻¹).toEuclideanLin (W.toEuclideanLin r) = r := by
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hW),
      toEuclideanLin_one_apply]
  let R (n : ℕ) := 1 - ω • boussinesqScaledRightMatrix K (Y n) W
  have hR (n : ℕ) : ‖R n‖ ≤ q + 2 * tol :=
    boussinesq_scaledRight_inexact_of_defect K P (Y n) W hP hW hq hn (hY n)
  have hrate : 0 ≤ q + 2 * tol := (norm_nonneg _).trans (hR 0)
  have hstep (n : ℕ) :
      ‖W.toEuclideanLin (residual (n + 1))‖ ≤
        (q + 2 * tol) * ‖W.toEuclideanLin (residual n)‖ := by
    let r := residual n
    have hcomp : (R n).toEuclideanLin (W.toEuclideanLin r) =
        W.toEuclideanLin (r - ω • K.toEuclideanLin ((Y n).toEuclideanLin r)) := by
      simp only [R, boussinesqScaledRightMatrix, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply, hcancel]
    exact (hmin n ω).trans (hcomp ▸
      (l2_opNorm_mulVec (R n) (W.toEuclideanLin r)).trans
        (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _)))
  induction m with
  | zero => simp
  | succ m ih =>
    refine (hstep m).trans ((mul_le_mul_of_nonneg_left ih hrate).trans_eq ?_)
    rw [pow_succ']
    ring

omit [DecidableEq i] in
private theorem exists_line_minimizer (r d : E) :
    ∃ a : ℝ, ∀ t : ℝ, ‖r - a • d‖ ≤ ‖r - t • d‖ := by
  by_cases hd : d = 0
  · exact ⟨0, fun t => by simp [hd]⟩
  let a := ⟪r, d⟫_ℝ / ‖d‖ ^ 2
  have hc : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  have horth : ⟪r - a • d, d⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hc, sub_self]
  refine ⟨a, fun t => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [show r - t • d = (r - a • d) + (a - t) • d by module, norm_add_sq_real,
    real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 4200000 in
-- Recursion picks an actual minimizing correction on each current residual line.
/-- From any initial iterate and admissible sequence of block applications,
the weighted one-direction restarted method has an actual sequence of
minimizers with the certified residual rate. -/
theorem BoussinesqVariableRightGMRESBound.exists_iterates
    {K P : Matrix i i ℝ} {tol rate : ℝ} (h : BoussinesqVariableRightGMRESBound K P tol rate) :
    ∃ W : Matrix i i ℝ, IsUnit W ∧ IsUnit P ∧
      ∀ (Y : ℕ → Matrix i i ℝ) (b x₀ : E),
        (∀ n, ‖1 - W * (P * Y n) * W⁻¹‖ ≤ tol) →
        ∃ x : ℕ → E, x 0 = x₀ ∧
          (∀ n, ∃ a : ℝ, x (n + 1) = x n +
            a • (Y n).toEuclideanLin (b - K.toEuclideanLin (x n))) ∧
          ∀ m, ‖W.toEuclideanLin (b - K.toEuclideanLin (x m))‖ ≤
            rate ^ m * ‖W.toEuclideanLin (b - K.toEuclideanLin x₀)‖ := by
  obtain ⟨W, hW, hP, hRate⟩ := h
  refine ⟨W, hW, hP, fun Y b x₀ hY => ?_⟩
  let residual (u : E) := b - K.toEuclideanLin u
  let direction (n : ℕ) (u : E) := (Y n).toEuclideanLin (residual u)
  let a (n : ℕ) (u : E) := (exists_line_minimizer (W.toEuclideanLin (residual u))
    (W.toEuclideanLin (K.toEuclideanLin (direction n u)))).choose
  let x (n : ℕ) : E := Nat.rec x₀ (fun n u => u + a n u • direction n u) n
  refine ⟨x, rfl, fun n => ⟨a n (x n), rfl⟩, fun m => ?_⟩
  have hmin (n : ℕ) (t : ℝ) :
      ‖W.toEuclideanLin (residual (x (n + 1)))‖ ≤ ‖W.toEuclideanLin
        (residual (x n) - t • K.toEuclideanLin (direction n (x n)))‖ := by
    have hx : residual (x (n + 1)) =
        residual (x n) - a n (x n) • K.toEuclideanLin (direction n (x n)) := by
      change b - K.toEuclideanLin (x n + a n (x n) • direction n (x n)) = _
      rw [map_add, map_smul]
      exact sub_add_eq_sub_sub _ _ _
    simp only [hx, map_sub, map_smul]
    exact (exists_line_minimizer (W.toEuclideanLin (residual (x n)))
      (W.toEuclideanLin (K.toEuclideanLin (direction n (x n))))).choose_spec t
  exact hRate Y b x hY hmin m

end VariableRight

open Chapter01 Chapter03 Chapter08 Chapter09 Chapter10 MeasureTheory SobolevMultiIndex
  TopologicalSpace

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local instance cavityVariableRightVertexDecidableEq {D : Opens V} {I : Type}
    (mesh : PoissonRectangleQ1Mesh D I) : DecidableEq mesh.Vertex := Classical.decEq _

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 4800000 in
-- Retain the same physical velocity, pressure and heat factors at every restart.
/-- The boundary-adjusted cavity LSC solver admits variable fixed-within-step
block applications with a mesh-uniform weighted residual rate when restarted
after every direction. The scaled defect tolerance is $1/(16κ)$ under the
same physical fine-mesh, wall-weight, bounded-wind and quadratic-step hypotheses. -/
theorem cavityQ2BoundaryLSC_boundedWind_variableRightGMRES
    {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nontrivial (I j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (I j))
    (R : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax σ ω : ℝ} (hνmax : 0 ≤ νmax) (hσ : 0 ≤ σ) (hω : 0 ≤ ω) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ h₀ > 0, ∀ j (heating : CavityHeating) (anchor : (N j).Vertex),
      (N j).meshSize ≤ h₀ →
      ∀ (D : BoussinesqStepData (rectangularCavity L H))
        (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH)),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (rectangularCavity L H : Set V)]
          fun x => W.field x i) →
      ‖W.toLp‖ ≤ ω →
      0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → κ * (ε⁻¹ - 1) ≤ 1 / 16 →
      BoussinesqVariableRightGMRESBound
        (cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D)
        (cavityQ2BoundaryLSCPreconditioner hL hH (N j) (R j) heating anchor D ε)
        ((1 / 16) * κ⁻¹) (1 - (1 / 8) * κ⁻¹) := by
  obtain ⟨κ, hκ, h₀, hh₀, hm⟩ :=
    cavityQ2BoundaryLSC_boundedWind_quadraticStep hL hH N R hshape hδ hquasi hνmax hσ hω
  refine ⟨κ, hκ, h₀, hh₀, ?_⟩
  intro j heating anchor hj D W hw hW hstep hhs hν hνmax' hα ε hε hε₁ hwall
  have h := hm j heating anchor hj D W hw hW hstep hhs hν hνmax' hα ε hε hε₁ hwall
  have hq : 1 - (1 / 4 : ℝ) * κ⁻¹ ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (inv_nonneg.mpr (zero_le_one.trans hκ)))
  have hrate : 1 - (1 / 4 : ℝ) * κ⁻¹ + 2 * ((1 / 16) * κ⁻¹) = 1 - (1 / 8) * κ⁻¹ := by ring
  exact hrate ▸ h.variableRightGMRES (tol := (1 / 16) * κ⁻¹) hq

end

end ElmanSilvesterWathen.Chapter11
