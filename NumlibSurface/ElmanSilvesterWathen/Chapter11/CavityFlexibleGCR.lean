/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Krylov.FlexibleGCR
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityVariableRightGMRES

/-! # Full-memory weighted flexible GCR for the cavity system -/

namespace ElmanSilvesterWathen.Chapter11

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {i : Type*} [Fintype i] [DecidableEq i]

local notation "E" => EuclideanSpace ℝ i

/-- Existence, convergence and finite termination of weighted flexible GCR
for every sequence of approximate inverse applications satisfying the
common scaled defect bound. All previous directions remain in the
trial spaces. -/
def BoussinesqFlexibleGCRBound (K P : Matrix i i ℝ) (tol rate : ℝ) : Prop :=
  ∃ W : Matrix i i ℝ, IsUnit W ∧ IsUnit P ∧
    ∀ (Y : ℕ → Matrix i i ℝ) (b x₀ : E),
      (∀ n, ‖1 - W * (P * Y n) * W⁻¹‖ ≤ tol) →
      let A := W.toEuclideanLin.comp K.toEuclideanLin
      let f := W.toEuclideanLin b
      let Z (n : ℕ) (r : E) := (Y n).toEuclideanLin ((W⁻¹).toEuclideanLin r)
      ∃ S x, Krylov.IsFlexibleGCR A f x₀ Z S x ∧
        (∀ m, ‖W.toEuclideanLin (b - K.toEuclideanLin (x m))‖ ≤
          rate ^ m * ‖W.toEuclideanLin (b - K.toEuclideanLin x₀)‖) ∧
        K.toEuclideanLin (x (Fintype.card i)) = b

set_option maxHeartbeats 4200000 in
-- Apply the line comparison on every suffix of the full-memory iteration.
/-- The weighted line comparison gives the same bound for full-memory
flexible GCR and yields the exact physical solution by the dimension. -/
theorem BoussinesqVariableRightGMRESBound.flexibleGCR
    {K P : Matrix i i ℝ} {tol rate : ℝ} (h : BoussinesqVariableRightGMRESBound K P tol rate)
    (hrate : rate < 1) : BoussinesqFlexibleGCRBound K P tol rate := by
  obtain ⟨W, hW, hP, hRate⟩ := h
  refine ⟨W, hW, hP, fun Y b x₀ hY => ?_⟩
  let A := W.toEuclideanLin.comp K.toEuclideanLin
  let f := W.toEuclideanLin b
  let Z (n : ℕ) (r : E) := (Y n).toEuclideanLin ((W⁻¹).toEuclideanLin r)
  obtain ⟨S, x, hx⟩ := Krylov.exists_isFlexibleGCR A f x₀ Z
  have hcancel (r : E) : (W⁻¹).toEuclideanLin (W.toEuclideanLin r) = r := by
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hW),
      toEuclideanLin_one_apply]
  let r (u : E) := b - K.toEuclideanLin u
  have hres (u : E) : f - A u = W.toEuclideanLin (r u) := by
    simp only [f, A, r, LinearMap.comp_apply, map_sub]
  have hmin (n : ℕ) (a : ℝ) :
      ‖W.toEuclideanLin (r (x (n + 1)))‖ ≤ ‖W.toEuclideanLin
        (r (x n) - a • K.toEuclideanLin ((Y n).toEuclideanLin (r (x n))))‖ := by
    have hs := hx.residual_succ_le n a
    rw [hres (x (n + 1)), hres (x n)] at hs
    simp only [Z, hcancel, A, LinearMap.comp_apply] at hs
    simpa only [map_sub, map_smul] using hs
  have hbound (n m : ℕ) : ‖W.toEuclideanLin (r (x (n + m)))‖ ≤
      rate ^ m * ‖W.toEuclideanLin (r (x n))‖ := by
    have hs := hRate (fun k => Y (n + k)) b (fun k => x (n + k)) (fun k => hY (n + k))
      (fun k a => by simpa only [Nat.add_assoc] using hmin (n + k) a) m
    simpa only [Nat.add_zero] using hs
  refine ⟨S, x, hx, fun m => ?_, ?_⟩
  · simpa only [Nat.zero_add, hx.initial_eq] using hbound 0 m
  · have heq := hx.apply_eq_at_finrank (fun n hn => by
      rw [hres (x n)] at hn
      rw [hres (x (n + 1)), hres (x n)]
      have hle : ‖W.toEuclideanLin (r (x (n + 1)))‖ ≤
          rate * ‖W.toEuclideanLin (r (x n))‖ := by
        simpa only [pow_one] using hbound n 1
      exact hle.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hrate))
    have hsol : W.toEuclideanLin (K.toEuclideanLin (x (Fintype.card i))) =
        W.toEuclideanLin b := by simpa only [finrank_euclideanSpace, A, f, LinearMap.comp_apply]
          using heq
    exact (hcancel _).symm.trans ((congrArg (W⁻¹).toEuclideanLin hsol).trans (hcancel _))

open Chapter01 Chapter03 Chapter08 Chapter09 Chapter10 MeasureTheory SobolevMultiIndex
  TopologicalSpace

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local instance cavityFlexibleGCRVertexDecidableEq {D : Opens V} {I : Type}
    (mesh : PoissonRectangleQ1Mesh D I) : DecidableEq mesh.Vertex := Classical.decEq _

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 4700000 in
-- The fitted physical coefficient types share the exact same nodal index instances.
/-- On sufficiently fine fitted cavity meshes, the physical
boundary-adjusted LSC system admits the same common residual rate with
full-memory flexible GCR under the scaled defect tolerance
$1/(16κ)$. Exact arithmetic attains the physical solution by the
number of unknowns. -/
theorem cavityQ2BoundaryLSC_boundedWind_flexibleGCR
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
      BoussinesqFlexibleGCRBound
        (cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D)
        (cavityQ2BoundaryLSCPreconditioner hL hH (N j) (R j) heating anchor D ε)
        ((1 / 16) * κ⁻¹) (1 - (1 / 8) * κ⁻¹) := by
  obtain ⟨κ, hκ, h₀, hh₀, hm⟩ :=
    cavityQ2BoundaryLSC_boundedWind_variableRightGMRES hL hH N R hshape hδ hquasi hνmax hσ hω
  refine ⟨κ, hκ, h₀, hh₀, ?_⟩
  intro j heating anchor hj D W hw hW hstep hhs hν hνmax' hα ε hε hε₁ hwall
  exact (hm j heating anchor hj D W hw hW hstep hhs hν hνmax' hα ε hε hε₁ hwall).flexibleGCR
    (sub_lt_self _ (mul_pos (by norm_num) (inv_pos.mpr (zero_lt_one.trans_le hκ))))

end

end ElmanSilvesterWathen.Chapter11
