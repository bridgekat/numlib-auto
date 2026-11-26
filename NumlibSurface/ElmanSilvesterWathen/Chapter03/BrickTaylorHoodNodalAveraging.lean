/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodIntegratedTrace

/-! # The homogeneous brick Q₂ interpolant from incident-cell means -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" U "]" => SobolevEuclidean 3 1 2 U

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

local notation "H₀" => SobolevEuclideanZero 3 1 2 Ω
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily
local notation "K[" i "]" => M.partition.cell i
local notation "m[" i "]" => volume.restrict (M.partition.cell i : Set V)
local notation "B" => (Fin 3 → Fin 3)

/-- Pick one actual fine-brick incidence of each free physical Q₂ node. -/
def stokesBrickQ2NodeIncidence (z : (E₂).freeNodes) : I × B :=
  (show ∃ w : I × B, (E₂).node w.1 w.2 = z.val from z.property.1).choose

/-- The chosen actual cell and slot reproduce the physical node. -/
theorem stokesBrickQ2NodeIncidence_node (z : (E₂).freeNodes) :
    (E₂).node (stokesBrickQ2NodeIncidence M z).1 (stokesBrickQ2NodeIncidence M z).2 = z.val :=
  (show ∃ w : I × B, (E₂).node w.1 w.2 = z.val from z.property.1).choose_spec

/-- A free nodal coefficient is the physical mean on its chosen incident cell. -/
def stokesBrickQ2NodeMeanL (z : (E₂).freeNodes) : H[Ω] →L[ℝ] ℝ :=
  stokesBrickGlobalCellMeanL M (stokesBrickQ2NodeIncidence M z).1

variable [Finite I]

/-- The scalar homogeneous averaging interpolant in the assembled brick Q₂ space. -/
def stokesBrickQ2ScalarAveragingL : H[Ω] →L[ℝ] H₀ := by
  classical
  let _ := Fintype.ofFinite (E₂).freeNodes
  exact ∑ z : (E₂).freeNodes,
    (stokesBrickQ2NodeMeanL M z).smulRight (stokesBrickTaylorHoodScalarHat M z)

/-- The actual cell means are the coefficients of the physical free expansion. -/
theorem stokesBrickQ2ScalarAveragingL_apply (u : H[Ω]) :
    stokesBrickQ2ScalarAveragingL M u =
      (E₂).freeExpansion (by decide) (fun z => stokesBrickQ2NodeMeanL M z u) := by
  classical
  let _ := Fintype.ofFinite (E₂).freeNodes
  rw [stokesBrickQ2ScalarAveragingL, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, stokesBrickTaylorHoodScalarHat,
    ← map_smul, ← map_sum]
  congr 1
  funext z
  simp [Pi.single_apply]

private def averagingComponentL (k : Fin 3) : U₀ →L[ℝ] H₀ :=
  (stokesBrickQ2ScalarAveragingL M).comp
    ((PiLp.proj 2 (fun _ : Fin 3 => H[Ω]) k).comp (stokesZeroBoundaryVelocity Ω).subtypeL)

private def averagingVectorL : U₀ →L[ℝ] StokesVelocity Ω :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => H[Ω])).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun k => (H₀).subtypeL.comp (averagingComponentL M k))

/-- Componentwise incident-cell averaging into the actual no-slip Q₂ velocity space. -/
def stokesBrickQ2VelocityAveragingL : U₀ →L[ℝ] X :=
  (averagingVectorL M).codRestrict X fun u => by
    rw [stokesBrickTaylorHoodVelocity, Submodule.mem_iInf]
    intro k
    change (stokesBrickQ2ScalarAveragingL M (u.val k)).val ∈
      ((E₂).space (by decide)).map (H₀).subtype
    refine ⟨stokesBrickQ2ScalarAveragingL M (u.val k), ?_, rfl⟩
    rw [stokesBrickQ2ScalarAveragingL_apply]
    exact ⟨_, rfl⟩

/-- The vector map averages each scalar component with the same cell choices. -/
theorem stokesBrickQ2VelocityAveragingL_component (u : U₀) (k : Fin 3) :
    (stokesBrickQ2VelocityAveragingL M u).val k =
      (stokesBrickQ2ScalarAveragingL M (u.val k)).val := rfl

omit [Finite I] in
/-- The local Q₂ coefficient uses its global free value or the homogeneous zero. -/
def stokesBrickQ2AveragingCoefficient (i : I) (u : H[Ω]) (b : B) : ℝ :=
  (E₂).freeData (fun z => stokesBrickQ2NodeMeanL M z u) ((E₂).node i b)

omit [Finite I] in
/-- On a free node the local coefficient is its actual selected incident mean. -/
theorem stokesBrickQ2AveragingCoefficient_free (i : I) (u : H[Ω]) (b : B)
    (hb : (E₂).node i b ∈ (E₂).freeNodes) :
    stokesBrickQ2AveragingCoefficient M i u b =
      stokesBrickQ2NodeMeanL M ⟨(E₂).node i b, hb⟩ u :=
  (E₂).freeData_at _ ⟨_, hb⟩

omit [Finite I] in
/-- Each essential boundary node has zero coefficient. -/
theorem stokesBrickQ2AveragingCoefficient_boundary (i : I) (u : H[Ω]) (b : B)
    (hb : (E₂).node i b ∈ frontier (Ω : Set V)) :
    stokesBrickQ2AveragingCoefficient M i u b = 0 :=
  (E₂).freeData_eqOn_zero _ (fun hp => hp.2 hb)

namespace StokesBrickCartesianCell

variable {M} {i : I} (C : StokesBrickCartesianCell M i)

/-- The physical Q₂ polynomial of prescribed local coefficients. -/
def nodalPolynomial (c : B → ℝ) (x : V) : ℝ :=
  ∑ b, c b * stokesUnitBrickQ2Shape b (stokesBrickUnitCoordinates C.lower C.width x)

omit [Finite I] in
/-- The scaled tensor polynomial is smooth on the ambient space. -/
theorem nodalPolynomial_contDiff (c : B → ℝ) : ContDiff ℝ 1 (C.nodalPolynomial c) :=
  ContDiff.sum fun b _ => contDiff_const.mul (stokesBrickScaledQ2Shape_contDiff _ _ b)

/-- Tensor Q₂ nodal shapes sum to one. -/
theorem stokesUnitBrickQ2Shape_sum (x : V) : (∑ b : B, stokesUnitBrickQ2Shape b x) = 1 := by
  classical
  unfold stokesUnitBrickQ2Shape
  rw [← Fintype.prod_sum (fun (k : Fin 3) (b : Fin 3) =>
    (stokesUnitP2Polynomial b).eval (x k))]
  have h (k : Fin 3) : (∑ b, (stokesUnitP2Polynomial b).eval (x k)) = 1 := by
    norm_num [Fin.sum_univ_three, stokesUnitP2Polynomial, Polynomial.eval_pow]
    ring
  simp only [h, Finset.prod_const_one]

omit [Finite I] in
/-- Centering the coefficients subtracts exactly a constant from the polynomial. -/
theorem nodalPolynomial_sub_const (c : B → ℝ) (s : ℝ) (x : V) :
    C.nodalPolynomial (fun b => c b - s) x = C.nodalPolynomial c x - s := by
  simp only [nodalPolynomial, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    stokesUnitBrickQ2Shape_sum, mul_one]

/-- The averaged scalar field restricts to the actual scaled tensor polynomial. -/
theorem scalarAveraging_ae_eq (u : H[Ω]) :
    fn (stokesBrickQ2ScalarAveragingL M u).val =ᵐ[m[i]]
      C.nodalPolynomial (stokesBrickQ2AveragingCoefficient M i u) := by
  rw [stokesBrickQ2ScalarAveragingL_apply]
  let c : (E₂).freeNodes → ℝ := fun z => stokesBrickQ2NodeMeanL M z u
  have he : fn ((E₂).freeExpansion (by decide) c).val =ᵐ[m[i]]
      (E₂).interpolate ((E₂).freeData c) :=
    ae_mono (Measure.restrict_mono (M.partition.cell_le i) le_rfl)
      ((E₂).freeExpansion_ae_eq (by decide) c)
  refine he.trans ?_
  filter_upwards [ae_restrict_mem (K[i]).isOpen.measurableSet] with x hx
  rw [(E₂).interpolate_eqOn _ i (subset_closure hx), nodalInterp_apply]
  unfold nodalPolynomial
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, stokesBrickQ2Shape_eq_normalized_of_coords M i b _ _ x (C.coords_eq x hx)]
  exact mul_comm _ _

/-- The local polynomial describes each component of the actual homogeneous velocity map. -/
theorem velocityAveraging_ae_eq (u : U₀) (k : Fin 3) :
    fn ((stokesBrickQ2VelocityAveragingL M u).val k) =ᵐ[m[i]]
      C.nodalPolynomial (stokesBrickQ2AveragingCoefficient M i (u.val k)) := by
  rw [stokesBrickQ2VelocityAveragingL_component]
  exact C.scalarAveraging_ae_eq _

end StokesBrickCartesianCell
end
end ElmanSilvesterWathen.Chapter03
