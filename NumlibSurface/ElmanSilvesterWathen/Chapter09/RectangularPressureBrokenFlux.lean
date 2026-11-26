/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureBrokenGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureNumericalFlux

/-! # Conservative physical face flux for broken affine pressure rows

The interior flux uses the two oriented Robin traces and a diffusive pressure
jump. Its face moment pairs with the jump of the physical test trace.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter06 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" T "]" => stokesRectangleCellBoundaryData T
local notation "tr[" T "]" => stokesRectangleCellTraceFamily T

variable {D : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)

local notation "Interior" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

private abbrev BrokenH (k : ℕ) :=
  (i : I) → SobolevEuclidean 2 k 2 (M.cells i).cell

private def testTrace (v : BrokenH M 1) (e : I × Fin 4) : V → ℝ :=
  (tr[M.cells e.1]).traceL 2 ENNReal.ofNat_ne_top (v e.1)

private def pressureTrace (p : BrokenH M 2) (e : I × Fin 4) : V → ℝ :=
  (tr[M.cells e.1]).traceL 2 ENNReal.ofNat_ne_top (poissonH2ToH1 (p e.1))

private def rawFlux (ν : ℝ) (W : I → V → V) (p : BrokenH M 2) (e : I × Fin 4) : V → ℝ :=
  pcdPressureRobinFlux (tr[M.cells e.1]) ν (W e.1) (p e.1)

set_option maxHeartbeats 900000 in
-- Compare one of the Fin 4 physical side measures against their sum.
private theorem side_le_boundary (e : I × Fin 4) :
    λ[e] ≤ (B[M.cells e.1]).σ := by
  rw [stokesRectangleCellBoundaryData_measure_eq_sum_sides]
  exact Finset.single_le_sum (f := fun a : Fin 4 => edgeMeasure
    ((M.cells e.1).vertex (PoissonRectangle.edgeStart a))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd a)))
    (fun a _ => Measure.zero_le _) (Finset.mem_univ e.2)

private theorem opposite_measure (e : Interior) : λ[(opp e).val] = λ[e.val] := by
  have h := (poissonRectanglePartner_endpoints M R e.val e.property).1
  change poissonRectangleSideEndpoints M (opp e).val = poissonRectangleSideEndpoints M e.val at h
  let q := poissonRectangleSideEndpoints M (opp e).val
  let t := poissonRectangleSideEndpoints M e.val
  change edgeMeasure q.1 q.2 = edgeMeasure t.1 t.2
  rw [show q = t from h]

private theorem opposite_involutive (e : Interior) : opp (opp e) = e :=
  (opp).apply_symm_apply e

private theorem opposite_length (e : Interior) :
    poissonRectangleSideLength (M.cells (opp e).val.1) (opp e).val.2 =
      poissonRectangleSideLength (M.cells e.val.1) e.val.2 :=
  stokesRectSideLength_partner M R e.val e.property

/-- A consistent conservative pressure flux with an additional diffusive pressure
jump using the physical center distance. -/
def pcdRectangleBrokenInteriorFlux (ν : ℝ) (W : I → V → V)
    (p : BrokenH M 2) (e : Interior) (x : V) : ℝ :=
  (rawFlux M ν W p e.val x - rawFlux M ν W p (opp e).val x) / 2 +
    (ν * pcdRectanglePressureTransmissibility M R e /
      poissonRectangleSideLength (M.cells e.val.1) e.val.2) *
      (pressureTrace M p e.val x - pressureTrace M p (opp e).val x)

/-- The same physical face has opposite pressure flux with the two orientations. -/
theorem pcdRectangleBrokenInteriorFlux_opposite (ν : ℝ) (W : I → V → V)
    (p : BrokenH M 2) (e : Interior) (x : V) :
    pcdRectangleBrokenInteriorFlux M R ν W p (opp e) x =
      -pcdRectangleBrokenInteriorFlux M R ν W p e x := by
  unfold pcdRectangleBrokenInteriorFlux
  rw [opposite_involutive M R e, pcdRectanglePressureTransmissibility_opposite,
    opposite_length M R e]
  ring

/-- The chosen shared flux belongs to L² on its physical face for piecewise regular winds. -/
theorem pcdRectangleBrokenInteriorFlux_memLp (ν : ℝ) (W : I → V → V)
    (hW : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (p : BrokenH M 2) (e : Interior) :
    MemLp (pcdRectangleBrokenInteriorFlux M R ν W p e) 2 λ[e.val] := by
  have hd (a : I × Fin 4) : MemLp (rawFlux M ν W p a) 2 λ[a] :=
    (memLp_pcdPressureRobinFlux (tr[M.cells a.1]) ν (hW a.1) (p a.1)).mono_measure
      (side_le_boundary M a)
  have ht (a : I × Fin 4) : MemLp (pressureTrace M p a) 2 λ[a] :=
    (Lp.memLp _).mono_measure (side_le_boundary M a)
  have hd' := hd (opp e).val
  have ht' := ht (opp e).val
  rw [opposite_measure M R e] at hd' ht'
  have h := (((hd e.val).sub hd').const_mul (2 : ℝ)⁻¹).add
    (((ht e.val).sub ht').const_mul (ν * pcdRectanglePressureTransmissibility M R e /
      poissonRectangleSideLength (M.cells e.val.1) e.val.2))
  refine (memLp_congr_ae (.of_forall fun x => ?_)).mp h
  simp only [Pi.add_apply, Pi.sub_apply, pcdRectangleBrokenInteriorFlux]
  ring

/-- The numerical face flux tested on one side of an interior incidence. -/
def pcdRectangleBrokenInteriorMoment (ν : ℝ) (W : I → V → V)
    (p : BrokenH M 2) (v : BrokenH M 1) (e : Interior) : ℝ :=
  ∫ x, pcdRectangleBrokenInteriorFlux M R ν W p e x * testTrace M v e.val x ∂λ[e.val]

set_option maxHeartbeats 1200000 in
-- Both trace moments use the same physical arclength after reorienting one incidence.
/-- The paired moments yield the shared flux against the actual broken test jump. -/
theorem pcdRectangleBrokenInteriorMoment_pair (ν : ℝ) (W : I → V → V)
    (hW : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (p : BrokenH M 2) (v : BrokenH M 1) (e : Interior) :
    pcdRectangleBrokenInteriorMoment M R ν W p v e +
      pcdRectangleBrokenInteriorMoment M R ν W p v (opp e) =
      ∫ x, pcdRectangleBrokenInteriorFlux M R ν W p e x *
        (testTrace M v e.val x - testTrace M v (opp e).val x) ∂λ[e.val] := by
  have ht (a : I × Fin 4) : MemLp (testTrace M v a) 2 λ[a] :=
    (Lp.memLp _).mono_measure (side_le_boundary M a)
  have hf := pcdRectangleBrokenInteriorFlux_memLp M R ν W hW p e
  have ht' := ht (opp e).val
  rw [opposite_measure M R e] at ht'
  unfold pcdRectangleBrokenInteriorMoment
  rw [opposite_measure M R e]
  simp only [pcdRectangleBrokenInteriorFlux_opposite, neg_mul, integral_neg, ← sub_eq_add_neg,
    mul_sub]
  have hleft : Integrable (fun x => pcdRectangleBrokenInteriorFlux M R ν W p e x *
      testTrace M v e.val x) λ[e.val] := hf.integrable_mul (ht e.val)
  have hright : Integrable (fun x => pcdRectangleBrokenInteriorFlux M R ν W p e x *
      testTrace M v (opp e).val x) λ[e.val] := hf.integrable_mul ht'
  exact (integral_sub hleft hright).symm

local instance brokenRowBoundaryDecidable (e : I × Fin 4) :
    Decidable (poissonRectangleIsBoundarySide M R e) := Classical.propDecidable _

/-- A broken pressure row uses the conservative weak form on the cell,
the prescribed exterior Robin test moments and the shared interior moments. -/
def pcdRectangleBrokenPressureRow (ν : ℝ) (W : I → V → V)
    (hW₀ : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (p : BrokenH M 2) (v : BrokenH M 1) (r : (I × Fin 4) → ℝ) (i : I) : ℝ :=
  pcdPressureConservativeForm (M.cells i).cell ν (closureWindLp (B[M.cells i]) (hW₀ i))
    (poissonH2ToH1 (p i)) (v i) +
      ∑ a : Fin 4, if hi : poissonRectangleIsBoundarySide M R (i, a) then r (i, a) else
        pcdRectangleBrokenInteriorMoment M R ν W p v ⟨(i, a), hi⟩

set_option maxHeartbeats 1250000 in
-- Each local test uses its own trace, including in the dependent interior branch.
/-- The assembled row is exactly the volume differential expression with
each raw physical side moment replaced by its prescribed or shared value. -/
theorem pcdDiscontinuousBoundaryFlux (ν : ℝ) (W : I → V → V)
    (hW₀ : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (hW : ∀ i, ContDiffOnClosure ℝ 1 (W i) ((M.cells i).cell : Set V))
    (p : BrokenH M 2) (v : BrokenH M 1) (r : (I × Fin 4) → ℝ) (i : I) :
    pcdRectangleBrokenPressureRow M R ν W hW₀ p v r i =
      pcdRectanglePressureVolumePairing (M.cells i) ν (hW₀ i) (p i) (v i) +
        ∑ a : Fin 4,
          ((if hi : poissonRectangleIsBoundarySide M R (i, a) then r (i, a) else
            pcdRectangleBrokenInteriorMoment M R ν W p v ⟨(i, a), hi⟩) -
          pcdRectanglePressureSideRobinPairing (M.cells i) ν (W i) (p i) (v i) a) := by
  rw [Finset.sum_sub_distrib, ← pcdRectanglePressure_conservativeGreen_bySides
    (M.cells i) ν (hW₀ i) (hW i) (p i) (v i)]
  unfold pcdRectangleBrokenPressureRow
  ring

/-- The three physical affine pressure coefficients give a broken Sobolev pressure. -/
def pcdRectangleAffinePressureLift (p : I × Fin 3 → ℝ) : BrokenH M 2 :=
  fun i => ∑ b : Fin 3, p (i, b) • pcdRectangleAffinePressureTest (M.cells i) b

/-- The three conservative pressure rows on each cell use the actual
constant and two centered physical affine tests. All exterior moments vanish
for the homogeneous Robin prescription. -/
def pcdRectangleAffinePressureRows (ν : ℝ) (W : I → V → V)
    (hW₀ : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (p : I × Fin 3 → ℝ) (e : I × Fin 3) : ℝ :=
  pcdRectangleBrokenPressureRow M R ν W hW₀ (pcdRectangleAffinePressureLift M p)
    (fun i => poissonH2ToH1 (pcdRectangleAffinePressureTest (M.cells i) e.2)) 0 e.1

end

end ElmanSilvesterWathen.Chapter09
