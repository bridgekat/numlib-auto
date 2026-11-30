/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Conforming.AffineNodalHomogeneous

/-!
# Sobolev realization of affine nodal assembly

The interpolant of arbitrary data has a unique Sobolev realization. The resulting linear map
includes the free-nodal assembly with homogeneous boundary values.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

namespace AffineNodalAssembly

variable {d : ℕ}
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
variable {Ω : Opens V[d]} {I S J : Type*} [Finite I] [Finite S] [Fintype J]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

private theorem exists_sobolevInterpolate (hd : 2 ≤ d) (p : ℝ≥0∞) (u : V[d] → ℝ) :
    ∃ w : SobolevEuclidean d 1 p Ω,
      fn w =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate u :=
  ((E.interpolate_memSobolev hd u p).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).exists_sobolevMultiIndex

/-- The Sobolev realization of the assembled interpolant with all nodal values. -/
def sobolevInterpolate (hd : 2 ≤ d) (p : ℝ≥0∞) : (V[d] → ℝ) →ₗ[ℝ] SobolevEuclidean d 1 p Ω where
  toFun u := (E.exists_sobolevInterpolate hd p u).choose
  map_add' u v := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    have hu := (E.exists_sobolevInterpolate hd p u).choose_spec
    have hv := (E.exists_sobolevInterpolate hd p v).choose_spec
    refine ((E.exists_sobolevInterpolate hd p (u + v)).choose_spec.trans ?_).trans
      ((fn_add _ _).trans (hu.add hv)).symm
    rw [map_add]
  map_smul' c u := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    have hu := (E.exists_sobolevInterpolate hd p u).choose_spec
    refine ((E.exists_sobolevInterpolate hd p (c • u)).choose_spec.trans ?_).trans
      ((fn_smul _ _).trans (hu.const_smul c)).symm
    rw [map_smul]

/-- The Sobolev interpolant is represented by the physical interpolant. -/
theorem fn_sobolevInterpolate (hd : 2 ≤ d) (p : ℝ≥0∞) (u : V[d] → ℝ) :
    fn (E.sobolevInterpolate hd p u) =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate u :=
  (E.exists_sobolevInterpolate hd p u).choose_spec

/-- Data agreeing at the physical nodes have the same Sobolev interpolant. -/
theorem sobolevInterpolate_eq_of_node_eq (hd : 2 ≤ d) (p : ℝ≥0∞)
    {u v : V[d] → ℝ} (h : EqOn u v E.nodes) :
    E.sobolevInterpolate hd p u = E.sobolevInterpolate hd p v := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (E.fn_sobolevInterpolate hd p u).trans
    ((E.interpolate_eq_of_node_eq h).symm ▸ (E.fn_sobolevInterpolate hd p v).symm)

/-- Sobolev interpolation preserves exactly the physical nodal data. -/
theorem sobolevInterpolate_eq_iff_eqOn_nodes (hd : 2 ≤ d) (p : ℝ≥0∞) (u v : V[d] → ℝ) :
    E.sobolevInterpolate hd p u = E.sobolevInterpolate hd p v ↔ EqOn u v E.nodes := by
  refine ⟨fun h => ?_, E.sobolevInterpolate_eq_of_node_eq hd p⟩
  have hae := (E.fn_sobolevInterpolate hd p u).symm.trans (h.symm ▸ E.fn_sobolevInterpolate hd p v)
  have heq := (E.interpolate_continuousOn u).eqOn_closure_of_ae_eq Ω.isOpen
    (E.interpolate_continuousOn v) hae
  intro x hx
  have hcl : x ∈ closure (Ω : Set V[d]) := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact closure_mono (P.cell_le i) (E.node_mem i j)
  rw [← E.interpolate_node_value u hx, ← E.interpolate_node_value v hx]
  exact heq hcl

/-- The interpolant of free nodal data is the ambient Sobolev representative of
the homogeneous assembly. -/
theorem sobolevInterpolate_freeData (hd : 2 ≤ d) (a : E.freeNodes → ℝ) :
    E.sobolevInterpolate hd 2 (E.freeData a) = (E.freeExpansion hd a).val := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (E.fn_sobolevInterpolate hd 2 _).trans (E.freeExpansion_ae_eq hd a).symm

/-- The ambient Sobolev realization of the nodal space is finite dimensional. -/
theorem finiteDimensional_range_sobolevInterpolate (hd : 2 ≤ d) (p : ℝ≥0∞) :
    FiniteDimensional ℝ (LinearMap.range (E.sobolevInterpolate hd p)) := by
  let _ : Fintype E.nodes := (Set.finite_range fun ij : I × J => E.node ij.1 ij.2).fintype
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range ((E.sobolevInterpolate hd p).comp E.nodeData))
  rintro w ⟨a, rfl⟩
  refine ⟨fun x => a x, ?_⟩
  exact E.sobolevInterpolate_eq_of_node_eq hd p (fun x hx => E.nodeData_at _ ⟨x, hx⟩)

end AffineNodalAssembly
