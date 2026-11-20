/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03

/-!
# The essential Stokes nodal lift

The essential basis coefficients carry the boundary data. Their
traces give the essential trace of the lifted discrete velocity.
-/

open MeasureTheory Module TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {I : Type*} [Fintype I] [DecidableEq I]
  {X : Submodule ℝ (StokesVelocity Ω)}

/-- **Equations (3.29)–(3.30)** of [elman2014finite]. The nodal
essential lift assigns the given velocity coefficients on the
essential nodes and zero coefficients at the remaining nodes. -/
def stokesNodalEssentialLift (φ : Basis I ℝ X) (D : Finset I) (g : I → ℝ) : X :=
  φ.equivFun.symm fun i => if i ∈ D then g i else 0

/-- The coefficients of the nodal essential lift are the prescribed
ones on essential nodes and vanish at all other nodes. -/
theorem stokesNodalEssentialLift_coeff (φ : Basis I ℝ X) (D : Finset I) (g : I → ℝ) (i : I) :
    φ.equivFun (stokesNodalEssentialLift φ D g) i = if i ∈ D then g i else 0 := by
  exact congrFun (φ.equivFun.apply_symm_apply _) i

/-- The essential trace of the lifted velocity is the boundary
interpolant obtained by tracing the essential nodal basis functions. -/
theorem stokesNodalEssentialLift_trace (φ : Basis I ℝ X) (D : Finset I) (g : I → ℝ)
    {σ : Measure (FlowSpace n)} (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ) :
    traceD (stokesNodalEssentialLift φ D g : StokesVelocity Ω) =
      ∑ i ∈ D, g i • traceD (φ i) := by
  have h (a : I → ℝ) : (φ.equivFun.symm a : StokesVelocity Ω) =
      ∑ i, a i • (φ i : StokesVelocity Ω) := by
    change X.subtype (φ.equivFun.symm a) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  rw [stokesNodalEssentialLift, h, map_sum]
  calc
    _ = ∑ i, if i ∈ D then g i • traceD (φ i) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      split_ifs <;> simp
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

/-- When free nodal shapes have homogeneous essential trace, the
lift and the full nodal interpolant have the same essential trace. -/
theorem stokesNodalEssentialLift_trace_eq_full_interpolant (φ : Basis I ℝ X) (D : Finset I)
    (g : I → ℝ) {σ : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    (hfree : ∀ i ∉ D, traceD (φ i) = 0) :
    traceD (stokesNodalEssentialLift φ D g : StokesVelocity Ω) =
      traceD (φ.equivFun.symm g) := by
  rw [stokesNodalEssentialLift_trace]
  have h : (φ.equivFun.symm g : StokesVelocity Ω) = ∑ i, g i • (φ i : StokesVelocity Ω) := by
    change X.subtype (φ.equivFun.symm g) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  rw [h, map_sum]
  simp only [map_smul]
  apply Finset.sum_subset (Finset.subset_univ D)
  intro i _ hi
  rw [hfree i hi, smul_zero]

end
end ElmanSilvesterWathen.Chapter03
