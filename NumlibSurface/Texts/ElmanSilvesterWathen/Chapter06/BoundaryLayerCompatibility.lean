/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Example612Coefficients

/-!
# Elman, Silvester and Wathen, Chapter 6: Reduced transport compatibility and layer locations

This module accompanies Chapter 6 of [elman2014finite]. Reduced transport data that can generate
outflow, characteristic, and interior layers in the convection-dominated model.
-/

open EuclideanSpace Set
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

/-- Reduced transport data that can generate outflow, characteristic,
and interior layers in the convection-dominated model. -/
structure ReducedTransportLayerSites (n : ℕ) where
  /-- Outflow points whose essential data disagree with the reduced trace. -/
  exponential : Set (FlowSpace n)
  /-- Tangential-wind points whose essential data disagree with the reduced trace. -/
  characteristic : Set (FlowSpace n)
  /-- Interior points reached by a streamline issued from a jump in the inflow data. -/
  interior : Set (FlowSpace n)

/-- The compatibility tests described in Examples 6.1.1–6.1.4.
The mismatch set refers to essential conditions. The jump set contains
the discontinuity points of the prescribed inflow data. -/
def boundaryLayerTypes {n : ℕ} (Ω Γ mismatch jumps : Set (FlowSpace n))
    (w normal : FlowSpace n → FlowSpace n) : ReducedTransportLayerSites n where
  exponential := (windBoundaryParts Γ w normal).outflow ∩ mismatch
  characteristic := (windBoundaryParts Γ w normal).characteristic ∩ mismatch
  interior := {x | ∃ (t : ℝ) (c : ℝ → FlowSpace n), 0 < t ∧ c 0 ∈ jumps ∧
    c 0 ∈ (windBoundaryParts Γ w normal).inflow ∧ IsStreamline w c (Icc 0 t) ∧
    MapsTo c (Ioc 0 t) Ω ∧ c t = x}

/-- Outflow and characteristic mismatches concern disjoint boundary parts. -/
theorem boundaryLayerTypes_exponential_disjoint_characteristic {n : ℕ}
    (Ω Γ mismatch jumps : Set (FlowSpace n)) (w normal : FlowSpace n → FlowSpace n) :
    Disjoint (boundaryLayerTypes Ω Γ mismatch jumps w normal).exponential
      (boundaryLayerTypes Ω Γ mismatch jumps w normal).characteristic := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hx.1.2.ne' hy.1.2

/-- The interior layer test returns only points of the open flow region. -/
theorem boundaryLayerTypes_interior_subset {n : ℕ} (Ω Γ mismatch jumps : Set (FlowSpace n))
    (w normal : FlowSpace n → FlowSpace n) :
    (boundaryLayerTypes Ω Γ mismatch jumps w normal).interior ⊆ Ω := by
  rintro x ⟨t, c, ht, _, _, _, hc, rfl⟩
  exact hc ⟨ht, le_rfl⟩

/-- In Example 6.1.2 the constant reduced solution satisfies the outflow
Neumann condition. Its mismatch on each side occurs at a tangential-wind point. -/
theorem example_6_1_2_characteristic_mismatch {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ⟪example_6_1_2_ifiss.wind (referenceSquareFacePoint .left y),
      referenceSquareFaceNormal .left⟫_ℝ = 0 ∧
    ⟪example_6_1_2_ifiss.wind (referenceSquareFacePoint .right y),
      referenceSquareFaceNormal .right⟫_ℝ = 0 ∧
    example_6_1_2_coefficients.left.eval y < 1 ∧
    example_6_1_2_coefficients.right.eval y < 1 ∧
    example_6_1_2_ifiss.boundary .top = .neumann (fun _ => 0) ∧
    ∀ t : ℝ, fderiv ℝ (fun _ : FlowSpace 2 => (1 : ℝ))
      (referenceSquareFacePoint .top t) (referenceSquareFaceNormal .top) = 0 := by
  have hw := example_6_1_2_side_winds example_6_1_2_coefficients y
  have hf := example_6_1_2_ifiss_boundary y
  have h₀ : 0 ≤ 1 - (1 + y) / 2 := by linarith only [hy.2]
  have h₁ : 1 - (1 + y) / 2 < 1 := by linarith only [hy.1]
  refine ⟨?_, ?_, ?_, ?_, rfl, fun t => ?_⟩
  · unfold example_6_1_2_ifiss
    rw [hw.1, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
    norm_num [referenceSquareFaceNormal]
  · unfold example_6_1_2_ifiss
    rw [hw.2, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
    norm_num [referenceSquareFaceNormal]
  · rw [hf.1]
    exact pow_lt_one₀ h₀ h₁ (by decide)
  · rw [hf.2]
    exact pow_lt_one₀ h₀ h₁ (by decide)
  · simp


end
end ElmanSilvesterWathen.Chapter06
