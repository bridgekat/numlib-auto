/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Deriv
import Numlib.Analysis.Variational.Inequality.Gap.Regularized
import Numlib.Analysis.Variational.Inequality.Tangent
import Numlib.Optimization.Constrained.Abadie

/-!
# Linearized VI gap function
-/

open Set Constrained

namespace LinearizedGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {g : ι → E → ℝ} {A : E →ₗ[ℝ] E} {F : E → E} {x : E}

/-- The halfspace approximation using constraint values and derivatives at the input. -/
def linearizedFeasible (g : ι → E → ℝ) (x : E) : Set E :=
  {y | ∀ i, g i x + fderiv ℝ (g i) x (y - x) ≤ 0}

/-- The regularized gap with the feasible set replaced by its affine linearization. -/
noncomputable def value (g : ι → E → ℝ) (A : E →ₗ[ℝ] E) (F : E → E) (x : E) : ℝ :=
  RegularizedGap.value (linearizedFeasible g x) A F x

local notation "K" => (feasible (Fin.elim0 : Fin 0 → E → ℝ) g)

/-- The linearized feasible set is an intersection of closed halfspaces. -/
theorem isClosed_linearizedFeasible (g : ι → E → ℝ) (x : E) :
    IsClosed (linearizedFeasible g x) := by
  have he : linearizedFeasible g x =
      ⋂ i, {y | g i x + fderiv ℝ (g i) x (y - x) ≤ 0} := by
    ext y
    simp only [linearizedFeasible, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le
    (continuous_const.add ((fderiv ℝ (g i) x).continuous.comp (continuous_id.sub continuous_const)))
    continuous_const

/-- The linearized feasible set is convex. -/
theorem convex_linearizedFeasible (g : ι → E → ℝ) (x : E) :
    Convex ℝ (linearizedFeasible g x) := by
  intro y hy z hz a b ha hb hab i
  have hp : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    calc
      _ = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hA := mul_nonpos_of_nonneg_of_nonpos ha (hy i)
  have hB := mul_nonpos_of_nonneg_of_nonpos hb (hz i)
  have hC := congrArg (fun t : ℝ => t * g i x) hab
  nlinarith only [hA, hB, hC]

/-- The first-order affine approximation of a convex function lies below it. -/
theorem affine_le_of_convexOn {f : E → ℝ} {D : E →L[ℝ] ℝ} {y : E}
    (hc : ConvexOn ℝ U f) (hx : x ∈ U) (hy : y ∈ U) (hd : HasFDerivAt f D x) :
    f x + D (y - x) ≤ f y := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hm : MapsTo p (Icc 0 1) U := by
    simpa only [p, mapsTo_iff_image_subset, ← segment_eq_image_lineMap] using
      hc.1.segment_subset hx hy
  have hcv : ConvexOn ℝ (Icc 0 1) (f ∘ p) :=
    (hc.comp_affineMap p).subset hm (convex_Icc 0 1)
  have hline : HasLineDerivAt ℝ f (D (y - x)) x (y - x) := hd.hasLineDerivAt _
  have hder : HasDerivAt (f ∘ p) (D (y - x)) 0 := by
    have he : f ∘ p = fun t : ℝ => f (x + t • (y - x)) := by
      ext t
      rw [Function.comp_apply, show p t = (1 - t) • x + t • y from
        AffineMap.lineMap_apply_module _ _ _]
      congr 1
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact hline
  have hh := hcv.le_slope_of_hasDerivWithinAt_Ioi
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    hder.hasDerivWithinAt
  simp only [slope_def_field, sub_zero, div_one, Function.comp_apply, p,
    AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hh
  linarith only [hh]

/-- Convexity makes every originally feasible point satisfy the linearized inequalities. -/
theorem feasible_subset_linearizedFeasible (hU : IsOpen U) (hKU : K ⊆ U)
    (hconv : ∀ i, ConvexOn ℝ U (g i)) (hDiff : ∀ i, DifferentiableOn ℝ (g i) U)
    (hx : x ∈ U) : K ⊆ linearizedFeasible g x := by
  intro y hy i
  have hd := ((hDiff i x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  exact (affine_le_of_convexOn (hconv i) hx (hKU hy) hd).trans ((mem_feasible.mp hy).2 i)

variable [FiniteDimensional ℝ E]

/-- Maximizing over the larger, linearized set gives an upper bound on the original gap. -/
theorem regularizedValue_le_value (hA : A.IsSymmetricCoercive) (hne : Set.Nonempty K)
    (hsub : K ⊆ linearizedFeasible g x) :
    RegularizedGap.value K A F x ≤ value g A F x := by
  apply csSup_le (hne.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact RegularizedGap.objective_le_value (hne.mono hsub) (isClosed_linearizedFeasible g x)
    (convex_linearizedFeasible g x) hA.isCoercive hA.isSymmetric F x (hsub hy)

/-- A feasible zero of the linearized gap solves the original VI. -/
theorem isSolution_of_value_eq_zero (hA : A.IsSymmetricCoercive) (hx : x ∈ K)
    (hsub : K ⊆ linearizedFeasible g x) (hzero : value g A F x = 0) :
    IsVariationalInequalitySolution F 0 0 K x := by
  have hs := (RegularizedGap.value_eq_zero_iff ⟨x, hsub hx⟩ (isClosed_linearizedFeasible g x)
    (convex_linearizedFeasible g x) hA.isCoercive hA.isSymmetric F x).mp ⟨hsub hx, hzero⟩
  obtain ⟨_, hv⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hs
  exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hx, fun y hy => hv y (hsub hy)⟩

/-- The Abadie constraint qualification makes each solution a zero of the linearized gap. -/
theorem value_eq_zero_of_isSolution_of_isAbadiePoint (hA : A.IsSymmetricCoercive)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hAb : IsAbadiePoint (Fin.elim0 : Fin 0 → E → ℝ)
      (Fin.elim0 : Fin 0 → E → E →L[ℝ] ℝ) g (fun i => fderiv ℝ (g i)) x) : value g A F x = 0 := by
  obtain ⟨hxK, hv⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have hxL : x ∈ linearizedFeasible g x := by
    intro i
    simpa only [sub_self, map_zero, add_zero] using (mem_feasible.mp hxK).2 i
  have hxVI : IsVariationalInequalitySolution F 0 0 (linearizedFeasible g x) x := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hxL, fun y hy => inner_nonneg_on_posTangentConeAt hv ?_⟩
    rw [hAb.2, mem_linearizationCone_iff]
    refine ⟨fun i => i.elim0, fun j hj => ?_⟩
    have hb := hy j
    rwa [mem_activeSet.mp hj, zero_add] at hb
  exact ((RegularizedGap.value_eq_zero_iff ⟨x, hxL⟩ (isClosed_linearizedFeasible g x)
    (convex_linearizedFeasible g x) hA.isCoercive hA.isSymmetric F x).mpr hxVI).2

end LinearizedGap
