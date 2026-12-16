/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.RecessionErrorBound
import Numlib.Analysis.Variational.Inequality.Sensitivity.AffineGlobalErrorBound

/-!
# The recession criterion for global affine VI error bounds

A constant residual ray becomes a solution ray of a single perturbed VI,
so its direction belongs to the kernel. Conversely, every kernel direction
has a solution ray at a suitable shift and that ray has bounded excess to
the base solution set if a global bound holds there.
-/

open AffineSpace ConvexAnalysis Filter Metric Set
open scoped Topology

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {A : E →ₗ[ℝ] E} {q : E}

local notation "Sol(" q ")" => Set.ofPred (fun x => IsVariationalInequalitySolution
  (fun y => q + A y) 0 0 K x)
local notation "Res(" q ")" => variationalInequalityNaturalMap K (fun y => q + A y)

omit [FiniteDimensional ℝ E] in
private theorem rayDirections_subset_asymptoticCone_of_ray {S : Set E} :
    rayDirections S ⊆ asymptoticCone ℝ S := by
  rintro d ⟨b, hb⟩
  have ht : Tendsto (fun t : ℝ => t • d + b) atTop (asymptoticNhds ℝ E d) := by
    simpa only [id, vadd_eq_add] using
      (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d).asymptoticNhds_vadd_const b
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht₀
  simpa only [add_comm] using hb t ht₀

private theorem isPiecewiseAffine_affineResidual (hK : Polyhedral K) (hne : K.Nonempty) :
    IsPiecewiseAffine (Res(q)) := by
  let I := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let B := ContinuousAffineMap.const ℝ E q + A.toContinuousLinearMap.toContinuousAffineMap
  exact I.isPiecewiseAffine.sub ((hK.isPiecewiseAffine_bestApprox hne).comp
    (I - B).isPiecewiseAffine)

/-- A solvable polyhedral affine VI has a global natural residual bound exactly
when all kernel directions occur as solution rays. -/
theorem hasGlobalNaturalErrorBound_iff_rayDirections_eq_kernel (hK : Polyhedral K)
    (hq : q ∈ range K A) : HasGlobalNaturalErrorBound K A q ↔
      rayDirections (Sol(q)) = kernel K A := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨u, hu⟩ := hq
  have hne : K.Nonempty := ⟨u, (isVariationalInequalitySolution_zero_zero_iff.mp hu).1⟩
  let f := Res(q)
  have heS : f ⁻¹' {0} = Sol(q) := by
    ext x
    change f x = 0 ↔ IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x
    exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero
      (F := fun y : E => q + A y) (x := x) hne hK.isClosed hK.convex).symm
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine subset_antisymm
      (fun d hd => iUnion_rayDirections_solutions_subset_kernel hK.convex hK.isClosed A
        (mem_iUnion.mpr ⟨q, hd⟩)) ?_
    intro d hd
    obtain ⟨p, hp⟩ := exists_shift_ray_of_mem_kernel hK hne hd
    have hb : ∃ B : ℝ, ∀ x ∈ Sol(p), infDist x (Sol(q)) ≤ B := by
      refine ⟨c * ‖q - p‖, fun x hx => (hbound x).trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hz : Res(p) x = 0 :=
        (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp hx
      have hshift := norm_naturalMap_add_const_sub_le (q := q - p) (x := x)
        (F := fun y => p + A y) hK.convex hK.isClosed hne
      have hF : (fun y => q - p + (p + A y)) = (fun y => q + A y) := by
        funext y
        abel
      simpa only [hF, hz, sub_zero] using hshift
    have hpoly := piecewisePolyhedral_solutions hK p A
    have hpolyQ := piecewisePolyhedral_solutions hK q A
    have hb' := (hpoly.bounded_infDist_iff_asymptoticCone_subset hpolyQ ⟨u, hu⟩).mp hb
    have hdq := hb' (rayDirections_subset_asymptoticCone_of_ray hp)
    obtain ⟨_, _, _, hR⟩ := hpolyQ.exists_bounded_base_asymptoticCone
    obtain ⟨b, _, hbq⟩ := hR d hdq
    exact ⟨b, hbq⟩
  · intro hKer
    have hconstant (b d : E) (hbd : ∀ t : ℝ, 0 ≤ t → f (b + t • d) = f b) :
        d ∈ asymptoticCone ℝ (f ⁻¹' {0}) := by
      let r := f b
      let p := q + A r - r
      have hray : d ∈ rayDirections (Sol(p)) := by
        refine ⟨b - r, fun t ht => ?_⟩
        have hS := isSolution_sub_naturalResidual (A := A) hne hK.isClosed hK.convex q (b + t • d)
        change b + t • d - f (b + t • d) ∈ Sol(q + A (f (b + t • d)) - f (b + t • d)) at hS
        rw [hbd t ht] at hS
        rw [show b - r + t • d = (b + t • d) - r by abel]
        exact hS
      have hd := iUnion_rayDirections_solutions_subset_kernel hK.convex hK.isClosed A
        (mem_iUnion.mpr ⟨p, hray⟩)
      rw [heS]
      exact rayDirections_subset_asymptoticCone_of_ray (hKer.symm ▸ hd)
    have hf : IsPiecewiseAffine f := isPiecewiseAffine_affineResidual hK hne
    obtain ⟨L, hL, D, hD, hglob⟩ := hf.exists_pos_infDist_le_mul_add_of_constant_rays hconstant
    obtain ⟨c, hc, ε, hε, hloc⟩ := hK.hasLocalNaturalErrorBound_affine A q hne
    refine ⟨max c (L + D / ε), hc.trans_le (le_max_left _ _), fun x => ?_⟩
    by_cases hx : ‖f x‖ ≤ ε
    · exact (hloc x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hh : D ≤ (D / ε) * ‖f x‖ := by
        calc
          D = (D / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le (div_nonneg hD hε.le)
      have hgl := hglob x
      rw [heS] at hgl
      calc
        _ ≤ L * ‖f x‖ + D := hgl
        _ ≤ (L + D / ε) * ‖f x‖ := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end AffineVI
