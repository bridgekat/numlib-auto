/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Numlib.Analysis.Variational.Inequality.Product.PFunctions
import Numlib.Topology.MetricSpace.RadialSurjectivity

/-!
# Complementarity with a norm-coercive minimum residual
-/

open Bornology Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "minResidual" => euclideanResidual (Function.uncurry min)

omit [Fintype ι] in
/-- The coordinatewise minimum of the identity and a P₀ field is P₀. -/
theorem isPZeroOn_euclideanMinResidual {D : Set E} {F : E → E}
    (hF : ProductVI.IsPZeroOn F D) : ProductVI.IsPZeroOn (minResidual F) D := by
  intro x hx y hy hxy
  obtain ⟨i, hi, h⟩ := hF hx hy hxy
  refine ⟨i, hi, ?_⟩
  simp only [ProductVI.blockPairing, Real.inner_apply, euclideanResidual_apply] at h ⊢
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (min_le_min hlt.le (sub_nonpos.mp
        (nonpos_of_mul_nonneg_left h (sub_neg.mpr hlt))))) (sub_nonpos.mpr hlt.le)
  · exact mul_nonneg
      (sub_nonneg.mpr (min_le_min hgt.le (sub_nonneg.mp
        (nonneg_of_mul_nonneg_left h (sub_pos.mpr hgt))))) (sub_nonneg.mpr hgt.le)

/-- A continuous P₀ field whose minimum residual is norm-coercive has a nonempty
bounded NCP solution set. -/
theorem nonempty_bounded_solutions_of_coercive_min_of_isPZeroOn {F : E → E}
    (hF : Continuous F) (hP : ProductVI.IsPZeroOn F univ)
    (hco : IsNormCoerciveOn (minResidual F) univ) :
    {x | IsNonlinearSolution F x}.Nonempty ∧ IsBounded {x | IsNonlinearSolution F x} := by
  let G := minResidual F
  have hG : Continuous G := by
    change Continuous (fun x : E ↦ WithLp.toLp 2 (fun i ↦ min (x i) (F x i)))
    apply (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    exact continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous.min
      ((EuclideanSpace.proj i).continuous.comp hF)
  have hGb (r : ℝ) : IsBounded {x | ‖G x‖ ≤ r} := by
    simpa only [IsNormCoerciveOn, mem_univ, true_and] using hco r
  have hGsurj := surjective_of_bounded_normSublevels_of_no_negative_radial hG hGb
    (fun x c hx hc he ↦ by
      obtain ⟨i, hi, hn⟩ := (isPZeroOn_euclideanMinResidual hP) (mem_univ x) (mem_univ 0) hx
      simp only [ProductVI.blockPairing, Real.inner_apply, PiLp.zero_apply, sub_zero] at hi hn
      have he' := congrArg (fun v : E ↦ v i) he
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at he'
      change 0 ≤ (G x i - G 0 i) * x i at hn
      rw [he'] at hn
      nlinarith [mul_pos hc (sq_pos_of_ne_zero hi)])
  have hzero (x : E) : IsNonlinearSolution F x ↔ G x = 0 := by
    rw [isNonlinearSolution_iff]
    constructor
    · intro h
      ext i
      exact (isComplementarityFunction_min (x i) (F x i)).2 (h i)
    · intro h i
      exact (isComplementarityFunction_min (x i) (F x i)).1
        (congrArg (fun v : E ↦ v i) h)
  obtain ⟨x, hx⟩ := hGsurj 0
  exact ⟨⟨x, (hzero x).2 hx⟩, (hGb 0).subset
    (fun y hy ↦ by
      change ‖G y‖ ≤ 0
      rw [(hzero y).1 hy, norm_zero])⟩

end Complementarity
