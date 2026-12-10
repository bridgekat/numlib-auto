/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalActiveEqualities
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# Extreme critical maps under constant rank and MFCQ

Source: [facchinei2003finite], Volume I, Lemma 5.3.13(b,c).
-/

open AffineVI Constrained ConvexAnalysis InnerProductSpace Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

/-- **Lemma 5.3.13(b,c)** of [facchinei2003finite] for a convex inequality
representation with CRCQ and MFCQ. The checked CRCQ projector formula
supplies the common representation for all extreme multipliers. -/
theorem lemma_5_3_13_b_iff_c_of_mfcq_crcq
    {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let q := x - F x
    let C := criticalConeAt K x (-F x)
    let I := {j | g j x = 0}
    let W := inequalityMultiplierSet I (fun j => gradient (g j) x) (F x)
    ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D q ∧
      ((∀ d, D d = 0 ↔ d = 0) ↔ ∀ l ∈ W.extremePoints ℝ,
        IsRZero C (fderiv ℝ (fun y => F y + ∑ j, l j • gradient (g j) y) x).toLinearMap) := by
  let K := inequalityFeasible g
  let q := x - F x
  let P := bouligandDerivative (bestApprox K) q
  let A := (fderiv ℝ F x).toLinearMap
  let I : Finset (Fin m) := Finset.univ.filter (fun j => g j x = 0)
  let W := inequalityMultiplierSet (I : Set (Fin m)) (fun j => gradient (g j) x) (F x)
  let G (l : M) := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => l j))
  obtain ⟨C, hC, hCpoly, _, hD, hW, hmodel⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hx hM hCRC
  have hcoer (l : M) (hl : l ∈ W) : (G l).IsCoercive := (hmodel l hl).1
  have hrep (l : M) (hl : l ∈ W) (v : E) :
      IsVariationalInequalitySolution (G l) 0 v (C : Set E) (P v) := (hmodel l hl).2.1 v
  have hWext := exists_extreme_inequalityMultiplier _ _ _ hW
  let T := W.extremePoints ℝ
  let _ : Nonempty T := hWext.to_subtype
  have hP₀ : P 0 = 0 := by
    obtain ⟨l, hl⟩ := hW
    have hv := (isVariationalInequalitySolution_zero_zero_iff.mp (hrep l hl 0)).2 0 C.zero_mem
    simp only [zero_sub, inner_neg_right, neg_nonneg] at hv
    by_contra hn
    exact (not_lt_of_ge hv) ((hcoer l hl).inner_self_pos hn)
  have he : (I : Set (Fin m)) = {j | g j x = 0} := by ext j; simp [I]
  change ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D q ∧
    ((∀ d, D d = 0 ↔ d = 0) ↔
      ∀ l ∈ (inequalityMultiplierSet {j | g j x = 0} (fun j => gradient (g j) x) (F x)
        ).extremePoints ℝ,
      IsRZero (criticalConeAt K x (-F x))
        (fderiv ℝ (fun y => F y + ∑ j, l j • gradient (g j) y) x).toLinearMap)
  rw [← he, ← hC]
  refine ⟨directionalNormalModel A P, hD, ?_⟩
  have hiff := directionalNormalModel_zero_iff_isRZero (A := A) (P := P)
    (G := fun l : T => G l.1) hCpoly.isClosed hP₀
    (fun l => hcoer l.1 l.2.1) (fun l v => hrep l.1 l.2.1 v)
  refine hiff.trans ⟨fun H l hl => ?_, fun H l => ?_⟩
  · rw [fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      (hF.differentiableAt one_ne_zero) hg]
    exact H ⟨l, hl⟩
  · have hh := H l.1 l.2
    rw [fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      (hF.differentiableAt one_ne_zero) hg] at hh
    exact hh

end FacchineiPang.Chapter05
