/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementGradient

/-! # Weighted residual testing with the physical triangular averaging interpolant -/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- A common minimum angle controls the volume and arclength defect of the
same triangular averaging function used for the gradient bound. -/
theorem exists_poissonTriangleP1Averaging_weightedDefect_le {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω),
      interior (closure (Ω : Set V)) = Ω → M.ConnectedVertexStars →
      (∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ v : H[Ω], M.traceL 2 (by norm_num) v = 0 →
        Real.sqrt (poissonTriangleWeightedDefectSq M
          (v - (poissonTriangleP1AveragingInterpolant M v : H[Ω]))) ≤ C * gradNorm v := by
  obtain ⟨A, hA, hlocal⟩ := exists_poissonTriangleP1Averaging_localBounds_of_minAngle hθ hθ'
  let J := 3 * (4 * Real.pi / Real.sin θ)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hJ : 0 < J := by dsimp only [J]; positivity
  refine ⟨2 * A * Real.sqrt J, by positivity, ?_⟩
  intro Ω M hreg hstars hangle v hv
  let e := v - (poissonTriangleP1AveragingInterpolant M v : H[Ω])
  let G (K : M.elems) := poissonTriangleVertexPatchEnergy M v K
  let S (K : M.elems) := poissonTriangleSize (poissonTriangleSimplex M K)
  let L (K : M.elems) (a : Fin 3) := Real.sqrt (poissonTriangleIncidenceLength M K a)
  have hs (K : M.elems) : 0 < S K := poissonTriangleCellSize_pos M K
  have hl (K : M.elems) (a : Fin 3) : 0 < L K a :=
    Real.sqrt_pos.2 (poissonTriangleIncidenceLength_pos M K a)
  have hp (K : M.elems) : (‖weakDeriv (triangulationRestrictH1 M K e) 0‖ / S K) ^ 2 ≤
      A ^ 2 * G K := by
    have h : ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ / S K ≤ A * Real.sqrt (G K) :=
      (div_le_iff₀ (hs K)).2
        ((hlocal M hreg hstars hangle v hv K).1.trans_eq (by dsimp only [S, G]; ring))
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hs K).le) h 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (poissonTriangleVertexPatchEnergy_nonneg M v K)])
  have hq (K : M.elems) (a : Fin 3) : (‖poissonTriangleIncidenceTraceL M K a e‖ / L K a) ^ 2 ≤
      A ^ 2 * G K := by
    have h : ‖poissonTriangleIncidenceTraceL M K a e‖ / L K a ≤ A * Real.sqrt (G K) :=
      (div_le_iff₀ (hl K a)).2
        ((hlocal M hreg hstars hangle v hv K).2 a |>.trans_eq (by dsimp only [L, G]; ring))
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hl K a).le) h 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (poissonTriangleVertexPatchEnergy_nonneg M v K)])
  change Real.sqrt (poissonTriangleWeightedDefectSq M e) ≤ (2 * A * Real.sqrt J) * gradNorm v
  have hsq : poissonTriangleWeightedDefectSq M e ≤ (2 * A * Real.sqrt J * gradNorm v) ^ 2 := by
    calc
      _ ≤ ∑ K, (A ^ 2 * G K + ∑ _ : Fin 3, A ^ 2 * G K) :=
        Finset.sum_le_sum fun K _ => add_le_add (hp K) (Finset.sum_le_sum fun a _ => hq K a)
      _ = (4 * A ^ 2) * ∑ K, G K := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
      _ ≤ (4 * A ^ 2) * (J * gradNorm v ^ 2) :=
        mul_le_mul_of_nonneg_left (poissonTriangleVertexPatchEnergy_sum_le M hθ hθ' hangle v)
          (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hJ.le]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (gradNorm_nonneg v)))

end

end ElmanSilvesterWathen.Chapter01
