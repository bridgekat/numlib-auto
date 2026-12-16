/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Function.InjectiveAreaFormula
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphMeasure

/-!
# Hausdorff measure on Lipschitz graphs
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace EuclideanSpace

variable {d N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "U" => EuclideanSpace ℝ (Fin d)

/-- The Gram volume factor equals the linear norm determinant used for Euclidean Hausdorff
measure. -/
theorem gram_eq_normDet (L : U →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    gram L = (L : U →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).normDet := by
  refine (sq_eq_sq₀ (gram_nonneg L) (LinearMap.normDet_nonneg _)).1 ?_
  rw [gram_sq, gramDet_eq_det_of_inner]
  simpa only [Matrix.gram, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    RCLike.ofReal_real_eq_id, id_eq] using
    ((L : U →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).normDet_sq_eq_det_gram
      (EuclideanSpace.basisFun (Fin d) ℝ)).symm

/-- The parametrization of a Lipschitz graph is Lipschitz. -/
theorem lipschitzWith_graphParam {g : U → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (T : V ≃ᵃⁱ[ℝ] V) : LipschitzWith (1 + K) (graphParam T g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [graphParam, graphParam, T.symm.dist_map, dist_eq_norm, dist_eq_norm]
  have heq : snocLast x (g x) - snocLast y (g y) = snocLast (x - y) (g x - g y) := by
    ext i
    induction i using Fin.lastCases <;> simp [PiLp.sub_apply]
  rw [heq]
  exact (norm_snocLast_le _ _).trans <| by
    have h := hg.norm_sub_le x y
    rw [Real.norm_eq_abs] at h
    push_cast
    linarith only [h]

/-- The horizontal projection is a left inverse of a graph parametrization and has norm
at most one. -/
theorem dist_le_dist_graphParam (T : V ≃ᵃⁱ[ℝ] V) (g : U → ℝ) (x y : U) :
    dist x y ≤ dist (graphParam T g x) (graphParam T g y) := by
  conv_lhs =>
    rw [← init_apply_graphParam (T := T) (g := g) x,
      ← init_apply_graphParam (T := T) (g := g) y]
  rw [← T.dist_map, dist_eq_norm, dist_eq_norm, ← init_sub]
  exact norm_init_le _

/-- The normalized Hausdorff measure of the image of a measurable graph parameter set is
the integral of the usual graph density over the parameter set. -/
theorem euclideanHausdorffMeasure_image_graphParam {g : U → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) (T : V ≃ᵃⁱ[ℝ] V) {s : Set U} (hs : MeasurableSet s) :
    μHE[d] (graphParam T g '' s) = ∫⁻ x in s, ENNReal.ofReal (graphDensity g x) := by
  have ha := euclideanHausdorffMeasure_image_eq_lintegral_normDet
    (lipschitzWith_graphParam hg T) (dist_le_dist_graphParam T g) hs
  rw [finrank_euclideanSpace_fin] at ha
  rw [ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))] with x hx
  rw [graphDensity_eq_gram T hx, gram_eq_normDet]

/-- On a Lipschitz graph, the pushforward of the graph-density-weighted Lebesgue measure is
normalized Hausdorff measure restricted to that graph. The parameter set can be any
measurable subset. -/
theorem graphMeasure_eq_restrict_euclideanHausdorffMeasure {g : U → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) (T : V ≃ᵃⁱ[ℝ] V) {s : Set U} (hs : MeasurableSet s) :
    graphMeasure T g s = μHE[d].restrict (graphParam T g '' s) := by
  ext A hA
  rw [graphMeasure_apply hg.continuous s hA, Measure.restrict_apply hA, inter_comm A,
    ← image_inter_preimage]
  exact (euclideanHausdorffMeasure_image_graphParam hg T
    (hs.inter (hA.preimage (continuous_graphParam hg.continuous).measurable))).symm

end EuclideanSpace

/-- Normalized Euclidean Hausdorff measure in dimension one is the diameter-based
Hausdorff measure in mathlib, with no extra normalization factor. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_one {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[1] : Measure X) = μH[1] := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ :=
    (stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))
  have hbase : (μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) = volume := by
    have h := b.repr.toIsometryEquiv.map_hausdorffMeasure 1
    change Measure.map b.repr (μH[1] : Measure ℝ) = μH[1] at h
    rw [hausdorffMeasure_real, b.measurePreserving_repr.map_eq] at h
    simpa only [Nat.cast_one] using h.symm
  let B := EuclideanSpace.basisFun (Fin 1) ℝ
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ (parallelepiped ℝ B))
    (EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1)
  have hB : (μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) (parallelepiped ℝ B) = 1 := by
    rw [hbase, B.volume_parallelepiped]
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
    hB, B.volume_parallelepiped, mul_one] at h
  rw [euclideanHausdorffMeasure_def, ENNReal.coe_eq_one.mp h, one_smul, Nat.cast_one]
