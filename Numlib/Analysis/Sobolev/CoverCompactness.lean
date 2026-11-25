/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Integral.IntervalIntegral
import Numlib.Analysis.Sobolev.Compactness

/-! # Sobolev compactness on finite open covers -/

open Filter MeasureTheory Set SobolevMultiIndex Topology TopologicalSpace
open scoped ENNReal

namespace SobolevEuclidean

noncomputable section

variable {N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "H[" D "]" => SobolevEuclidean N 1 2 D
local notation "μV[" D "]" => volume.restrict (D : Set V)
local notation "L²[" D "]" => Lp ℝ 2 μV[D]
local notation "𝓑" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "J[" D "]" => fnL ℝ 𝓑 1 2 D volume

set_option maxHeartbeats 2000000 in
-- Prove that the simultaneous L² restrictions have closed image and pull back the compact sets.
/-- If the maps from $H^1(D)$ to the $L^2$ spaces of a finite open cover
are compact, the global physical inclusion is compact. -/
theorem isCompactOperator_fnL_of_finiteCover_restrict {D : Opens V} {I : Type*} [Finite I]
    (O : I → Opens V) (hOD : ∀ i, O i ≤ D) (hcover : (D : Set V) = ⋃ i, (O i : Set V))
    (hlocal : ∀ i, IsCompactOperator
      ((J[O i]).comp (restrictL ℝ 𝓑 1 2 volume (hOD i)))) :
    IsCompactOperator (J[D]) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let hle (i : I) : μV[O i] ≤ μV[D] := Measure.restrict_mono (hOD i) le_rfl
  let R := ContinuousLinearMap.pi
    (fun i => Lp.monoMeasureL (p := (2 : ℝ≥0∞)) (G := ℝ) (hle i))
  let r (i : I) : H[D] →L[ℝ] H[O i] := restrictL ℝ 𝓑 1 2 volume (hOD i)
  have hR (u : H[D]) (i : I) : R (J[D] u) i = J[O i] (r i u) := by
    apply Lp.ext
    exact (Lp.coeFn_monoMeasureL (hle i) (J[D] u)).trans (fn_restrictL (hOD i) u).symm
  have hμ : μV[D] ≤ ∑ i, μV[O i] := by
    have h := Measure.restrict_iUnion_le (μ := (volume : Measure V))
      (s := fun i => (O i : Set V))
    rw [Measure.sum_fintype, ← hcover] at h
    exact h
  have hsq (u : L²[D]) : ‖u‖ ^ 2 ≤ ∑ i, ‖R u i‖ ^ 2 := by
    have hint (i : I) : Integrable (fun x => u x ^ 2) μV[O i] := by
      simp only [pow_two]
      change Integrable ((u : V → ℝ) * (u : V → ℝ)) μV[O i]
      exact ((Lp.memLp u).integrable_mul (Lp.memLp u)).mono_measure (hle i)
    rw [L2.norm_sq_eq_integral_sq]
    calc
      _ ≤ ∫ x, u x ^ 2 ∂(∑ i, μV[O i]) :=
        integral_mono_measure hμ (Eventually.of_forall fun x => sq_nonneg (u x))
          (integrable_finsetSum_measure.2 fun i _ => hint i)
      _ = ∑ i, ∫ x, u x ^ 2 ∂μV[O i] := integral_finsetSum_measure fun i _ => hint i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [L2.norm_sq_eq_integral_sq]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_monoMeasureL (hle i) u] with x hx
        change u x ^ 2 = (Lp.monoMeasureL (hle i) u x) ^ 2
        rw [hx]
  let K : NNReal := ⟨Real.sqrt (Fintype.card I), Real.sqrt_nonneg _⟩
  have hbound (u : L²[D]) : ‖u‖ ≤ (K : ℝ) * ‖R u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).1
    rw [mul_pow]
    change ‖u‖ ^ 2 ≤ Real.sqrt (Fintype.card I) ^ 2 * ‖R u‖ ^ 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : I, ‖R u‖ ^ 2 := (hsq u).trans (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (R u) i) 2)
      _ = _ := by simp [nsmul_eq_mul]
  have hanti : AntilipschitzWith K R := AntilipschitzWith.of_le_mul_dist fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound (u - v)
  have hc : IsClosedEmbedding R := hanti.isClosedEmbedding R.uniformContinuous
  choose Q hQ hsub using fun i => (hlocal i).image_closedBall_subset_compact (1 : ℝ)
  apply (isCompactOperator_iff_image_closedBall_subset_compact (J[D]).toLinearMap zero_lt_one).2
  refine ⟨R ⁻¹' Set.pi univ Q, hc.isCompact_preimage (isCompact_univ_pi hQ), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  intro i _
  change R (J[D] u) i ∈ Q i
  rw [hR]
  exact hsub i ⟨u, hu, rfl⟩

/-- If $H^1 \to L^2$ is compact on each open set of a finite cover, the global
physical inclusion is compact. -/
theorem isCompactOperator_fnL_of_finiteCover {D : Opens V} {I : Type*} [Finite I]
    (O : I → Opens V) (hOD : ∀ i, O i ≤ D) (hcover : (D : Set V) = ⋃ i, (O i : Set V))
    (hlocal : ∀ i, IsCompactOperator (J[O i])) : IsCompactOperator (J[D]) :=
  isCompactOperator_fnL_of_finiteCover_restrict O hOD hcover
    (fun i ↦ (hlocal i).comp_clm (restrictL ℝ 𝓑 1 2 volume (hOD i)))

end
end SobolevEuclidean
