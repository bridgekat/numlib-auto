/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section01.TransverseSphere

/-!
# Ye, Section 6.1.2: High-probability bounds for the projected coordinate product

This module proves Theorem 6.3(ii) of [ye1997interior]. By (6.3) the negative part of the
coordinate product $Pq$ is bounded by $\|Hv\|_\infty^2$. The uniform transverse law of Lemma 6.4 and
Lemma 6.5 then give $\|Pq\|_\infty^- \le (\log n / n)\|r\|^2$ with probability tending to one.
-/

open Filter Matrix MeasureTheory Set
open scoped Matrix Topology

namespace Ye

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- The componentwise product of the orthogonal projection and residual,
written `Pq` in §6.1. -/
def projectionCoordinateProduct {n : ℕ} (r : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i ↦ (P *ᵥ r) i * (r - P *ᵥ r) i

/-- The coordinate product is homogeneous of degree two in the residual. -/
theorem projectionCoordinateProduct_smul {n : ℕ} (a : ℝ) (r : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    projectionCoordinateProduct (a • r) P = a ^ 2 • projectionCoordinateProduct r P := by
  ext i
  simp only [projectionCoordinateProduct, mulVec_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul]
  ring

private theorem projectionFrameComplement_mulVec_cons {k : ℕ} (F : O (k + 1)) (v : Fin k → ℝ) :
    projectionFrameComplement F *ᵥ v = F.val *ᵥ Fin.cons 0 v := by
  ext i
  simp [projectionFrameComplement, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The transverse frame acts isometrically on Euclidean coordinates. -/
noncomputable def projectionFrameComplementIsometry {k : ℕ} (F : O (k + 1)) :
    E k →ₗᵢ[ℝ] E (k + 1) where
  toLinearMap := Matrix.toEuclideanLin (projectionFrameComplement F)
  norm_map' v := by
    change ‖(WithLp.toLp 2 (projectionFrameComplement F *ᵥ WithLp.ofLp v) : E (k + 1))‖ = ‖v‖
    rw [projectionFrameComplement_mulVec_cons]
    change ‖orthogonalVectorAction F (WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp v)))‖ = ‖v‖
    rw [orthogonalVectorAction_eq_isometry, LinearIsometryEquiv.norm_map,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp

private noncomputable def frameComplementFamily (F : ∀ k, O (k + 1)) :
    ∀ n, E (n - 1) →ₗᵢ[ℝ] E n
  | 0 =>
      { toLinearMap := 0
        norm_map' v := by
          have h : v = 0 := by ext i; exact Fin.elim0 i
          simp [h] }
  | k + 1 => projectionFrameComplementIsometry (F k)

/-- Every residual is its half norm times twice the first direction of an
orthogonal frame. At the zero residual any frame suffices. -/
theorem exists_projectionFrameAxis_eq_smul (k : ℕ) (r : E (k + 1)) :
    ∃ F : O (k + 1), r = (‖r‖ / 2) • ((2 : ℝ) • projectionFrameAxis F) := by
  by_cases hr : r = 0
  · exact ⟨1, by simp [hr]⟩
  have hn := norm_ne_zero_iff.mpr hr
  let g := ‖r‖⁻¹ • r
  have hg : ‖g‖ = 1 := by
    simp [g, norm_smul, inv_mul_cancel₀ hn]
  obtain ⟨F, hF⟩ := exists_projectionFrameAxis_eq g hg
  refine ⟨F, ?_⟩
  rw [hF, smul_smul, div_mul_cancel₀ _ (by norm_num), show g = ‖r‖⁻¹ • r from rfl,
    smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- All coordinate products vanish almost surely if the subspace has rank
zero or full rank. -/
theorem assumption_6_1_ae_projectionCoordinateProduct_eq_zero {n d : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} (hμ : assumption_6_1 d μ) (hd : d = 0 ∨ d = n)
    (r : Fin n → ℝ) : ∀ᵐ P ∂μ, projectionCoordinateProduct r P = 0 := by
  filter_upwards [hμ.2.2.1] with P hP
  rcases hP with ⟨U, rfl⟩
  rcases hd with rfl | rfl
  · have h : coordinateProjector n 0 = 0 := by ext i j; simp [coordinateProjector]
    simp only [h, orthogonalConjugation, mul_zero, zero_mul]
    ext i
    simp [projectionCoordinateProduct]
  · have h : coordinateProjector d d = 1 := by
      simp [coordinateProjector, diagonal_one]
    have hU := (Matrix.mem_orthogonalGroup_iff _ _).mp U.property
    simp only [h, orthogonalConjugation, mul_one, hU]
    ext i
    simp [projectionCoordinateProduct]

/-- An almost-sure implication from a transverse event transfers its
spherical probability to a lower bound for the corresponding projector event. -/
theorem measureReal_ge_sphere_of_ae_projectionFrameDirection {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)} (hμ : assumption_6_1 d μ)
    (hd : 0 < d) (hdn : d < k + 1) (F : O (k + 1))
    {G : Set (E k)} (hG : MeasurableSet G) {B : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hImp : ∀ᵐ P ∂μ, projectionFrameDirection F P ∈ G → P ∈ B) :
    (gaussianSphereLaw k).real G ≤ μ.real B := by
  have : IsProbabilityMeasure μ := hμ.2.1
  rw [← lemma_6_4_transverse_uniform hμ hd hdn F]
  simp only [Measure.real, Measure.map_apply (measurable_projectionFrameDirection F) hG]
  change μ.real (projectionFrameDirection F ⁻¹' G) ≤ μ.real B
  have he : projectionFrameDirection F ⁻¹' G =ᵐ[μ] (projectionFrameDirection F ⁻¹' G) ∩ B := by
    filter_upwards [hImp] with P hP
    change projectionFrameDirection F P ∈ G ↔
      projectionFrameDirection F P ∈ G ∧ P ∈ B
    exact ⟨fun h ↦ ⟨h, hP h⟩, fun h ↦ h.1⟩
  rw [measureReal_congr he]
  exact measureReal_mono inter_subset_right

private theorem measurableSet_frameComplementBound {k : ℕ} (F : O (k + 1)) (t : ℝ) :
    MeasurableSet {v : E k | ∀ i, |projectionFrameComplementIsometry F v i| ≤ t} := by
  rw [show {v : E k | ∀ i, |projectionFrameComplementIsometry F v i| ≤ t} =
      ⋂ i, {v : E k | |projectionFrameComplementIsometry F v i| ≤ t} by ext v; simp]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
  have hL := (projectionFrameComplementIsometry F).continuous
  exact (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).comp hL)).measurable

private theorem projection_product_negative_bound {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)} (hμ : assumption_6_1 d μ)
    (hd : 0 < d) (hdn : d < k + 1) {r : E (k + 1)} (F : O (k + 1))
    (hF : r = (‖r‖ / 2) • ((2 : ℝ) • projectionFrameAxis F)) (t : ℝ) :
    ∀ᵐ P ∂μ, (∀ i, |projectionFrameComplementIsometry F (projectionFrameDirection F P) i| ≤ t) →
      ‖fun i ↦ min (projectionCoordinateProduct (WithLp.ofLp r) P i) 0‖ ≤
        (‖r‖ / 2) ^ 2 * t ^ 2 := by
  filter_upwards [lemma_6_4_projectionFrame_decomposition hμ hd hdn F,
    assumption_6_1_ae_projector hμ] with P hP hp
  intro hbound
  let g := WithLp.ofLp (projectionFrameAxis F)
  let p := P *ᵥ ((2 : ℝ) • g)
  let q := (2 : ℝ) • g - p
  let ζ := projectionAngle g p
  let u := projectionFrameComplement F *ᵥ WithLp.ofLp (projectionFrameDirection F P)
  have hunit : g ⬝ᵥ g = 1 := by
    rw [Matrix.dotProduct_self_eq_norm_sq]
    change ‖projectionFrameAxis F‖ ^ 2 = 1
    rw [projectionFrameAxis_norm, one_pow]
  have hpq : p + q = (2 : ℝ) • g := by dsimp [q]; abel
  have hζ : ζ ^ 2 ≤ 1 :=
    projectionAngle_sq_le_one hunit hpq (projector_split_orthogonal hp.1 hp.2.1 _)
  have hη : (Real.sqrt (1 - ζ ^ 2)) ^ 2 + ζ ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hζ), sub_add_cancel]
  have hlow := projection_product_lower_of_decomposition hpq hP.2 hη hbound
  have hcoord (i : Fin (k + 1)) : projectionCoordinateProduct (WithLp.ofLp r) P i =
      (‖r‖ / 2) ^ 2 * (p i * q i) := by
    conv_lhs => rw [show WithLp.ofLp r = (‖r‖ / 2) • ((2 : ℝ) • g) from
      congrArg WithLp.ofLp hF]
    rw [projectionCoordinateProduct_smul]
    rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), neg_le]
  apply le_min _ (neg_nonpos.mpr (by positivity))
  rw [hcoord, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hlow i) (sq_nonneg _)

private theorem log_nat_div_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

/-- Theorem 6.3(ii). The negative supremum norm of the coordinate product
is at most `(log n / n) ‖r‖²` with high probability. -/
theorem theorem_6_3_ii
    (μ : (n : ℕ) → Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℕ → ℕ)
    (hμ : ∀ n, assumption_6_1 (d n) (μ n)) (r : ∀ n, E n) :
    Tendsto (fun n ↦ (μ n).real {P |
      ‖fun i ↦ min (projectionCoordinateProduct (WithLp.ofLp (r n)) P i) 0‖ ≤
        (Real.log (n : ℝ) / (n : ℝ)) * ‖r n‖ ^ 2}) atTop (𝓝 1) := by
  let B (n : ℕ) := {P : Matrix (Fin n) (Fin n) ℝ |
    ‖fun i ↦ min (projectionCoordinateProduct (WithLp.ofLp (r n)) P i) 0‖ ≤
      (Real.log (n : ℝ) / (n : ℝ)) * ‖r n‖ ^ 2}
  let t (n : ℕ) := Real.sqrt (3 * Real.log (n : ℝ) / (n : ℝ))
  choose F hF using fun k : ℕ ↦ exists_projectionFrameAxis_eq_smul k (r (k + 1))
  have H := lemma_6_5 (frameComplementFamily F)
  unfold withHighProbability at H
  have hlim : Tendsto (fun k ↦ (gaussianSphereLaw k).real {v : E k |
      ∀ i, |projectionFrameComplementIsometry (F k) v i| ≤ t (k + 1)}) atTop (𝓝 1) :=
    (H.comp (tendsto_add_atTop_nat 1)).congr fun k => rfl
  change Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)
  apply (tendsto_add_atTop_iff_nat 1).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have : IsProbabilityMeasure (μ (k + 1)) := (hμ _).2.1
    by_cases hd : 0 < d (k + 1) ∧ d (k + 1) < k + 1
    · refine measureReal_ge_sphere_of_ae_projectionFrameDirection (hμ _) hd.1 hd.2 (F k)
        (measurableSet_frameComplementBound _ _) ?_
      filter_upwards [projection_product_negative_bound (hμ _) hd.1 hd.2 (F k) (hF k) (t (k + 1))]
        with P hP
      intro hPG
      refine (hP hPG).trans ?_
      have hlog := log_nat_div_nonneg (k + 1)
      have ht : t (k + 1) ^ 2 = 3 * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        dsimp [t]
        rw [show 3 * Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
          3 * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) by ring]
        exact Real.sq_sqrt (mul_nonneg (by norm_num) hlog)
      rw [ht]
      nlinarith only [mul_nonneg (sq_nonneg ‖r (k + 1)‖) hlog]
    · have hD := (hμ (k + 1)).1
      have htriv : d (k + 1) = 0 ∨ d (k + 1) = k + 1 := by omega
      have hfull : B (k + 1) =ᵐ[μ (k + 1)] univ := by
        filter_upwards [assumption_6_1_ae_projectionCoordinateProduct_eq_zero (hμ _) htriv
          (WithLp.ofLp (r (k + 1)))] with P hP
        simpa [B, hP] using mul_nonneg (log_nat_div_nonneg (k + 1)) (sq_nonneg ‖r (k + 1)‖)
      rw [measureReal_congr hfull, probReal_univ]
      exact measureReal_le_one
  · have : IsProbabilityMeasure (μ (k + 1)) := (hμ _).2.1
    exact measureReal_le_one

end Ye
