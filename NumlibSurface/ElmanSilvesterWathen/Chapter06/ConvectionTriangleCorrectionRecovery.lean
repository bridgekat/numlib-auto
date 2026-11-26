/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementLocal
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionTriangleCorrectionShapes

/-! # Physical triangle residual recovery from solved correction tests -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "μ[" U "]" => volume.restrict (U : Set V)

variable {Ω : Opens V} (M : Triangulation Ω) (K : M.elems)

local notation "T" => M.Kopens K
local notation "λ[" a "]" => edgeMeasure (K.val a) (K.val (a + 1))
local notation "ℓ[" a "]" => ‖K.val (a + 1) - K.val a‖
local notation "q[" a "]" => convectionTriangleCorrectionBasis M K a

local instance recoveryCellVolume : IsFiniteMeasure μ[T] :=
  (M.elemBoundaryData K).isFiniteMeasure_volume_restrict

private theorem sideLength_pos (a : Fin 3) : 0 < ℓ[a] := by
  apply norm_pos_iff.mpr
  exact (linearIndependent_rot (M.li K) a).ne_zero (0 : Fin 2)

/-- The midpoint-resolved part of the arclength residual is its orthogonal
projection onto the quadratic edge test of the physical local solve. -/
def convectionTriangleSideProjection (a : Fin 3) (s : Lp ℝ 2 λ[a]) : Lp ℝ 2 λ[a] :=
  let b := convectionTriangleCorrectionEdgeTrace M K a q[some a]
  (⟪s, b⟫_ℝ / ‖b‖ ^ 2) • b

/-- The physical edge oscillation is the component perpendicular to the
resolved midpoint shape. -/
def convectionTriangleSideOscillation (a : Fin 3) (s : Lp ℝ 2 λ[a]) : ℝ :=
  ‖s - convectionTriangleSideProjection M K a s‖

/-- The edge weight cancels the scale of the midpoint projection. -/
theorem convectionTriangleSideProjection_weight_eq (a : Fin 3) (s : Lp ℝ 2 λ[a]) :
    Real.sqrt ℓ[a] * ‖convectionTriangleSideProjection M K a s‖ =
      |⟪s, convectionTriangleCorrectionEdgeTrace M K a q[some a]⟫_ℝ| /
        Real.sqrt (8 / 15) := by
  let b := convectionTriangleCorrectionEdgeTrace M K a q[some a]
  let L := ℓ[a]
  let d := Real.sqrt (8 / 15 : ℝ)
  have hL : 0 < L := sideLength_pos M K a
  have hd : 0 < d := Real.sqrt_pos.2 (by norm_num)
  have hx := convectionTriangleMidpointBasis_trace_norm_sq M K a
  have hb : ‖b‖ = d * Real.sqrt L := by
    apply (sq_eq_sq₀ (norm_nonneg b) (by positivity)).mp
    change ‖b‖ ^ 2 = (d * Real.sqrt L) ^ 2
    rw [mul_pow, Real.sq_sqrt hL.le]
    dsimp only [d]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 15)]
    exact hx
  have hn : 0 < ‖b‖ := hb.symm ▸ mul_pos hd (Real.sqrt_pos.2 hL)
  have hp : ‖convectionTriangleSideProjection M K a s‖ = |⟪s, b⟫_ℝ| / ‖b‖ := by
    change ‖(⟪s, b⟫_ℝ / ‖b‖ ^ 2) • b‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖b‖)]
    field_simp [hn.ne']
  rw [hp, hb]
  change Real.sqrt L * (|⟪s, b⟫_ℝ| / (d * Real.sqrt L)) = _
  field_simp [hd.ne', (Real.sqrt_pos.2 hL).ne']
  change |⟪s, b⟫_ℝ| * d = d * |⟪s, b⟫_ℝ|
  exact mul_comm _ _

private theorem area_pos : 0 < volume.real (M.K K) := by
  rw [poissonTriangleCell_volume_real]
  exact poissonTriangleArea_pos _

private theorem area_sqrt_le_size :
    Real.sqrt (2 * volume.real (M.K K)) ≤ poissonTriangleSize (poissonTriangleSimplex M K) := by
  let P := poissonTriangleSimplex M K
  rw [poissonTriangleCell_volume_real]
  apply (Real.sqrt_le_iff).2
  refine ⟨Metric.diam_nonneg, ?_⟩
  have h := (proposition_1_14 P).2
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one (poissonTriangleMinAngle P))
    (div_nonneg (sq_nonneg (poissonTriangleSize P)) (by norm_num : (0 : ℝ) ≤ 2))
  linarith only [h, hs]

section SideRecovery

variable {ΓD : Set V} (hΓD : MeasurableSet ΓD)
variable (gN : Lp ℝ 2 (M.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))
variable (U : ∀ J : M.elems, SobolevEuclidean 2 2 2 (M.Kopens J))

local notation "F" => triangulationCorrectionFaces M hΓD gN U K

/-- The cubic test controls the volume residual at its physical cell scale,
with an additional term for the component of mean zero. -/
theorem convectionTriangleCorrection_volume_bound {ε A κ : ℝ} (hε : 0 < ε)
    (hA : 0 ≤ A) (hκ : poissonTriangleSize (poissonTriangleSimplex M K) *
      ‖(M.linearPart K).symm.toContinuousLinearMap‖ ≤ κ)
    (r : Lp ℝ 2 μ[T]) {active : Finset (Fin 3)} {c : H[T]}
    (hc : IsLocalConvectionDiffusionCorrection ε r F
      (convectionTriangleCorrectionSpace M K active) c)
    (hshape : gradNorm q[none] ≤
      A * Real.sqrt (2 * volume.real (M.K K)) * ‖(M.linearPart K).symm.toContinuousLinearMap‖) :
    (poissonTriangleSize (poissonTriangleSimplex M K) / ε) * ‖r‖ ≤
      ((20 / 9) * A * Real.sqrt 2 * κ) * gradNorm c +
        (poissonTriangleSize (poissonTriangleSimplex M K) / ε) * elementResidualOscillation r := by
  let h := poissonTriangleSize (poissonTriangleSimplex M K)
  let a := volume.real (M.K K)
  let B := ‖(M.linearPart K).symm.toContinuousLinearMap‖
  let m := elementResidualMean r
  let p := Lp.const 2 μ[T] m
  have ha : 0 < a := area_pos M K
  have hs : 0 ≤ h := Metric.diam_nonneg
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hp : ‖p‖ = Real.sqrt a * |m| := by
    dsimp only [p]
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), measureReal_restrict_apply_univ,
      Real.norm_eq_abs, mul_comm]
    norm_num [Real.sqrt_eq_rpow, a]
  have htest := convectionTriangleCorrection_center_test M K hΓD gN U r active c hc
  change ε * Elliptic.dirichletForm T c q[none] = m * ((9 / 20) * a) at htest
  have hscaled : |m| * ((9 / 20) * a) ≤ ε * (gradNorm c * (A * Real.sqrt (2 * a) * B)) := by
    have heq := congrArg abs htest
    rw [abs_mul, abs_of_pos hε, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (9 / 20) * a)] at heq
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ((Elliptic.abs_dirichletForm_le T c q[none]).trans
      (mul_le_mul_of_nonneg_left hshape (gradNorm_nonneg c))) hε.le
  have hm : Real.sqrt a * |m| ≤ ε * (gradNorm c * ((20 / 9) * A * Real.sqrt 2 * B)) := by
    apply le_of_mul_le_mul_right ?_ hroot
    calc
      (Real.sqrt a * |m|) * Real.sqrt a = (20 / 9) * (|m| * ((9 / 20) * a)) := by
        rw [show (Real.sqrt a * |m|) * Real.sqrt a = (Real.sqrt a) ^ 2 * |m| by ring,
          Real.sq_sqrt ha.le]
        ring
      _ ≤ (20 / 9) * (ε * (gradNorm c * (A * Real.sqrt (2 * a) * B))) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ = (ε * (gradNorm c * ((20 / 9) * A * Real.sqrt 2 * B))) * Real.sqrt a := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  have hproj : (h / ε) * ‖p‖ ≤ ((20 / 9) * A * Real.sqrt 2 * κ) * gradNorm c := by
    rw [hp]
    calc
      _ ≤ (h / ε) * (ε * (gradNorm c * ((20 / 9) * A * Real.sqrt 2 * B))) :=
        mul_le_mul_of_nonneg_left hm (div_nonneg hs hε.le)
      _ = ((20 / 9) * A * Real.sqrt 2 * (h * B)) * gradNorm c := by
        field_simp [hε.ne']
      _ ≤ _ := by
        gcongr
        exact gradNorm_nonneg c
  change (h / ε) * ‖r‖ ≤ ((20 / 9) * A * Real.sqrt 2 * κ) * gradNorm c +
    (h / ε) * ‖r - p‖
  calc
    _ ≤ (h / ε) * (‖p‖ + ‖r - p‖) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hs hε.le)
      simpa only [add_sub_cancel] using norm_add_le p (r - p)
    _ ≤ _ := by rw [mul_add]; exact add_le_add hproj le_rfl


/-- On an active side the weighted residual is controlled by the gradient
of the solved correction and the unresolved arclength component. -/
theorem convectionTriangleCorrection_side_bound {ε A κ : ℝ} (hε : 0 < ε)
    (hA : 0 ≤ A) (hκ : poissonTriangleSize (poissonTriangleSimplex M K) *
      ‖(M.linearPart K).symm.toContinuousLinearMap‖ ≤ κ)
    (r : Lp ℝ 2 μ[T]) {active : Finset (Fin 3)} {c : H[T]}
    (hc : IsLocalConvectionDiffusionCorrection ε r F
      (convectionTriangleCorrectionSpace M K active) c)
    (a : Fin 3) (ha : a ∈ active) (hshape : gradNorm q[some a] ≤
      A * Real.sqrt (2 * volume.real (M.K K)) * ‖(M.linearPart K).symm.toContinuousLinearMap‖) :
    Real.sqrt ℓ[a] * ‖edgeResidual ((F).data a)‖ ≤
      (A * κ / Real.sqrt (8 / 15)) * gradNorm c +
        Real.sqrt ℓ[a] * convectionTriangleSideOscillation M K a (edgeResidual ((F).data a)) := by
  let s : Lp ℝ 2 λ[a] := edgeResidual ((F).data a)
  let b := convectionTriangleCorrectionEdgeTrace M K a q[some a]
  let L := Real.sqrt ℓ[a]
  let γ := Real.sqrt (8 / 15 : ℝ)
  let p := convectionTriangleSideProjection M K a s
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hγ : 0 < γ := Real.sqrt_pos.2 (by norm_num)
  have h := convectionTriangleCorrection_midpoint_test M K hΓD gN U hε r hc a ha
  have htest : ⟪s, b⟫_ℝ = -Elliptic.dirichletForm T c q[some a] := by
    change Elliptic.dirichletForm T c q[some a] = -⟪s, b⟫_ℝ at h
    linarith only [h]
  have hgrad : gradNorm q[some a] ≤ A * κ := by
    refine hshape.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (area_sqrt_le_size M K) (norm_nonneg _)).trans hκ) hA
  change L * ‖s‖ ≤ A * κ / γ * gradNorm c + L * ‖s - p‖
  have hp : L * ‖p‖ = |⟪s, b⟫_ℝ| / γ := convectionTriangleSideProjection_weight_eq M K a s
  calc
    L * ‖s‖ ≤ L * (‖p‖ + ‖s - p‖) := by
      apply mul_le_mul_of_nonneg_left _ hL
      simpa only [add_sub_cancel] using norm_add_le p (s - p)
    _ = (|⟪s, b⟫_ℝ| / γ) + L * ‖s - p‖ := by rw [mul_add, hp]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [htest, abs_neg]
      have hc' := (Elliptic.abs_dirichletForm_le T c q[some a]).trans
        (mul_le_mul_of_nonneg_left hgrad (gradNorm_nonneg c))
      exact (div_le_div_of_nonneg_right hc' hγ.le).trans_eq (by ring)

private theorem sq_le_two_sq_add_two_sq {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y + z) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 :=
  (pow_le_pow_left₀ hx h 2).trans (by nlinarith only [sq_nonneg (y - z)])

/-- The cell and edge oscillations carry the same physical weights as the residual. -/
def convectionTriangleCorrectionOscillationSq {ε : ℝ} (r : Lp ℝ 2 μ[T]) : ℝ :=
  (poissonTriangleSize (poissonTriangleSimplex M K) / ε * elementResidualOscillation r) ^ 2 +
    ∑ a : Fin 3, poissonTriangleIncidenceLength M K a *
      convectionTriangleSideOscillation M K a (edgeResidual ((F).data a)) ^ 2

/-- The solved corrections control the physical weighted residual on a
minimum-angle family, with the untested cell and edge components included. -/
theorem exists_convectionTriangleCorrection_controls_weightedResidual {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω) {ΓD : Set V}
      (hΓD : MeasurableSet ΓD)
      (gN : Lp ℝ 2 (M.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))
      (U : ∀ J : M.elems, SobolevEuclidean 2 2 2 (M.Kopens J))
      (K : M.elems), θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K) →
      ∀ {ε : ℝ} (hε : 0 < ε) (r : Lp ℝ 2 μ[M.Kopens K]) (active : Finset (Fin 3)),
      let faces := triangulationCorrectionFaces M hΓD gN U K
      (∀ a ∉ active, edgeResidual (faces.data a) = 0) →
      (poissonTriangleSize (poissonTriangleSimplex M K) / ε * ‖r‖) ^ 2 +
          (∑ a : Fin 3, poissonTriangleIncidenceLength M K a * ‖edgeResidual (faces.data a)‖ ^ 2) ≤
        C * gradNorm (convectionTriangleCorrection M K hε r faces active) ^ 2 +
          2 * convectionTriangleCorrectionOscillationSq M K hΓD gN U (ε := ε) r := by
  obtain ⟨A, hA, hshape⟩ := exists_convectionTriangleCorrectionShapes_gradNorm_le
  let κ := 3 / Real.sin θ
  let B := (20 / 9) * A * Real.sqrt 2 * κ
  let D := A * κ / Real.sqrt (8 / 15)
  refine ⟨2 * B ^ 2 + 6 * D ^ 2, ?_, ?_⟩
  · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
    have hB : 0 < B := by dsimp [B, κ]; positivity
    positivity
  intro Ω M ΓD hΓD gN U K hangle ε hε r active faces hinactive
  let c := convectionTriangleCorrection M K hε r faces active
  let h := poissonTriangleSize (poissonTriangleSimplex M K)
  let osc := elementResidualOscillation r
  let σ (a : Fin 3) : Lp ℝ 2 (poissonTriangleIncidenceMeasure M K a) := edgeResidual (faces.data a)
  let ρ (a : Fin 3) := convectionTriangleSideOscillation M K a (σ a)
  have hc := convectionTriangleCorrection_spec M K hε r faces active
  have hκ := stokesTriangle_size_mul_inverseNorm_le K hθ hangle
  have hvol := convectionTriangleCorrection_volume_bound M K hΓD gN U hε hA.le hκ r hc
    ((hshape M K (convectionTriangleCorrectionBasis M K none)).1
      (convectionTriangleCorrectionBasis_fn M K none))
  have hv : (h / ε * ‖r‖) ^ 2 ≤ 2 * (B * gradNorm c) ^ 2 + 2 * (h / ε * osc) ^ 2 :=
    sq_le_two_sq_add_two_sq
      (mul_nonneg (div_nonneg (poissonTriangleCellSize_pos M K).le hε.le) (norm_nonneg _)) hvol
  have he (a : Fin 3) : poissonTriangleIncidenceLength M K a * ‖σ a‖ ^ 2 ≤
      2 * (D * gradNorm c) ^ 2 + 2 * (poissonTriangleIncidenceLength M K a * ρ a ^ 2) := by
    let L := poissonTriangleIncidenceLength M K a
    have hL : 0 ≤ L := (poissonTriangleIncidenceLength_pos M K a).le
    change L * ‖σ a‖ ^ 2 ≤ 2 * (D * gradNorm c) ^ 2 + 2 * (L * ρ a ^ 2)
    by_cases ha : a ∈ active
    · have hb := convectionTriangleCorrection_side_bound M K hΓD gN U hε hA.le hκ
        r hc a ha ((hshape M K (convectionTriangleCorrectionBasis M K (some a))).2 a
          (convectionTriangleCorrectionBasis_fn M K (some a)))
      have hb' : Real.sqrt L * ‖σ a‖ ≤ D * gradNorm c + Real.sqrt L * ρ a := by
        rw [show L = ‖K.val (a + 1) - K.val a‖ from dist_eq_norm' _ _]
        exact hb
      have hs := sq_le_two_sq_add_two_sq (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg _)) hb'
      simpa only [mul_pow, Real.sq_sqrt hL] using hs
    · have hz : σ a = 0 := hinactive _ ha
      simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
  change (h / ε * ‖r‖) ^ 2 +
      (∑ a : Fin 3, poissonTriangleIncidenceLength M K a * ‖σ a‖ ^ 2) ≤ _
  refine (add_le_add hv (Finset.sum_le_sum fun a _ => he a)).trans_eq ?_
  simp only [convectionTriangleCorrectionOscillationSq, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_pow, ← Finset.mul_sum, ρ, σ, h, osc, c, faces]
  ring


end SideRecovery

end

end ElmanSilvesterWathen.Chapter06
