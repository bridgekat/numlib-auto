/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Numlib.Approximation.Spline
import Numlib.Optimization.Constrained.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.FixedInequalityDirectionalStability

/-!
# Fixed-VI SBCQ and CRCQ do not imply stability in Theorem 5.3.11(b)

A flat constraint encodes a quadratic epigraph. The supporting halfspace gives
a multiplier at the isolated solution, but the Lagrangian Jacobian omits the
curvature of the quadratic epigraph.
-/

open AffineVI Bornology Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace
  Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)
private abbrev Multiplier := EuclideanSpace ℝ (Fin 2)

private noncomputable def axis (i : Fin 3) : Ambient := EuclideanSpace.single i 1
private noncomputable def coord (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

private theorem inner_axis (i : Fin 3) (w : Ambient) : inner ℝ (axis i) w = w i := by
  rw [axis, real_inner_comm, EuclideanSpace.inner_single_right]
  simp

private noncomputable def height (x : Ambient) : ℝ := (x 0 + x 1) ^ 2 / 2
private noncomputable def epigraphFunction (x : Ambient) : ℝ := height x - x 2

private noncomputable def rows : Fin 2 → Ambient → ℝ :=
  ![fun x => max (epigraphFunction x) 0 ^ 3, fun x => -(x 2)]

private noncomputable def field (x : Ambient) : Ambient :=
  (-(x 0) + x 1 + x 0 ^ 3) • axis 0 - x 0 • axis 1 + axis 2

private noncomputable def liftToGraph (u v : ℝ) : Ambient :=
  WithLp.toLp 2 ![u, v, (u + v) ^ 2 / 2]

private theorem liftToGraph_x (u v : ℝ) : liftToGraph u v 0 = u := rfl
private theorem liftToGraph_y (u v : ℝ) : liftToGraph u v 1 = v := rfl
private theorem liftToGraph_t (u v : ℝ) : liftToGraph u v 2 = (u + v) ^ 2 / 2 := rfl

private theorem feasible_iff_height {x : Ambient} :
    x ∈ inequalityFeasible rows ↔ height x ≤ x 2 := by
  change (∀ j, rows j x ≤ 0) ↔ height x ≤ x 2
  constructor
  · intro hx
    have h₀ := hx 0
    change max (height x - x 2) 0 ^ 3 ≤ 0 at h₀
    by_contra! hp
    have hm := lt_of_lt_of_le (sub_pos.mpr hp) (le_max_left (height x - x 2) 0)
    exact (pow_pos hm 3).not_ge h₀
  · intro hx j
    fin_cases j
    · change max (height x - x 2) 0 ^ 3 ≤ 0
      simp [max_eq_right (sub_nonpos.mpr hx)]
    · change -(x 2) ≤ 0
      exact neg_nonpos.mpr ((by unfold height; positivity : 0 ≤ height x).trans hx)

private theorem liftToGraph_feasible (u v : ℝ) : liftToGraph u v ∈ inequalityFeasible rows :=
  feasible_iff_height.mpr (by rw [height, liftToGraph_x, liftToGraph_y, liftToGraph_t])

private theorem liftToGraph_zero : liftToGraph 0 0 = 0 := by
  ext i
  fin_cases i
  · exact liftToGraph_x 0 0
  · exact liftToGraph_y 0 0
  · change liftToGraph 0 0 2 = 0
    rw [liftToGraph_t]
    norm_num

private theorem height_contDiff : ContDiff ℝ 2 height :=
  (((coord 0).contDiff.add (coord 1).contDiff).pow 2).div_const 2

private theorem epigraphFunction_contDiff : ContDiff ℝ 2 epigraphFunction :=
  height_contDiff.sub (coord 2).contDiff

private theorem rows_contDiff (j : Fin 2) : ContDiff ℝ 2 (rows j) := by
  fin_cases j
  · have hp : ContDiff ℝ 2 (fun s : ℝ => max s 0 ^ 3) := by
      simpa using Spline.contDiff_max_sub_pow 0 2
    exact hp.comp epigraphFunction_contDiff
  · exact (coord 2).contDiff.neg

private theorem rows_convex (j : Fin 2) : ConvexOn ℝ univ (rows j) := by
  have hE : ConvexOn ℝ univ epigraphFunction := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [epigraphFunction, height, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs : (a * (x 0 + x 1) + b * (y 0 + y 1)) ^ 2 +
        (a * b) * (x 0 + x 1 - (y 0 + y 1)) ^ 2 =
        (a + b) * (a * (x 0 + x 1) ^ 2 + b * (y 0 + y 1) ^ 2) := by ring
    rw [hab, one_mul] at hs
    nlinarith only [hs, mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (x 0 + x 1 - (y 0 + y 1)))]
  fin_cases j
  · change ConvexOn ℝ univ (fun x => max (epigraphFunction x) 0 ^ 3)
    have hm : ConvexOn ℝ univ (fun x => max (epigraphFunction x) 0) :=
      hE.sup (convexOn_const 0 convex_univ)
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have hp : ConvexOn ℝ (Ici 0) (fun t : ℝ => t ^ 3) := convexOn_pow 3
    have h := hm.2 hx hy ha hb hab
    have hx' : max (epigraphFunction x) 0 ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_max_right _ _)
    have hy' : max (epigraphFunction y) 0 ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_max_right _ _)
    exact (pow_le_pow_left₀ (le_max_right _ _) h 3).trans (hp.2 hx' hy' ha hb hab)
  · change ConvexOn ℝ univ (fun x : Ambient => -(x 2))
    exact (-(coord 2)).toLinearMap.convexOn convex_univ

private theorem field_contDiff : ContDiff ℝ 1 field :=
  (((((coord 0).contDiff.neg.add (coord 1).contDiff).add ((coord 0).contDiff.pow 3)).smul
    contDiff_const).sub ((coord 0).contDiff.smul contDiff_const)).add contDiff_const

private theorem field_zero : field 0 = axis 2 := by
  simp [field]

private theorem row_zero_gradient_of_mem {x : Ambient} (hx : x ∈ inequalityFeasible rows) :
    gradient (rows 0) x = 0 := by
  have h := Spline.hasDerivAt_max_sub_pow 0 1 (epigraphFunction x)
  have hq : epigraphFunction x ≤ 0 := sub_nonpos.mpr (feasible_iff_height.mp hx)
  have hf := (epigraphFunction_contDiff.differentiable (by decide) x).hasFDerivAt
  have h := h.comp_hasFDerivAt x hf
  have he : fderiv ℝ (rows 0) x = 0 := by
    change fderiv ℝ ((fun t => max t 0 ^ 3) ∘ epigraphFunction) x = 0
    simpa [max_eq_right hq] using h.fderiv
  apply (toDual ℝ Ambient).injective
  rw [toDual_gradient, he, map_zero]

private theorem row_one_gradient (x : Ambient) : gradient (rows 1) x = -axis 2 := by
  change gradient (-(coord 2)) x = -axis 2
  apply (toDual ℝ Ambient).injective
  ext w
  rw [toDual_gradient, (-(coord 2)).hasFDerivAt.fderiv]
  simp [coord, toDual_apply_apply, inner_axis]

private theorem rows_crcq : IsInequalityCRCQPoint rows (0 : Ambient) := by
  have hfeas : (0 : Ambient) ∈ inequalityFeasible rows := by
    rw [← liftToGraph_zero]
    exact liftToGraph_feasible 0 0
  refine ⟨hfeas, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx J _
  have he (j : Fin 2) : gradient (rows j) x = gradient (rows j) 0 := by
    fin_cases j
    · change gradient (rows 0) x = gradient (rows 0) 0
      rw [row_zero_gradient_of_mem hx, row_zero_gradient_of_mem hfeas]
    · change gradient (rows 1) x = gradient (rows 1) 0
      simp only [row_one_gradient]
  have hr : (fun j : J => gradient (rows j) x) = fun j : J => gradient (rows j) 0 :=
    funext fun j => he j
  rw [hr]

private theorem field_vi_iff (p : Ambient) :
    IsVariationalInequalitySolution field 0 0 (inequalityFeasible rows) p ↔ p = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hp, hVI⟩
    have ht : height p = p 2 := le_antisymm (feasible_iff_height.mp hp) (by
      have h := hVI (liftToGraph (p 0) (p 1)) (liftToGraph_feasible _ _)
      simpa [field, inner_add_left, inner_sub_left, real_inner_smul_left, inner_axis,
        PiLp.sub_apply, liftToGraph_x, liftToGraph_y, liftToGraph_t, height] using h)
    have h₀ (s : ℝ) : 0 ≤ s * (2 * p 1 + p 0 ^ 3) + s ^ 2 / 2 := by
      have h := hVI (liftToGraph (p 0 + s) (p 1)) (liftToGraph_feasible _ _)
      simp only [field, inner_add_left, inner_sub_left, real_inner_smul_left, inner_axis,
        PiLp.sub_apply, liftToGraph_x, liftToGraph_y, liftToGraph_t, ← ht, height] at h
      convert h using 1
      ring
    have h₁ (s : ℝ) : 0 ≤ s * p 1 + s ^ 2 / 2 := by
      have h := hVI (liftToGraph (p 0) (p 1 + s)) (liftToGraph_feasible _ _)
      simp only [field, inner_add_left, inner_sub_left, real_inner_smul_left, inner_axis,
        PiLp.sub_apply, liftToGraph_x, liftToGraph_y, liftToGraph_t, ← ht, height] at h
      convert h using 1
      ring
    have hy : p 1 = 0 := by nlinarith only [h₁ (-(p 1)), sq_nonneg (p 1)]
    have hx3 : p 0 ^ 3 = 0 := by
      specialize h₀ (-(p 0 ^ 3))
      rw [hy, mul_zero, zero_add] at h₀
      nlinarith only [h₀, sq_nonneg (p 0 ^ 3)]
    have hx : p 0 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hx3
    have hz : p 2 = 0 := by rw [← ht, height, hx, hy]; norm_num
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · rintro rfl
    refine ⟨by rw [← liftToGraph_zero]; exact liftToGraph_feasible 0 0, fun y hy => ?_⟩
    rw [field_zero, sub_zero, inner_axis]
    exact (by unfold height; positivity : 0 ≤ height y).trans (feasible_iff_height.mp hy)

private noncomputable def multiplier : Multiplier := WithLp.toLp 2 ![0, 1]

private theorem multiplier_zero : multiplier 0 = 0 := rfl
private theorem multiplier_one : multiplier 1 = 1 := rfl

private theorem multiplier_nonneg (i : Fin 2) : 0 ≤ multiplier i := by
  fin_cases i
  · exact le_rfl
  · exact zero_le_one

private theorem multiplier_stationarity (x : Ambient) :
    ∑ i, multiplier i • gradient (rows i) x = -axis 2 := by
  simp [Fin.sum_univ_two, multiplier_zero, multiplier_one, row_one_gradient]

private theorem rows_zero (i : Fin 2) : rows i 0 = 0 := by
  fin_cases i
  · change max (epigraphFunction 0) 0 ^ 3 = 0
    norm_num [epigraphFunction, height]
  · change -(WithLp.ofLp (0 : Ambient) 2) = 0
    simp

private theorem hfeasible :
    feasible (fun (_ : Fin 0) (_ : Ambient) => 0) rows = inequalityFeasible rows := by
  ext x
  simp [mem_feasible, inequalityFeasible]

private theorem fixed_sbcq :
    HasFixedVISBCQAt field (fun (_ : Fin 0) (_ : Ambient) => 0) rows 0 := by
  refine ⟨by rw [hfeasible]; exact (field_vi_iff 0).mpr rfl, fun u hu _ => ?_⟩
  let a : (Fin 0 → ℝ) × (Fin 2 → ℝ) := (0, fun i => multiplier i)
  have hKKT : IsVIKKTPoint field (fun (_ : Fin 0) (_ : Ambient) => 0) rows 0 a.1 a.2 := by
    rw [isVIKKTPoint_iff]
    refine ⟨?_, ?_, multiplier_nonneg, fun i => by rw [rows_zero, mul_zero]⟩
    · rw [hfeasible, ← liftToGraph_zero]
      exact liftToGraph_feasible 0 0
    · simp only [a, vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        multiplier_stationarity, field_zero, add_neg_cancel]
  refine ⟨fun _ => a, by rw [range_const]; exact isBounded_singleton, ?_⟩
  apply Eventually.of_forall
  intro k
  have hk := hu k
  rw [hfeasible, field_vi_iff] at hk
  simpa only [hk] using hKKT

private theorem multiplier_mem :
    multiplier ∈ inequalityMultiplierSet (activeSet rows 0)
      (fun j => gradient (rows j) 0) (field 0) := by
  refine ⟨multiplier_nonneg, fun j hj => ?_, ?_⟩
  · exact (hj (rows_zero j)).elim
  · rw [field_zero, multiplier_stationarity, add_neg_cancel]

private noncomputable def A : Ambient →L[ℝ] Ambient :=
  (-(coord 0) + coord 1).smulRight (axis 0) - (coord 0).smulRight (axis 1)

private theorem field_fderiv : fderiv ℝ field 0 = A := by
  have h₀ := (coord 0).hasFDerivAt (x := (0 : Ambient))
  have h₁ := (coord 1).hasFDerivAt (x := (0 : Ambient))
  have hcube := h₀.pow 3
  have hc : HasFDerivAt (fun x : Ambient => x 0 ^ 3) (0 : Ambient →L[ℝ] ℝ) 0 := by
    simpa [coord] using hcube
  have h := ((((h₀.neg.add h₁).add hc).smul_const (axis 0)).sub
    (h₀.smul_const (axis 1))).add_const (axis 2)
  have hF : HasFDerivAt field A (0 : Ambient) := by
    convert h using 1
    · funext x
      simp only [field, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, coord, PiLp.proj_apply]
    · simp only [A, add_zero]
  exact hF.fderiv

private theorem multiplier_expected_metric :
    projectionNewtonMetric rows Finset.univ 0 (WithLp.toLp 2 fun i => multiplier i) = 1 := by
  change LinearMap.id + ∑ j : (Finset.univ : Finset (Fin 2)),
    multiplier j • (Optimization.hessianOperator (rows j) 0).toLinearMap = 1
  rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
    (fun j => multiplier j • (Optimization.hessianOperator (rows j) 0).toLinearMap),
    Fin.sum_univ_two]
  have hessian : Optimization.hessianOperator (rows 1) (0 : Ambient) = 0 := by
    unfold Optimization.hessianOperator
    rw [show gradient (rows 1) = fun _ => -axis 2 from funext row_one_gradient]
    have hh : HasFDerivAt (fun _ : Ambient => -axis 2) (0 : Ambient →L[ℝ] Ambient)
        (0 : Ambient) := hasFDerivAt_const (-axis 2) 0
    exact hh.fderiv
  simp [multiplier_zero, multiplier_one, hessian]
  rfl

private theorem lagrangian_derivative :
    (fixedInequalityLagrangianJacobian field rows 0 multiplier).toEuclideanLin = A.toLinearMap := by
  rw [fixedInequalityLagrangianJacobian, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix]
  simp_rw [multiplier_stationarity]
  rw [((field_contDiff.differentiable one_ne_zero 0).hasFDerivAt.add_const
    (-axis 2)).fderiv, field_fderiv]

private theorem critical_iff_horizontal {v : Ambient} :
    v ∈ criticalConeAt (inequalityFeasible rows) 0 (-field 0) ↔ v 2 = 0 := by
  rw [mem_criticalConeAt, field_zero, inner_neg_right, real_inner_comm, inner_axis, neg_eq_zero]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let y (k : ℕ) := r k • v + (r k ^ 2 * height v) • axis 2
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfeas (k : ℕ) : y k ∈ inequalityFeasible rows := by
    apply feasible_iff_height.mpr
    simp [height, y, hv, axis, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
    ring_nf
    rfl
  have hy : Tendsto y atTop (𝓝 (0 : Ambient)) := by
    have h₁ := hlim.smul (tendsto_const_nhds (x := v))
    have h₂ := ((hlim.pow 2).mul_const (height v)).smul (tendsto_const_nhds (x := axis 2))
    simpa only [y, zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
      using h₁.add h₂
  have hd : Tendsto (fun k => (r k)⁻¹ • y k) atTop (𝓝 v) := by
    have ht := (hlim.mul_const (height v)).smul (tendsto_const_nhds (x := axis 2))
    have he := (tendsto_const_nhds (x := v)).add ht
    simp only [zero_mul, zero_smul, add_zero] at he
    apply he.congr'
    exact Eventually.of_forall fun k => by
      change v + (r k * height v) • axis 2 = (r k)⁻¹ • y k
      dsimp only [y]
      rw [smul_add, inv_smul_smul₀ (hr k).ne', smul_smul]
      congr 2
      field_simp
  exact mem_tangentConeAt_of_seq atTop
    (fun k => (⟨(r k)⁻¹, inv_nonneg.mpr (hr k).le⟩ : ℝ≥0)) y hy
    (Eventually.of_forall fun k => by rw [zero_add]; exact hfeas k) hd

private theorem shifted_rzero (τ : ℝ) :
    IsRZero (criticalConeAt (inequalityFeasible rows) 0 (-field 0))
      (A.toLinearMap + τ • 1) := by
  let C := criticalConeAt (inequalityFeasible rows) 0 (-field 0)
  let B := A.toLinearMap + τ • (1 : Ambient →ₗ[ℝ] Ambient)
  have hrays : rayDirections C = C := by
    ext x
    rw [show x ∈ C ↔ x 2 = 0 from critical_iff_horizontal]
    constructor
    · rintro ⟨y, hy⟩
      have h0 : y 2 = 0 := critical_iff_horizontal.mp
        (by simpa only [zero_smul, add_zero] using hy 0 le_rfl)
      have h1 : (y + x) 2 = 0 := critical_iff_horizontal.mp
        (by simpa only [one_smul] using hy 1 zero_le_one)
      simpa [PiLp.add_apply, h0] using h1
    · intro hx
      refine ⟨0, fun t _ => critical_iff_horizontal.mpr ?_⟩
      simp [PiLp.smul_apply, hx]
  change AffineVI.kernel C B = {0}
  ext x
  simp only [AffineVI.kernel, mem_ofPred_eq, hrays, mem_singleton_iff,
    isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, hVI⟩
    have hz : x 2 = 0 := critical_iff_horizontal.mp hx
    have hB (i : Fin 3) (hi : i ≠ 2) : B x i = 0 := by
      have hp : x + axis i ∈ C := critical_iff_horizontal.mpr (by
        simp [PiLp.add_apply, hz, axis, EuclideanSpace.single, hi.symm])
      have hm : x - axis i ∈ C := critical_iff_horizontal.mpr (by
        simp [PiLp.sub_apply, hz, axis, EuclideanSpace.single, hi.symm])
      have hpos := hVI (x + axis i) hp
      have hneg := hVI (x - axis i) hm
      rw [add_sub_cancel_left, real_inner_comm (axis i) (B x), inner_axis] at hpos
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_comm (axis i) (B x), inner_axis] at hneg
      exact le_antisymm (neg_nonneg.mp hneg) hpos
    have h0 : (τ - 1) * x 0 + x 1 = 0 := by
      have h := hB 0 (by decide)
      simp [B, A, coord, axis, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, EuclideanSpace.single] at h
      linarith
    have h1 : -(x 0) + τ * x 1 = 0 := by
      have h := hB 1 (by decide)
      simpa [B, A, coord, axis, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, EuclideanSpace.single] using h
    have he : (τ ^ 2 - τ + 1) * x 0 = 0 := by linear_combination τ * h0 - h1
    have ht : 0 < τ ^ 2 - τ + 1 := by nlinarith [sq_nonneg (τ - 1 / 2)]
    have hx0 := (mul_eq_zero.mp he).resolve_left ht.ne'
    have hx1 : x 1 = 0 := by simpa [hx0] using h0
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hz
  · rintro rfl
    exact ⟨critical_iff_horizontal.mpr rfl, fun y _ => by simp⟩

private theorem shifted_arc_solution (s : ℝ) :
    IsVariationalInequalitySolution (fun x => (-(s ^ 3)) • axis 0 + field x)
      0 0 (inequalityFeasible rows) (liftToGraph s 0) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨liftToGraph_feasible _ _, fun y hy => ?_⟩
  have ht := feasible_iff_height.mp hy
  simp only [field, inner_add_left, inner_sub_left, real_inner_smul_left, inner_axis,
    PiLp.sub_apply, liftToGraph_x, liftToGraph_y, liftToGraph_t, add_zero, sub_zero]
  unfold height at ht
  nlinarith only [ht, sq_nonneg (y 0 + y 1 - s)]

private theorem not_semistable : ¬ IsVISemistableSolution (inequalityFeasible rows) field 0 := by
  intro h
  obtain ⟨_, c, _, R, hR, ε, hε, hbound⟩ :=
    (isVISemistableSolution_iff_isVISemiregularSolution field_contDiff.continuous).mp h
  let q (s : ℝ) := (-(s ^ 3)) • axis 0
  have hq : Continuous q := ((continuous_id.pow 3).neg).smul continuous_const
  have hq0 : q 0 = 0 := by simp [q]
  have hclose : ∀ᶠ s : ℝ in 𝓝 0, ‖q s‖ < ε := by
    have he : ‖q 0‖ < ε := by simpa [hq0] using hε
    exact Tendsto.eventually (f := fun s => ‖q s‖) (hq.continuousAt (x := 0)).norm
      (gt_mem_nhds he)
  have hgraph : Continuous (fun s => liftToGraph s 0) := by
    fun_prop [liftToGraph]
  have hgraph0 : ∀ᶠ s : ℝ in 𝓝 0, liftToGraph s 0 ∈ ball 0 R := by
    apply hgraph.continuousAt (x := 0)
    change ball 0 R ∈ 𝓝 (liftToGraph 0 0)
    rw [liftToGraph_zero]
    exact ball_mem_nhds _ hR
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, c * s ^ 2 < 1 := by
    have hcs : Continuous (fun s : ℝ => c * s ^ 2) := continuous_const.mul (continuous_id.pow 2)
    exact Tendsto.eventually (f := fun s : ℝ => c * s ^ 2) (hcs.continuousAt (x := 0))
      (gt_mem_nhds (by norm_num : c * (0 : ℝ) ^ 2 < 1))
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, ⟨hqε, hxR, hc⟩, hs⟩ :=
    ((hclose.and (hgraph0.and hsmall)).filter_mono nhdsWithin_le_nhds |>.and hpos).exists
  have hb := hbound (q s) hqε (liftToGraph s 0) hxR (shifted_arc_solution s)
  have hproj : s ≤ ‖liftToGraph s 0‖ := by
    have h := PiLp.norm_apply_le (liftToGraph s 0) (0 : Fin 3)
    simpa only [liftToGraph_x, Real.norm_eq_abs, abs_of_pos hs] using h
  have hn : ‖q s‖ = s ^ 3 := by
    simp [q, norm_smul, axis, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos hs]
  rw [sub_zero, hn] at hb
  have hineq := hproj.trans hb
  have := mul_lt_mul_of_pos_right hc hs
  nlinarith only [hineq, this]

/-- In **Theorem 5.3.11(b)** of [facchinei2003finite], fixed-VI SBCQ and
feasible-relative CRCQ allow a flat constraint that hides curvature from
every shifted test using the supporting halfspace multiplier. The isolated
solution in this example fails even semistability. -/
theorem counterexample_5_3_11_b_fixed_sbcq :
    ∃ (F : Ambient → Ambient) (g : Fin 2 → Ambient → ℝ),
      ContDiff ℝ 1 F ∧ (∀ j, ContDiff ℝ 2 (g j) ∧ ConvexOn ℝ univ (g j)) ∧
      HasFixedVISBCQAt F (fun (_ : Fin 0) (_ : Ambient) => 0) g 0 ∧
      IsInequalityCRCQPoint g 0 ∧
      (∀ τ ≥ (0 : ℝ), ∃ ell ∈ inequalityMultiplierSet (activeSet g 0)
          (fun j => gradient (g j) 0) (F 0),
        IsRZero (criticalConeAt (inequalityFeasible g) 0 (-F 0))
          ((fixedInequalityLagrangianJacobian F g 0 ell).toEuclideanLin +
            τ • projectionNewtonMetric g Finset.univ 0 (WithLp.toLp 2 fun j => ell j))) ∧
      ¬ IsVISemistableSolution (inequalityFeasible g) F 0 := by
  refine ⟨field, rows, field_contDiff, fun j => ⟨rows_contDiff j, rows_convex j⟩,
    fixed_sbcq, rows_crcq, fun τ _ => ⟨multiplier, multiplier_mem, ?_⟩, not_semistable⟩
  rw [lagrangian_derivative, multiplier_expected_metric]
  exact shifted_rzero τ

end FacchineiPang.Chapter05
