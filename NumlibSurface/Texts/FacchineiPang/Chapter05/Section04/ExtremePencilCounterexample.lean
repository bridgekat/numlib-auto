/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionMinimax
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# Extreme-multiplier regularity does not guarantee isolated VI solutions
-/

open AffineVI Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace
  Metric Optimization Set Topology
open scoped RealInnerProductSpace

private noncomputable def emptyAffineConstraints (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Fin 0 → V →ᵃ[ℝ] ℝ := fun _ => 0

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 4)

private noncomputable def e (i : Fin 4) : E := EuclideanSpace.single i 1
private def σ (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def a (b : Bool) : E →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + σ b • EuclideanSpace.proj 1

private noncomputable def c (b : Bool) (u : E) : ℝ :=
  (a b u) ^ 2 / 2 + (u 2) ^ 2 / 2 - u 3

private noncomputable def H (b : Bool) : E →L[ℝ] E :=
  (a b).smulRight (e 0 + σ b • e 1) + (EuclideanSpace.proj 2).smulRight (e 2)

private noncomputable def A : E →L[ℝ] E :=
  (EuclideanSpace.proj 0).smulRight (-e 0) +
    (EuclideanSpace.proj 1).smulRight ((-2 : ℝ) • e 1 + (2 : ℝ) • e 2) +
    (EuclideanSpace.proj 2).smulRight ((-2 : ℝ) • e 1 + (-2 : ℝ) • e 2)

private noncomputable def F (u : E) : E := A u + e 3

private theorem e_coord (i j : Fin 4) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

private theorem c_smooth (b : Bool) : ContDiff ℝ 2 (c b) := by
  let P₂ : E →L[ℝ] ℝ := EuclideanSpace.proj 2
  let P₃ : E →L[ℝ] ℝ := EuclideanSpace.proj 3
  exact ((((a b).contDiff.pow 2).div_const 2).add
    ((P₂.contDiff.pow 2).div_const 2)).sub P₃.contDiff

private theorem c_convex (b : Bool) : ConvexOn ℝ univ (c b) := by
  refine ⟨convex_univ, fun x _ y _ r s hr hs hrs => ?_⟩
  have h1 := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (a b x - a b y))
  have h2 := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x 2 - y 2))
  simp only [c, map_add, map_smul, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hx : (r * a b x + s * a b y) ^ 2 =
      r * (a b x) ^ 2 + s * (a b y) ^ 2 - r * s * (a b x - a b y) ^ 2 := by
    have he : s = 1 - r := by linarith only [hrs]
    rw [he]
    ring
  have hy : (r * x 2 + s * y 2) ^ 2 =
      r * (x 2) ^ 2 + s * (y 2) ^ 2 - r * s * (x 2 - y 2) ^ 2 := by
    have he : s = 1 - r := by linarith only [hrs]
    rw [he]
    ring
  rw [hx, hy]
  linarith only [h1, h2]

private theorem gradient_c (b : Bool) (u : E) : gradient (c b) u = H b u - e 3 := by
  let P₂ : E →L[ℝ] ℝ := EuclideanSpace.proj 2
  let P₃ : E →L[ℝ] ℝ := EuclideanSpace.proj 3
  have h : HasFDerivAt (c b) ((a b u) • a b + (u 2) • P₂ - P₃) u := by
    have ha := (((a b).hasFDerivAt (x := u)).pow 2).mul_const (2 : ℝ)⁻¹
    have h₂ := ((P₂.hasFDerivAt (x := u)).pow 2).mul_const (2 : ℝ)⁻¹
    convert (ha.add h₂).sub (P₃.hasFDerivAt (x := u)) using 1
    · funext v
      simp only [c, div_eq_mul_inv, Pi.sub_apply, Pi.add_apply]
      rfl
    · ext v
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, P₂, P₃]
      have hP (i : Fin 4) (w : E) : (EuclideanSpace.proj i) w = w i := rfl
      norm_num [hP, smul_eq_mul]
      ring
  apply (toDual ℝ E).injective
  rw [gradient, h.fderiv, LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp only [toDual_apply_apply, H, e, a, sub_apply, add_apply, smul_apply,
    smulRight_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial]
  change (u 0 + σ b * u 1) * (v 0 + σ b * v 1) + u 2 * v 2 - v 3 =
    (u 0 + σ b * u 1) * ((1 : ℝ) * v 0 + σ b * (1 * v 1)) + u 2 * (1 * v 2) - 1 * v 3
  ring

private theorem hessian_c (b : Bool) :
    hessianOperator (c b) (0 : E) = H b := by
  have h := hasFDerivAt_gradient_hessianOperator (c_smooth b).contDiffAt
    (x := (0 : E))
  rw [show gradient (c b) = fun u => H b u - e 3 from funext (gradient_c b)] at h
  exact h.unique ((H b).hasFDerivAt.sub_const (e 3))

private theorem gradient_zero (b : Bool) : gradient (c b) (0 : E) = -e 3 := by
  rw [gradient_c, map_zero, zero_sub]

private theorem c_zero (b : Bool) : c b 0 = 0 := by simp [c]
private theorem F_zero : F 0 = e 3 := by simp [F]

private theorem mfcq_c :
    IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) c (0 : E) := by
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨⟨fun i => i.elim0, fun j => (c_zero j).le⟩, linearIndependent_empty_type,
    e 3, fun i => i.elim0, fun j _ => ?_⟩
  rw [← inner_gradient_left, gradient_zero, inner_neg_left, e, EuclideanSpace.inner_single_left,
    conj_trivial]
  norm_num [PiLp.single_apply]

private theorem critical_c :
    criticalConeAt (inequalityFeasible c) 0 (-F 0) = {u : E | u 3 = 0} := by
  unfold criticalConeAt
  rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint
    (fun j => (c_smooth j).differentiable (by decide) 0) mfcq_c]
  ext u
  constructor
  · intro hu
    have hh : ⟪u, -F 0⟫ = 0 := hu.2
    rw [F_zero, inner_neg_right, neg_eq_zero, real_inner_comm, e,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul] at hh
    exact hh
  · intro hu
    have hh : u 3 = 0 := hu
    refine ⟨fun b _ => ?_, ?_⟩
    · rw [← inner_gradient_left, gradient_zero, inner_neg_left, e,
        EuclideanSpace.inner_single_left, conj_trivial, hh, mul_zero, neg_zero]
    · change inner ℝ u (-F 0) = 0
      rw [F_zero, inner_neg_right, neg_eq_zero, real_inner_comm, e,
        EuclideanSpace.inner_single_left, conj_trivial, hh, mul_zero]

private theorem pencil_components (b : Bool) (τ : ℝ) (u : E) :
    let T := A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)
    (T u) 0 = 2 * τ * u 0 + σ b * (1 + τ) * u 1 ∧
    (T u) 1 = σ b * (1 + τ) * u 0 + (2 * τ - 1) * u 1 - 2 * u 2 ∧
    (T u) 2 = 2 * u 1 + (2 * τ - 1) * u 2 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, A, H, a, add_apply, smul_apply, smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e_coord]
  refine ⟨?_, ?_, ?_⟩ <;> cases b <;> simp [σ] <;> ring

private theorem pencil_kernel (b : Bool) (τ : ℝ) (hτ : 0 ≤ τ) (u : E)
    (hu₃ : u 3 = 0)
    (he₀ : ((A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)) u) 0 = 0)
    (he₁ : ((A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)) u) 1 = 0)
    (he₂ : ((A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)) u) 2 = 0) :
    u = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := pencil_components b τ u
  rw [he₀] at h₀
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hpos : 0 < 6 * τ ^ 3 - 11 * τ ^ 2 + 10 * τ + 1 := by
    have hQ : 0 < 6 * τ ^ 2 - 11 * τ + 10 := by nlinarith [sq_nonneg (12 * τ - 11)]
    nlinarith [mul_nonneg hτ hQ.le]
  have hprod : (6 * τ ^ 3 - 11 * τ ^ 2 + 10 * τ + 1) * u 0 = 0 := by
    cases b <;> simp only [σ, Bool.false_eq_true, ite_false, ite_true] at h₀ h₁ h₂
    · linear_combination -((2 * τ - 1)^2 + 4)*h₀ - (1+τ)*(2*τ-1)*h₁ - 2*(1+τ)*h₂
    · linear_combination -((2 * τ - 1)^2 + 4)*h₀ + (1+τ)*(2*τ-1)*h₁ + 2*(1+τ)*h₂
  have hu₀ := (mul_eq_zero.mp hprod).resolve_left hpos.ne'
  rw [hu₀, mul_zero, zero_add] at h₀
  have hb : σ b * (1 + τ) ≠ 0 := by
    cases b <;> simp [σ] <;> linarith only [hτ]
  have hu₁ := (mul_eq_zero.mp h₀.symm).resolve_left hb
  have hu₂ : u 2 = 0 := by rw [hu₀, hu₁] at h₁; linarith only [h₁]
  ext i
  fin_cases i
  · exact hu₀
  · exact hu₁
  · exact hu₂
  · exact hu₃

private theorem pencil_isRZero (b : Bool) (τ : ℝ) (hτ : 0 ≤ τ) :
    IsRZero (criticalConeAt (inequalityFeasible c) 0 (-F 0))
      (A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)) := by
  let Z := PointedCone.ofSubmodule (LinearMap.ker (EuclideanSpace.proj 3 : E →L[ℝ] ℝ).toLinearMap)
  have hZ : (Z : Set E) = {u : E | u 3 = 0} := rfl
  have hclosed : IsClosed (Z : Set E) :=
    isClosed_singleton.preimage (EuclideanSpace.proj 3 : E →L[ℝ] ℝ).continuous
  rw [critical_c, ← hZ]
  ext u
  simp only [AffineVI.kernel, rayDirections_coe_pointedCone Z hclosed, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · intro hu
    obtain ⟨huZ, huVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
    let T := A.toLinearMap + (H b).toLinearMap + τ • (1 + (H b).toLinearMap)
    have hu₃ : u 3 = 0 := huZ
    have hco (i : Fin 4) (hi : i ≠ 3) : (T u) i = 0 := by
      have he₃ : e i 3 = 0 := by
        have ht : ¬ (3 : Fin 4) = i := Ne.symm hi
        simp [e_coord, ht]
      have hp := huVI (u + e i) (show (u + e i) 3 = 0 by simp [hu₃, he₃])
      have hn := huVI (u - e i) (show (u - e i) 3 = 0 by simp [hu₃, he₃])
      simp only [add_sub_cancel_left, sub_sub_cancel_left, inner_neg_right, neg_nonneg] at hp hn
      rw [real_inner_comm, e, EuclideanSpace.inner_single_left, conj_trivial] at hp hn
      simpa only [one_mul] using le_antisymm hn hp
    exact pencil_kernel b τ hτ u hu₃ (hco 0 (by decide)) (hco 1 (by decide)) (hco 2 (by decide))
  · rintro rfl
    exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨Z.zero_mem, fun y _ => by simp⟩

private noncomputable def arc (t : ℝ) : E := t • e 0 + (t^2 / 2) • e 3

private theorem arc_solution (t : ℝ) :
    IsVariationalInequalitySolution F 0 0 (inequalityFeasible c) (arc t) := by
  have hu₀ : arc t 0 = t := by simp [arc, e_coord]
  have hu₁ : arc t 1 = 0 := by simp [arc, e_coord]
  have hu₂ : arc t 2 = 0 := by simp [arc, e_coord]
  have hu₃ : arc t 3 = t^2 / 2 := by simp [arc, e_coord]
  have hact (b : Bool) : c b (arc t) = 0 := by
    simp [c, a, hu₀, hu₁, hu₂, hu₃]
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨fun b => (hact b).le, fun y hy => ?_⟩
  have hstat : F (arc t) + (1 / 2 : ℝ) • gradient (c false) (arc t) +
      (1 / 2 : ℝ) • gradient (c true) (arc t) = 0 := by
    ext i
    simp only [F, gradient_c, A, H, a, add_apply, smul_apply, smulRight_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]
    fin_cases i <;> simp [σ, hu₀, hu₁, hu₂, e_coord] <;> ring
  have hi (b : Bool) : ⟪gradient (c b) (arc t), y - arc t⟫ ≤ 0 := by
    have hle := le_add_of_hasFDerivAt_of_convexOn isOpen_univ (c_convex b) (mem_univ (arc t))
      ((c_smooth b).differentiable (by decide) _).hasFDerivAt (mem_univ y)
    rw [hact b, zero_add, ← inner_gradient_left] at hle
    exact hle.trans (hy b)
  have he := congrArg (fun v : E => ⟪v, y - arc t⟫) hstat
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at he
  linarith only [he, hi true, hi false]

private theorem extreme_multiplier_pencil (ell : EuclideanSpace ℝ Bool)
    (hext : ell ∈ extremePoints ℝ
      (inequalityMultiplierSet (activeSet c 0) (fun b => gradient (c b) 0) (F 0))) :
    ∀ τ ≥ (0 : ℝ), IsRZero (criticalConeAt (inequalityFeasible c) 0 (-F 0))
      ((fderiv ℝ (fun u => F u + ∑ b, ell b • gradient (c b) u) 0).toLinearMap +
        τ • projectionNewtonMetric c Finset.univ 0 (WithLp.toLp 2 fun i => ell i)) := by
  classical
  have he := (mem_extremePoints_inequalityMultiplierSet_iff _ _ _ _).mp hext
  have hsum : ell false + ell true = 1 := by
    have hb := congrArg (fun u : E => u 3) he.1.2.2
    have ht : e 3 3 = 1 := by simp [e_coord]
    simp only [F_zero, gradient_zero, Fintype.sum_bool, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.neg_apply, PiLp.zero_apply, ht] at hb
    linarith only [hb]
  have hzero : ell false = 0 ∨ ell true = 0 := by
    by_contra! he'
    let i : multiplierSupport ell := ⟨false, mem_multiplierSupport.mpr he'.1⟩
    let j : multiplierSupport ell := ⟨true, mem_multiplierSupport.mpr he'.2⟩
    have hn : (i : Bool) = (j : Bool) := congrArg Subtype.val
      (he.2.injective ((gradient_zero false).trans (gradient_zero true).symm))
    exact Bool.false_ne_true hn
  have hdF : HasFDerivAt F A (0 : E) := A.hasFDerivAt.add_const (e 3)
  have hJac :
      (fderiv ℝ (fun u => F u + ∑ b, ell b • gradient (c b) u) 0).toLinearMap =
        A.toLinearMap + projectionNewtonMetric c Finset.univ 0
          (WithLp.toLp 2 fun i => ell i) - 1 := by
    have heq := fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      hdF.differentiableAt (fun j => (c_smooth j).contDiffAt) (fun j => ell j)
    rwa [hdF.fderiv] at heq
  obtain ⟨b, hother, hone⟩ : ∃ b : Bool, ell (!b) = 0 ∧ ell b = 1 := by
    rcases hzero with hz | hz
    · exact ⟨true, hz, by linarith only [hsum, hz]⟩
    · exact ⟨false, hz, by linarith only [hsum, hz]⟩
  have hMetric :
      projectionNewtonMetric c Finset.univ 0 (WithLp.toLp 2 fun i => ell i) =
        1 + (H b).toLinearMap := by
    change LinearMap.id + ∑ j : (Finset.univ : Finset Bool), ell j •
      (hessianOperator (c j) 0).toLinearMap = 1 + (H b).toLinearMap
    have hEq := Finset.sum_coe_sort (Finset.univ : Finset Bool)
      (fun j => ell j • (hessianOperator (c j) 0).toLinearMap)
    calc
      _ = LinearMap.id + ∑ j : Bool, ell j • (hessianOperator (c j) 0).toLinearMap :=
        congrArg (fun V : E →ₗ[ℝ] E => LinearMap.id + V) hEq
      _ = _ := by
        change (1 : E →ₗ[ℝ] E) + ∑ j : Bool, ell j •
          (hessianOperator (c j) 0).toLinearMap = 1 + (H b).toLinearMap
        simp only [hessian_c, Fintype.sum_bool]
        cases b <;> simp_all
  intro τ hτ
  rw [hJac, hMetric, show A.toLinearMap + (1 + (H b).toLinearMap) - 1 =
    A.toLinearMap + (H b).toLinearMap by abel]
  exact pencil_isRZero b τ hτ

/-- The extreme-multiplier (R_0) condition in **Theorem 5.4.4** of
[facchinei2003finite] permits nonisolated solutions, even for a constant
smooth convex inequality VI. -/
theorem counterexample_5_4_4_extreme_pencil :
    ∃ (g : Bool → E → ℝ) (J : E → E),
      (∀ b, ContDiff ℝ 2 (g b) ∧ ConvexOn ℝ univ (g b)) ∧ ContDiff ℝ 1 J ∧
      IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g (0 : E) ∧
      IsVariationalInequalitySolution J 0 0 (inequalityFeasible g) 0 ∧
      (∀ ell ∈ extremePoints ℝ
        (inequalityMultiplierSet (activeSet g 0) (fun b => gradient (g b) 0) (J 0)),
        ∀ τ ≥ (0 : ℝ), IsRZero (criticalConeAt (inequalityFeasible g) 0 (-J 0))
          ((fderiv ℝ (fun u => J u + ∑ b, ell b • gradient (g b) u) 0).toLinearMap +
            τ • projectionNewtonMetric g Finset.univ 0 (WithLp.toLp 2 fun i => ell i))) ∧
      ∀ N ∈ 𝓝 (0 : E), ∃ y ∈ N, y ≠ 0 ∧ IsVariationalInequalitySolution J 0 0
        (inequalityFeasible g) y := by
  have h0 : arc 0 = 0 := by simp [arc]
  refine ⟨c, F, fun b => ⟨c_smooth b, c_convex b⟩, A.contDiff.add contDiff_const, mfcq_c,
    h0 ▸ arc_solution 0, fun _ he => extreme_multiplier_pencil _ he, ?_⟩
  intro N hN
  have hc : Continuous arc :=
    (continuous_id.smul continuous_const).add
      ((continuous_id.pow 2 |>.div_const 2).smul continuous_const)
  have ht : Tendsto arc (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htN, htP⟩ := ((ht.eventually hN).and self_mem_nhdsWithin).exists
  refine ⟨arc t, htN, ?_, arc_solution t⟩
  intro he
  exact (show 0 < t from htP).ne' (by
    simpa [arc, e_coord] using congrArg (fun u : E => u 0) he)


set_option maxHeartbeats 1200000 in
-- The projection qualification and the directional normal model are both verified for the example.
/-- The same pencil gives counterexamples to **Lemma 5.3.9** and
**Theorem 5.3.11(a)** of [facchinei2003finite]. The projector satisfies
SBCQ and the directional normal map has a nonzero zero. -/
theorem counterexample_5_3_9_and_5_3_11_a :
    ∃ (g : Bool → E → ℝ) (J : E → E),
      (∀ b, ContDiff ℝ 2 (g b) ∧ ConvexOn ℝ univ (g b)) ∧ ContDiff ℝ 1 J ∧
      IsVariationalInequalitySolution J 0 0 (inequalityFeasible g) 0 ∧
      Chapter04.HasProjectionSBCQAt (emptyAffineConstraints E) g (0 - J 0) ∧
      (∀ ell ∈ extremePoints ℝ
        (inequalityMultiplierSet (activeSet g 0) (fun b => gradient (g b) 0) (J 0)),
        ∀ τ ≥ (0 : ℝ), IsRZero (criticalConeAt (inequalityFeasible g) 0 (-J 0))
          ((fderiv ℝ (fun u => J u + ∑ b, ell b • gradient (g b) u) 0).toLinearMap +
            τ • projectionNewtonMetric g Finset.univ 0 (WithLp.toLp 2 fun i => ell i))) ∧
      (∃ D, HasBouligandDerivativeAt (variationalInequalityNormalMap (inequalityFeasible g) J)
          D (0 - J 0) ∧ ∃ v ≠ 0, D v = 0) ∧
      ¬ IsVIStableSolution (inequalityFeasible g) J 0 := by
  classical
  obtain ⟨g, J, hg, hJ, hM, hx, hR, hmany⟩ := counterexample_5_4_4_extreme_pencil
  let K := inequalityFeasible g
  let z : E := 0 - J 0
  let P := bestApprox K
  let N := variationalInequalityNormalMap K J
  let h := emptyAffineConstraints E
  have hEq : feasible (fun i : Fin 0 => (h i : E → ℝ)) g = K := by
    ext y
    simp [mem_feasible, K, inequalityFeasible]
  have hK : K = ⋂ i, {u | g i u ≤ 0} := by ext y; simp [K, inequalityFeasible]
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun i => isClosed_le (hg i).1.continuous continuous_const
  have hcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun i => by simpa using (hg i).2.convex_le 0
  have hne : K.Nonempty := ⟨0, hx.1⟩
  have hp : P z = 0 := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp hx)).symm
  have hqual : Chapter04.HasProjectionSBCQAt h g z := by
    apply Chapter04.hasProjectionSBCQAt_of_mfcq (hne := hEq.symm ▸ hne)
      (hEq.symm ▸ hcl) (hEq.symm ▸ hcv)
    · rw [hEq]
      change IsMFCQPoint (fun i : Fin 0 => (h i : E → ℝ)) g (P z)
      rw [hp]
      have he : (fun i : Fin 0 => (h i : E → ℝ)) = fun _ _ => 0 :=
        funext fun i => i.elim0
      rwa [he]
    · exact fun i => i.elim0
    · exact fun i => ((hg i).1.of_le (by decide)).contDiffAt
  obtain ⟨D, hPD, _, _⟩ := Chapter04.theorem_4_4_1 (h := h) (g := g)
    (hne := hEq.symm ▸ hne) (hEq.symm ▸ hcl) (hEq.symm ▸ hcv) hqual
    (fun i => (hg i).1.contDiffAt) (fun i => (hg i).2)
  rw [hEq] at hPD
  let L := fderiv ℝ J (P z)
  have hJD : HasBouligandDerivativeAt J L (P z) :=
    ((hJ.contDiffAt (x := P z)).hasStrictFDerivAt_fderiv
      one_ne_zero).hasStrongBouligandDerivativeAt.1
  let addPair := fst ℝ E E + snd ℝ E E
  have hDN : HasBouligandDerivativeAt N (fun d => L (D d) + d - D d) z := by
    have h := addPair.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1.comp
      (((hJD.comp hPD).sub hPD).prodMk
        (hasStrictFDerivAt_id z).hasStrongBouligandDerivativeAt.1)
    convert h using 1
    · funext w
      change J (P w) + w - P w = J (P w) - P w + w
      abel
    · funext d
      change L (D d) + d - D d = L (D d) - D d + d
      abel
  have hnormal (y : E) (hy : IsVariationalInequalitySolution J 0 0 K y) :
      P (y - J y) = y ∧ N (y - J y) = 0 := by
    have hp' := (sub_eq_zero.mp
      ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp hy)).symm
    exact ⟨hp', (variationalInequalityNormalMap_eq_zero_iff hne hcl hcv).mpr
      ⟨hp'.symm ▸ hy, by rw [hp']⟩⟩
  refine ⟨g, J, hg, hJ, hx, hqual, hR, ⟨_, hDN, ?_⟩, ?_⟩
  · by_contra! hk
    obtain ⟨β, _, hres⟩ := hDN.eventually_norm_sub_le_mul_norm_sub_of_kernel fun v hv => by
      by_contra hn
      exact hk v hn hv
    have hnear : Tendsto (fun y => y - J y) (𝓝 (0 : E)) (𝓝 z) :=
      (continuous_id.sub hJ.continuous).continuousAt
    obtain ⟨y, hyr, hyn, hys⟩ := hmany _ (hnear.eventually hres)
    have ⟨hpy, hNy⟩ := hnormal y hys
    have hN₀ := (hnormal 0 hx).2
    have heq : y - J y = z := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have h := hyr
      change ‖y - J y - z‖ ≤ β * ‖N (y - J y) - N z‖ at h
      rw [hNy, hN₀, sub_zero, norm_zero, mul_zero] at h
      exact le_antisymm h (norm_nonneg _)
    rw [heq, hp] at hpy
    exact hyn hpy.symm
  · intro hs
    have hs' := (isVISemistableSolution_iff_isVISemiregularSolution hJ.continuous).mp hs.1
    obtain ⟨y, hy, hyn, hys⟩ :=
      hmany _ hs'.eventually_eq_of_isVariationalInequalitySolution
    exact hyn (hy hys)

end FacchineiPang.Chapter05
