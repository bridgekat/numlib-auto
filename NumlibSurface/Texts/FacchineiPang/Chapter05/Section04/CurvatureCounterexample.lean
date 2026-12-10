/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability

/-!
# The curvature selection in the directional AVI can fail on curved parameter paths
-/

open AffineVI Constrained ContinuousLinearMap Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => E × E
local notation "M" => EuclideanSpace ℝ Bool

private abbrev e (i : Fin 2) : E := EuclideanSpace.single i 1
private abbrev coord (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i
private def U : Q →L[ℝ] ℝ := (coord 0).comp (snd ℝ E E)
private def V : Q →L[ℝ] ℝ := (coord 1).comp (snd ℝ E E)
private def X (i : Fin 2) : Q →L[ℝ] ℝ := (coord i).comp (fst ℝ E E)

private def g (i : Bool) (q : Q) : ℝ :=
  if i then U q * (U q + X 1 q) - X 0 q else V q - X 0 q

private def F (q : Q) : E := e 0 + X 1 q • e 1

private def K (p : E) : Set E := {x | ∀ i, g i (x, p) ≤ 0}

private def gDeriv (i : Bool) (q : Q) : Q →L[ℝ] ℝ :=
  if i then U q • (U + X 1) + (U + X 1) q • U - X 0 else V - X 0

private theorem g_hasFDerivAt (i : Bool) (q : Q) : HasFDerivAt (g i) (gDeriv i q) q := by
  cases i
  · change HasFDerivAt (fun z => V z - X 0 z) (V - X 0) q
    exact V.hasFDerivAt.sub (X 0).hasFDerivAt
  · change HasFDerivAt (fun z => U z * (U + X 1) z - X 0 z)
      (U q • (U + X 1) + (U + X 1) q • U - X 0) q
    exact (U.hasFDerivAt.mul (U + X 1).hasFDerivAt).sub (X 0).hasFDerivAt

private theorem g_smooth (i : Bool) : ContDiff ℝ 2 (g i) := by
  cases i
  · change ContDiff ℝ 2 (fun q => V q - X 0 q)
    exact V.contDiff.sub (X 0).contDiff
  · change ContDiff ℝ 2 (fun q => U q * (U q + X 1 q) - X 0 q)
    exact (U.contDiff.mul (U.contDiff.add (X 1).contDiff)).sub (X 0).contDiff

private theorem gradient_eq (i : Bool) (q : Q) :
    partialGradient (g i) q = -e 0 + (if i then U q else 0) • e 1 := by
  have hD : fderiv ℝ (fun x => g i (x, q.2)) q.1 =
      (if i then U q • coord 1 else 0) - coord 0 := by
    cases i
    · change fderiv ℝ (fun x => q.2 1 - coord 0 x) q.1 = 0 - coord 0
      exact ((hasFDerivAt_const (q.2 1) q.1).sub (coord 0).hasFDerivAt).fderiv
    · change fderiv ℝ (fun x => q.2 0 * (q.2 0 + coord 1 x) - coord 0 x) q.1 =
        q.2 0 • coord 1 - coord 0
      have h : HasFDerivAt (fun x => q.2 0 + coord 1 x) (coord 1) q.1 := by
        have hh := (hasFDerivAt_const (q.2 0) q.1).add (coord 1).hasFDerivAt
        rw [zero_add] at hh
        exact hh
      exact ((h.const_mul (q.2 0)).sub (coord 0).hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro z
  rw [partialGradient, inner_gradient_left, hD]
  cases i <;> simp [EuclideanSpace.inner_single_left, inner_add_left, real_inner_smul_left,
    sub_eq_add_neg, add_comm]

private theorem g_convex (i : Bool) (p : E) : ConvexOn ℝ univ (fun x => g i (x, p)) := by
  cases i
  · have h := ((-coord 0).toLinearMap.convexOn (convex_univ : Convex ℝ (univ : Set E))).add_const
      (p 1)
    convert h using 1
    ext x
    change p 1 - x 0 = -(x 0) + p 1
    ring
  · have h := ((p 0 • coord 1 - coord 0).toLinearMap.convexOn
      (convex_univ : Convex ℝ (univ : Set E))).add_const (p 0 * p 0)
    convert h using 1
    ext x
    simp [g, U, X]
    ring

private theorem base_direction : ∃ d : E, ∀ i, g i (0 : Q) = 0 →
    ⟪partialGradient (g i) (0 : Q), d⟫ < 0 := by
  refine ⟨e 0, fun i _ => ?_⟩
  rw [gradient_eq]
  cases i <;> norm_num [U, EuclideanSpace.inner_single_left]

private theorem hessian_values (i : Bool) :
    iteratedFDeriv ℝ 2 (g i) (0 : Q) (fun _ => ((0 : E), e 0)) = if i then 2 else 0 := by
  let d : Q := (0, e 0)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (g i)) (0 : Q) :=
    ((g_smooth i).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hD : fderiv ℝ (fun q => fderiv ℝ (g i) q d) (0 : Q) =
      (ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ (g i)) (0 : Q)) :=
    ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (0 : Q) hdiff.hasFDerivAt).fderiv
  have hfun : (fun q : Q => fderiv ℝ (g i) q d) =
      ⇑(if i then (2 : ℝ) • U + X 1 else 0) := by
    funext q
    rw [(g_hasFDerivAt i q).fderiv]
    cases i
    · simp [d, gDeriv, V, X]
    · simp [d, gDeriv, U, X]
      ring
  rw [iteratedFDeriv_two_apply]
  change (fderiv ℝ (fderiv ℝ (g i)) (0 : Q)) d d = _
  have he : (fderiv ℝ (fun q => fderiv ℝ (g i) q d) (0 : Q)) d =
      (fderiv ℝ (fderiv ℝ (g i)) (0 : Q)) d d := by
    have hh := congrArg (fun B : Q →L[ℝ] ℝ => B d) hD
    exact hh
  rw [← he, hfun, ContinuousLinearMap.fderiv]
  cases i <;> norm_num [d, U, X]

private def pDir (t : ℝ) : E := e 0 + (2 * t) • e 1
private def xDir (t : ℝ) : E := (2 * t) • e 0
private def pPath (t : ℝ) : E := t • pDir t
private def xPath (t : ℝ) : E := t • xDir t

private theorem path_solution (t : ℝ) :
    IsVariationalInequalitySolution (fun x => F (x, pPath t)) 0 0 (K (pPath t)) (xPath t) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  have hfield : F (xPath t, pPath t) = e 0 := by simp [F, X, xPath, xDir]
  refine ⟨?_, fun y hy => ?_⟩
  · intro i
    cases i
    · simp [g, V, X, pPath, pDir, xPath, xDir]
    · simp [g, U, X, pPath, pDir, xPath, xDir]
      nlinarith [sq_nonneg t]
  · have h := hy false
    rw [hfield, EuclideanSpace.inner_single_left]
    simp [g, V, X, pPath, pDir, xPath, xDir] at h ⊢
    linarith

private def time (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

private theorem time_pos (n : ℕ) : 0 < time n := by dsimp [time]; positivity

private theorem time_lim : Tendsto time atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) at h
  change Tendsto (fun n : ℕ => (↑n + (1 : ℝ))⁻¹) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem pDir_limit : Tendsto (fun n => pDir (time n)) atTop (𝓝 (e 0)) := by
  have h : Continuous pDir := by unfold pDir; fun_prop
  have ht := (h.continuousAt (x := 0)).tendsto.comp time_lim
  change Tendsto (fun n => pDir (time n)) atTop (𝓝 (pDir 0)) at ht
  simpa [pDir] using ht

private theorem xDir_limit : Tendsto (fun n => xDir (time n)) atTop (𝓝 0) := by
  have h : Continuous xDir := by unfold xDir; fun_prop
  have ht := (h.continuousAt (x := 0)).tendsto.comp time_lim
  change Tendsto (fun n => xDir (time n)) atTop (𝓝 (xDir 0)) at ht
  simpa [xDir] using ht

private theorem scaled_paths :
    Tendsto (fun n => ‖pPath (time n)‖⁻¹ • pPath (time n)) atTop (𝓝 (e 0)) ∧
    Tendsto (fun n => ‖pPath (time n)‖⁻¹ • xPath (time n)) atTop (𝓝 0) := by
  have hNorm : Tendsto (fun n => ‖pDir (time n)‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using pDir_limit.norm.inv₀ (show ‖e 0‖ ≠ 0 by simp)
  have he (n : ℕ) : ‖pPath (time n)‖⁻¹ * time n = ‖pDir (time n)‖⁻¹ := by
    rw [pPath, norm_smul_of_nonneg (time_pos n).le, mul_inv, mul_assoc, mul_comm _ (time n),
      ← mul_assoc, inv_mul_cancel₀ (time_pos n).ne', one_mul]
  have hp := hNorm.smul pDir_limit
  have hx := hNorm.smul xDir_limit
  refine ⟨?_, ?_⟩
  · rw [one_smul] at hp
    exact hp.congr' (Eventually.of_forall fun n => by
      change ‖pDir (time n)‖⁻¹ • pDir (time n) =
        ‖pPath (time n)‖⁻¹ • (time n • pDir (time n))
      rw [smul_smul, he])
  · rw [smul_zero] at hx
    exact hx.congr' (Eventually.of_forall fun n => by simp only [xPath, smul_smul, he])

private def a (i : Bool) := partialGradient (g i) (0 : Q)
private def b (i : Bool) := fderiv ℝ (g i) (0 : Q) (0, e 0)
private def I : Set Bool := {i | g i (0 : Q) = 0}

private theorem a_eq (i : Bool) : a i = -e 0 := by
  rw [a, gradient_eq]
  cases i <;> simp [U]
private theorem b_eq (i : Bool) : b i = 0 := by
  rw [b, (g_hasFDerivAt i 0).fderiv]
  cases i <;> simp [gDeriv, U, V, X]
private theorem I_eq : I = univ := by
  ext i
  cases i <;> simp [I, g, U, V, X]

private theorem primal_eq :
    directionalCriticalPrimalSet I a b (F 0) = {w : E | w 0 = 0} := by
  have hS : directionalLinearizedFeasible I a b = {w : E | 0 ≤ w 0} := by
    ext w
    simp [directionalLinearizedFeasible, a_eq, b_eq, I_eq,
      EuclideanSpace.inner_single_left]
  have hF : F 0 = e 0 := by simp [F, X]
  rw [directionalCriticalPrimalSet, hS, hF]
  ext w
  constructor
  · intro hw
    have ht := isMinOn_iff.mp hw.2 (0 : E) (by simp)
    have ht' : w 0 ≤ 0 := by simpa [EuclideanSpace.inner_single_left] using ht
    exact le_antisymm ht' hw.1
  · intro hw
    change w 0 = 0 at hw
    refine ⟨hw.ge, isMinOn_iff.mpr fun y hy => ?_⟩
    simpa [EuclideanSpace.inner_single_left, hw] using hy

private theorem curvature_maximizer_true
    (ell : M) (hell : ell ∈ directionalCriticalMultipliers I a b (F 0))
    (hmax : IsMaxOn (fun μ : M => ∑ i, μ i *
      iteratedFDeriv ℝ 2 (g i) (0 : Q) (fun _ => (0, e 0)))
      (directionalCriticalMultipliers I a b (F 0)) ell) :
    ell true = 1 ∧ ell false = 0 := by
  let l : M := EuclideanSpace.single true 1
  have hS : l ∈ inequalityMultiplierSet I a (F 0) := by
    refine ⟨fun i => ?_, by simp [I_eq], ?_⟩
    · cases i <;> simp [l]
    · simp [l, a_eq, F, X]
  have hl : l ∈ directionalCriticalMultipliers I a b (F 0) :=
    ⟨hS, isMaxOn_iff.mpr fun _ _ => by simp only [b_eq, mul_zero, Finset.sum_const_zero, le_refl]⟩
  have ht := isMaxOn_iff.mp hmax l hl
  have hstat := congrArg (fun z : E => z 0) hell.1.2.2
  simp [F, X, a_eq] at hstat
  simp [hessian_values, l] at ht
  have hne := hell.1.1 false
  constructor <;> linarith

set_option maxHeartbeats 800000 in
-- The counterexample includes the path limits and both derivative computations.
/-- The curvature clause in **Proposition 5.4.8** of [facchinei2003finite]
can fail. The parameters approach the horizontal direction along
$(t,2t^2)$, and the primal solution is $(2t^2,0)$. Curvature maximization
selects the second constraint, whose mixed derivative gives a nonzero
tangential term in the AVI at the limiting primal direction. -/
theorem counterexample_5_4_8_curvature :
    ∃ (g : Bool → Q → ℝ) (F : Q → E) (pSeq xSeq : ℕ → E) (dp : E),
      let K (p : E) := {x | ∀ i, g i (x, p) ≤ 0}
      let I := {i | g i (0 : Q) = 0}
      let a := fun i => partialGradient (g i) (0 : Q)
      let b := fun i => fderiv ℝ (g i) (0 : Q) (0, dp)
      let Mcrit := directionalCriticalMultipliers I a b (F 0)
      let Dcrit := directionalCriticalPrimalSet I a b (F 0)
      ContDiff ℝ 1 F ∧ (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i p, ConvexOn ℝ univ (fun x => g i (x, p))) ∧
      (∃ d : E, ∀ i ∈ I, ⟪a i, d⟫ < 0) ∧
      IsVariationalInequalitySolution (fun x => F (x, 0)) 0 0 (K 0) 0 ∧
      (∀ k, IsVariationalInequalitySolution (fun x => F (x, pSeq k)) 0 0 (K (pSeq k)) (xSeq k)) ∧
      Tendsto pSeq atTop (𝓝 0) ∧ Tendsto xSeq atTop (𝓝 0) ∧
      Tendsto (fun k => ‖pSeq k‖⁻¹ • pSeq k) atTop (𝓝 dp) ∧
      Tendsto (fun k => ‖pSeq k‖⁻¹ • xSeq k) atTop (𝓝 0) ∧
      ¬∃ ell ∈ Mcrit,
        IsMaxOn (fun μ : M => ∑ i, μ i *
          iteratedFDeriv ℝ 2 (g i) (0 : Q) (fun _ => (0, dp))) Mcrit ell ∧
        IsVariationalInequalitySolution (fun w =>
          fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) 0 (w, dp))
          0 0 Dcrit 0 := by
  refine ⟨g, F, fun k => pPath (time k), fun k => xPath (time k), e 0, ?_, g_smooth, g_convex,
    base_direction, ?_, fun k => path_solution (time k), ?_, ?_, scaled_paths.1,
    scaled_paths.2, ?_⟩
  · exact contDiff_const.add ((X 1).contDiff.smul contDiff_const)
  · change IsVariationalInequalitySolution (fun x => F (x, 0)) 0 0 (K 0) 0
    simpa only [pPath, xPath, zero_smul] using path_solution 0
  · simpa only [pPath, zero_smul] using time_lim.smul pDir_limit
  · simpa only [xPath, smul_zero] using time_lim.smul xDir_limit
  · rintro ⟨ell, hell, hmax, hVI⟩
    obtain ⟨hEt, hEf⟩ := curvature_maximizer_true ell hell hmax
    have hL : (fun q => F q + ∑ i, ell i • partialGradient (g i) q) =
        ⇑((X 1 + U).smulRight (e 1)) := by
      funext q
      simp [F, hEt, hEf, gradient_eq, add_smul]
      abel
    have hm : -e 1 ∈ directionalCriticalPrimalSet I a b (F 0) := by
      rw [primal_eq]
      simp
    have h := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).2 (-e 1) hm
    rw [hL, ContinuousLinearMap.fderiv] at h
    norm_num [U, X, EuclideanSpace.inner_single_left] at h


local notation "Q₁" => E × ℝ

private def lineMap : Q₁ →L[ℝ] Q :=
  (fst ℝ E ℝ).prod ((snd ℝ E ℝ).smulRight (e 0))

private def gLine (i : Bool) (q : Q₁) : ℝ := g i (lineMap q)

private def FLine (q : Q₁) : E := F (q.1, 0)

private def KLine (p : ℝ) : Set E := {x | ∀ i, gLine i (x, p) ≤ 0}

private def lineBranch : ℝ →L[ℝ] E := (-(ContinuousLinearMap.id ℝ ℝ)).smulRight (e 1)

private theorem gLine_eval (i : Bool) (x : E) (p : ℝ) :
    gLine i (x, p) = if i then p * (p + x 1) - x 0 else -(x 0) := by
  cases i <;> simp [gLine, lineMap, g, U, V, X]

private theorem gLine_gradient (i : Bool) (x : E) (p : ℝ) :
    partialGradient (gLine i) (x, p) = -e 0 + (if i then p else 0) • e 1 := by
  change partialGradient (g i) (x, p • e 0) = _
  rw [gradient_eq]
  simp [U]

private theorem gLine_parameterDeriv (i : Bool) :
    fderiv ℝ (gLine i) (0 : Q₁) (0, 1) = 0 := by
  have hh : HasFDerivAt (gLine i) ((gDeriv i (lineMap 0)).comp lineMap) (0 : Q₁) :=
    (g_hasFDerivAt i (lineMap 0)).comp 0 lineMap.hasFDerivAt
  rw [hh.fderiv]
  cases i <;> simp [lineMap, gDeriv, U, V, X]

private theorem line_feasible (p : ℝ) (x : E) :
    x ∈ KLine p ↔ 0 ≤ x 0 ∧ p * (p + x 1) ≤ x 0 := by
  change (∀ i, gLine i (x, p) ≤ 0) ↔ _
  simp only [Bool.forall_bool, gLine_eval, Bool.false_eq_true, ite_false, ite_true,
    neg_nonpos, sub_nonpos]

private theorem e_expand (x : E) : x = x 0 • e 0 + x 1 • e 1 := by
  ext i
  fin_cases i <;> simp

private theorem e_inner (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem line_field_coordinate (x : E) (p : ℝ) :
    FLine (x, p) 0 = 1 ∧ FLine (x, p) 1 = x 1 := by
  simp [FLine, F, X]

private theorem line_branch_coordinate (p : ℝ) :
    lineBranch p 0 = 0 ∧ lineBranch p 1 = -p := by
  simp [lineBranch]

private theorem line_branch_solution (p : ℝ) :
    IsVariationalInequalitySolution (fun x => FLine (x, p)) 0 0 (KLine p) (lineBranch p) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  obtain ⟨h0, h1⟩ := line_branch_coordinate p
  refine ⟨(line_feasible p _).mpr ⟨h0.ge, by rw [h0, h1, add_neg_cancel, mul_zero]⟩, ?_⟩
  intro y hy
  have h := (line_feasible p y).mp hy
  rw [e_inner, (line_field_coordinate _ _).1, (line_field_coordinate _ _).2,
    PiLp.sub_apply, PiLp.sub_apply, h0, h1]
  linarith only [h.2]

private theorem line_branch_unique (p : ℝ) (x : E)
    (h : IsVariationalInequalitySolution (fun y => FLine (y, p)) 0 0 (KLine p) x) :
    x = lineBranch p := by
  let y := lineBranch p
  obtain ⟨hx, hxVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp h
  obtain ⟨hy, hyVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp (line_branch_solution p)
  have hxy := hxVI y hy
  have hyx := hyVI x hx
  simp only [e_inner, (line_field_coordinate _ _).1, (line_field_coordinate _ _).2,
    PiLp.sub_apply, one_mul] at hxy hyx
  have he : x 1 = y 1 := by nlinarith [sq_nonneg (x 1 - y 1)]
  rw [he, sub_self, mul_zero, add_zero] at hxy hyx
  have h0 : x 0 = y 0 := by linarith
  exact (e_expand x).trans (h0 ▸ he ▸ (e_expand y).symm)

private theorem shifted_base_solution (q x : E) (hq : -(1 : ℝ) < q 0) :
    IsVariationalInequalitySolution (fun y => q + FLine (y, 0)) 0 0 (KLine 0) x ↔
      x = lineBranch (q 1) := by
  have hK (y : E) : y ∈ KLine 0 ↔ 0 ≤ y 0 := by simp [line_feasible]
  have he (y : E) : ⟪q + FLine (x, 0), y - x⟫ =
      (q 0 + 1) * (y 0 - x 0) + (q 1 + x 1) * (y 1 - x 1) := by
    simp only [e_inner, PiLp.add_apply, PiLp.sub_apply, (line_field_coordinate _ _).1,
      (line_field_coordinate _ _).2]
  have hx0 (t : ℝ) : t • e 1 ∈ KLine 0 := by rw [hK]; simp
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, hVI⟩
    have h0 : (q 0 + 1) * x 0 ≤ 0 := by
      simpa [he] using hVI (x 1 • e 1) (hx0 _)
    have hx0' : x 0 = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) ((hK x).mp hx)
      exact (not_lt_of_ge h0) (mul_pos (by linarith) hp)
    have hplus := hVI ((x 1 + 1) • e 1) (hx0 _)
    have hminus := hVI ((x 1 - 1) • e 1) (hx0 _)
    rw [he] at hplus hminus
    have hx1 : x 1 = -(q 1) := by
      simp [hx0'] at hplus hminus
      linarith
    ext i
    fin_cases i <;> simp [line_branch_coordinate, hx0', hx1]
  · rintro rfl
    obtain ⟨h0, h1⟩ := line_branch_coordinate (q 1)
    refine ⟨(hK _).mpr h0.ge, fun y hy => ?_⟩
    rw [he, h0, h1, sub_zero, add_neg_cancel, zero_mul, add_zero]
    exact mul_nonneg (by linarith) ((hK y).mp hy)

private theorem line_base_stronglyStable :
    IsVIStronglyStableSolution (KLine 0) (fun x => FLine (x, 0)) 0 := by
  apply IsVIStronglyRegularSolution.isVIStronglyStableSolution
  · change Continuous (fun x : E => e 0 + (coord 1 x) • e 1)
    fun_prop
  have hbase : IsVariationalInequalitySolution (fun x => FLine (x, 0)) 0 0 (KLine 0) 0 := by
    simpa using line_branch_solution 0
  have hq (q : E) (hn : ‖q‖ < 1 / 2) : -(1 : ℝ) < q 0 := by
    have h := (PiLp.norm_apply_le q 0).trans_lt hn
    linarith [(abs_lt.mp h).1]
  have hn (t : ℝ) : ‖lineBranch t‖ = |t| := by
    simp [lineBranch, norm_smul, Real.norm_eq_abs]
  refine ⟨hbase, 1, one_pos, 1, one_pos, 1 / 2, by norm_num, ?_, ?_⟩
  · intro q h
    refine ⟨lineBranch (q 1), ?_, (shifted_base_solution q _ (hq q h)).mpr rfl⟩
    rw [mem_ball_zero_iff, hn]
    exact (PiLp.norm_apply_le q 1).trans_lt (h.trans (by norm_num))
  · intro q h q' h' x _ y _ hx hy
    rw [(shifted_base_solution q x (hq q h)).mp hx,
      (shifted_base_solution q' y (hq q' h')).mp hy, ← map_sub, hn, one_mul]
    exact PiLp.norm_apply_le (q - q') 1

private theorem line_base_criticalCone :
    ConvexAnalysis.criticalConeAt (KLine 0) 0 (-FLine (0, 0)) = {z : E | z 0 = 0} := by
  have hK (x : E) : x ∈ KLine 0 ↔ 0 ≤ x 0 := by simp [line_feasible]
  have hc : Convex ℝ (KLine 0) := by
    intro x hx y hy r s hr hs _
    rw [hK, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hr ((hK x).mp hx)) (mul_nonneg hs ((hK y).mp hy))
  have hx : (0 : E) ∈ KLine 0 := (hK 0).mpr (by simp)
  have hF : FLine (0, 0) = e 0 := by simp [FLine, F, X]
  ext z
  rw [ConvexAnalysis.mem_criticalConeAt, hF, inner_neg_right, neg_eq_zero, real_inner_comm,
    EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, mem_ofPred_eq]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  have hm : z ∈ KLine 0 := (hK z).mpr hz.ge
  simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset (hc.segment_subset hx hm)

private theorem line_base_rzero (ell : M) (τ : ℝ) (hτ : 0 ≤ τ) :
    let G := LinearMap.id + ∑ i, ell i •
      (fderiv ℝ (fun x => partialGradient (gLine i) (x, 0)) (0 : E)).toLinearMap
    IsRZero (ConvexAnalysis.criticalConeAt (KLine 0) 0 (-FLine (0, 0)))
      ((fderiv ℝ (fun x => FLine (x, 0) +
        ∑ i, ell i • partialGradient (gLine i) (x, 0)) 0).toLinearMap +
        τ • G) := by
  dsimp only
  let C : PointedCone ℝ E := PointedCone.ofSubmodule (LinearMap.ker (coord 0).toLinearMap)
  have hc : (C : Set E) = {z | z 0 = 0} := rfl
  rw [line_base_criticalCone, ← hc]
  have hC : IsClosed (C : Set E) := isClosed_eq (coord 0).continuous continuous_const
  have ha (i : Bool) : (fun x : E => partialGradient (gLine i) (x, 0)) = fun _ => -e 0 := by
    funext x
    rw [gLine_gradient]
    cases i <;> simp
  have hL : (fun x : E => FLine (x, 0) + ∑ i, ell i • partialGradient (gLine i) (x, 0)) =
      (fun x : E => (coord 1).smulRight (e 1) x + (e 0 + ∑ i, ell i • (-e 0))) := by
    funext x
    have he (i : Bool) := congrFun (ha i) x
    simp only [he, FLine, F, smulRight_apply]
    change e 0 + x 1 • e 1 + (∑ i, ell i • (-e 0)) =
      x 1 • e 1 + (e 0 + ∑ i, ell i • (-e 0))
    abel
  apply AffineVI.isRZero_of_inner_apply_pos hC
  intro z hz hn
  have h0 : z 0 = 0 := hz
  have h1 : z 1 ≠ 0 := by
    intro h
    exact hn (by rw [e_expand z, h0, h]; simp)
  have hD : fderiv ℝ (fun x => FLine (x, 0) +
      ∑ i, ell i • partialGradient (gLine i) (x, 0)) 0 = (coord 1).smulRight (e 1) := by
    rw [hL]
    exact (((coord 1).smulRight (e 1)).hasFDerivAt.add_const
      (e 0 + ∑ i, ell i • (-e 0))).fderiv
  have hzero : fderiv ℝ (fun _ : E => -e 0) (0 : E) = 0 := fderiv_const_apply _
  simp only [hD, ha, hzero, ContinuousLinearMap.toLinearMap_zero, smul_zero,
    Finset.sum_const_zero, add_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe, smulRight_apply]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    map_one, one_mul, real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (mul_nonneg hτ (sq_nonneg _))

set_option maxHeartbeats 1000000 in
-- The existing example's scalar restriction gives all base and directional formulas explicitly.
/-- **Theorem 5.4.10** of [facchinei2003finite] can fail when CRCQ is imposed
on the base parameter slice. Along the scalar parameter axis of the
5.4.8 example the unique branch is $(0,-p)$. The first constraint's
multiplier is directionally optimal at zero, but its AVI solution is zero. -/
theorem counterexample_5_4_10_fixed_slice_crcq :
    ∃ (g : Bool → Q₁ → ℝ) (F : Q₁ → E) (u : ℝ →L[ℝ] E) (ell : M),
      let K (p : ℝ) := {x | ∀ i, g i (x, p) ≤ 0}
      let I := {i | g i (0 : Q₁) = 0}
      let a := fun i => partialGradient (g i) (0 : Q₁)
      let b := fun i => fderiv ℝ (g i) (0 : Q₁) (0, 1)
      let C := ConvexAnalysis.criticalConeAt (K 0) 0 (-F (0, 0))
      let H := (fderiv ℝ (fun x => F (x, 0) +
        ∑ i, ell i • partialGradient (g i) (x, 0)) 0).toLinearMap
      let G := LinearMap.id + ∑ i, ell i •
        (fderiv ℝ (fun x => partialGradient (g i) (x, 0)) (0 : E)).toLinearMap
      ContDiff ℝ 1 F ∧ (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i p, ConvexOn ℝ univ (fun x => g i (x, p))) ∧
      (∃ d : E, ∀ i ∈ I, ⟪a i, d⟫ < 0) ∧
      IsInequalityCRCQPoint (fun i x => g i (x, 0)) 0 ∧
      IsVIStronglyStableSolution (K 0) (fun x => F (x, 0)) 0 ∧
      (∀ τ ≥ (0 : ℝ), IsRZero C (H + τ • G)) ∧
      (∀ p, ∃! x, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K p) x) ∧
      (∀ p, IsVariationalInequalitySolution (fun x => F (x, p)) 0 0 (K p) (u p)) ∧
      HasRightLineDerivAt u (u 1) 0 1 ∧
      ell ∈ directionalCriticalMultipliers I a b (F 0) ∧
      ¬ IsVariationalInequalitySolution
        (fun w => fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) 0 (w, 1))
        0 0 (directionalCriticalPrimalSet I a b (F 0)) (u 1) := by
  let ell : M := EuclideanSpace.single false 1
  have ha (i : Bool) : partialGradient (gLine i) (0 : Q₁) = a i := by
    rw [a_eq, gLine_gradient]
    cases i <;> simp
  have hI : {i | gLine i (0 : Q₁) = 0} = I := by
    rw [I_eq]
    ext i
    change gLine i (0, 0) = 0 ↔ _
    cases i <;> simp [gLine_eval]
  have hF : FLine (0 : Q₁) = F 0 := rfl
  have hb (i : Bool) : fderiv ℝ (gLine i) (0 : Q₁) (0, 1) = b i :=
    (gLine_parameterDeriv i).trans (b_eq i).symm
  refine ⟨gLine, FLine, lineBranch, ell, ?_, ?_, ?_, ?_, ?_, line_base_stronglyStable,
    fun τ hτ => line_base_rzero ell τ hτ, fun p => ⟨lineBranch p, line_branch_solution p,
    line_branch_unique p⟩, line_branch_solution,
    (lineBranch.hasFDerivAt (x := 0)).hasRightLineDerivAt 1, ?_, ?_⟩
  · change ContDiff ℝ 1 (fun q : Q₁ => e 0 + (X 1 (q.1, 0)) • e 1)
    fun_prop
  · exact fun i => (g_smooth i).comp lineMap.contDiff
  · intro i p
    exact g_convex i (p • e 0)
  · refine ⟨e 0, fun i _ => ?_⟩
    change ⟪partialGradient (gLine i) (0 : Q₁), e 0⟫ < 0
    rw [ha, a_eq, inner_neg_left, EuclideanSpace.inner_single_left]
    norm_num
  · refine ⟨?_, Eventually.of_forall fun x J _ => ?_⟩
    · change (0 : E) ∈ KLine 0
      exact (line_feasible 0 0).mpr (by simp)
    · have hc (y : E) (i : Bool) : gradient (fun z => gLine i (z, 0)) y = -e 0 := by
        change partialGradient (gLine i) (y, 0) = _
        rw [gLine_gradient]
        cases i <;> simp
      rw [show (fun j : J => gradient (fun z => gLine j (z, 0)) x) =
        (fun j : J => gradient (fun z => gLine j (z, 0)) 0) from
          funext fun j => (hc x j).trans (hc 0 j).symm]
  · simpa only [ha, hb, hI, hF] using
      (show ell ∈ directionalCriticalMultipliers I a b (F 0) from by
        refine ⟨⟨fun i => ?_, by simp [I_eq], ?_⟩,
          isMaxOn_iff.mpr fun _ _ => by simp [b_eq]⟩
        · cases i <;> simp [ell]
        · simp [ell, a_eq, F, X])
  · intro hVI
    have hP : directionalCriticalPrimalSet {i | gLine i (0 : Q₁) = 0}
      (fun i => partialGradient (gLine i) (0 : Q₁)) (fun i => fderiv ℝ (gLine i) 0 (0, 1))
      (FLine 0) = {w : E | w 0 = 0} := by simpa only [ha, hb, hI, hF] using primal_eq
    have hL : (fun q => FLine q + ∑ i, ell i • partialGradient (gLine i) q) =
        ⇑(((coord 1).comp (fst ℝ E ℝ)).smulRight (e 1)) := by
      funext q
      rcases q with ⟨x, p⟩
      simp [ell, FLine, F, X, gLine_gradient]
    rw [hP, hL, ContinuousLinearMap.fderiv] at hVI
    have h := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).2 0 (by simp)
    norm_num [lineBranch, EuclideanSpace.inner_single_left] at h

end

end FacchineiPang.Chapter05
