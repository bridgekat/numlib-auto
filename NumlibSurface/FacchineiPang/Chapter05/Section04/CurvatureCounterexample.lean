/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# The curvature selection in the directional AVI can fail on curved parameter paths
-/

open Constrained ContinuousLinearMap Filter Metric Set Topology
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

end

end FacchineiPang.Chapter05
