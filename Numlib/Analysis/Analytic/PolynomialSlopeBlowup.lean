/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Polynomial
import Numlib.Analysis.Analytic.PlaneSlopeBlowup

/-!
# Slope factors and simple tangents of real plane polynomials
-/

open Filter Set Topology

namespace RealAnalyticGeometry

/-- Evaluate the two variables of a real plane polynomial at their ordered
Cartesian coordinates. -/
def planePolynomialEval (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] p

private def slopeExponent (vertical : Bool) (d : Fin 2 →₀ ℕ) : ℕ :=
  if vertical then d 0 else d 1

/-- Divide the monomials after slope substitution by the chosen radius
power. The degree hypothesis in the factorization theorem ensures that
all resulting exponents are nonnegative. -/
noncomputable def planePolynomialSlopeFactor (p : MvPolynomial (Fin 2) ℝ)
    (m : ℕ) (vertical : Bool) (z : ℝ × ℝ) : ℝ :=
  ∑ d ∈ p.support, p.coeff d * (z.1 ^ (d 0 + d 1 - m) * z.2 ^ slopeExponent vertical d)

/-- The degree-`m` homogeneous part evaluated in the slope coordinate. -/
noncomputable def planePolynomialTangent (p : MvPolynomial (Fin 2) ℝ)
    (m : ℕ) (vertical : Bool) (s : ℝ) : ℝ :=
  ∑ d ∈ p.support.filter (fun d ↦ d 0 + d 1 = m), p.coeff d * s ^ slopeExponent vertical d

/-- Slope substitution factors out the common radius power when all
monomials have total degree at least that power. -/
theorem planePolynomialEval_planeSlopeBlowup {p : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hm : ∀ d ∈ p.support, m ≤ d 0 + d 1) (vertical : Bool) (z : ℝ × ℝ) :
    planePolynomialEval p (planeSlopeAxes vertical (planeSlopeBlowup z)) =
      z.1 ^ m * planePolynomialSlopeFactor p m vertical z := by
  classical
  rw [planePolynomialEval, MvPolynomial.eval_eq', planePolynomialSlopeFactor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hp : z.1 ^ (d 0 + d 1) = z.1 ^ m * z.1 ^ (d 0 + d 1 - m) := by
    rw [← pow_add, Nat.add_sub_of_le (hm d hd)]
  have hmon : (∏ i : Fin 2, ![(planeSlopeAxes vertical (planeSlopeBlowup z)).1,
        (planeSlopeAxes vertical (planeSlopeBlowup z)).2] i ^ d i) =
      z.1 ^ (d 0 + d 1) * z.2 ^ slopeExponent vertical d := by
    cases vertical <;>
      simp [Fin.prod_univ_two, planeSlopeAxes, planeSlopeBlowup, slopeExponent, pow_add,
        mul_pow] <;> ring
  rw [hmon, hp]
  ring

/-- At zero radius the slope factor equals the degree-`m` tangent
polynomial. -/
theorem planePolynomialSlopeFactor_zero_radius {p : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hm : ∀ d ∈ p.support, m ≤ d 0 + d 1) (vertical : Bool) (s : ℝ) :
    planePolynomialSlopeFactor p m vertical (0, s) = planePolynomialTangent p m vertical s := by
  classical
  rw [planePolynomialSlopeFactor, planePolynomialTangent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases he : d 0 + d 1 = m
  · simp [he]
  · have hpos : 0 < d 0 + d 1 - m := Nat.sub_pos_of_lt (lt_of_le_of_ne (hm d hd) (Ne.symm he))
    simp [he, hpos.ne']

private theorem analyticOnNhd_planePolynomialSlopeFactor (p : MvPolynomial (Fin 2) ℝ)
    (m : ℕ) (vertical : Bool) : AnalyticOnNhd ℝ (planePolynomialSlopeFactor p m vertical) univ := by
  classical
  exact Finset.analyticOnNhd_fun_sum p.support fun d _ ↦ analyticOnNhd_const.mul
    ((analyticOnNhd_fst.pow (d 0 + d 1 - m)).mul (analyticOnNhd_snd.pow (slopeExponent vertical d)))

/-- A semianalytic plane germ carried by a polynomial curve has an analytic
arc through a finite slope that is a simple root of its tangent polynomial.
The given semianalytic set is expressed in the coordinates of the chart. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_polynomial_simple_tangent
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {s : ℝ}
    (hcl : (0, s) ∈ closure (planeSlopeLift S))
    {p : MvPolynomial (Fin 2) ℝ} {m : ℕ} (horder : ∀ d ∈ p.support, m ≤ d 0 + d 1)
    (vertical : Bool)
    (hzero : ∀ᶠ y in 𝓝[S] ((0, 0) : ℝ × ℝ), planePolynomialEval p (planeSlopeAxes vertical y) = 0)
    (hsimple : planePolynomialTangent p m vertical s = 0 →
      deriv (planePolynomialTangent p m vertical) s ≠ 0) :
    HasAnalyticArcWithinAt (S ∩ {z : ℝ × ℝ | z.1 ≠ 0}) (0, 0) := by
  refine hS.hasAnalyticArcWithinAt_of_slope_factor hcl hzero m
    (Eventually.of_forall (planePolynomialEval_planeSlopeBlowup horder vertical))
    (analyticOnNhd_planePolynomialSlopeFactor p m vertical _ (mem_univ _)) ?_
  have he : (fun t ↦ planePolynomialSlopeFactor p m vertical (0, t)) =
      planePolynomialTangent p m vertical :=
    funext (planePolynomialSlopeFactor_zero_radius horder vertical)
  simpa only [he, planePolynomialSlopeFactor_zero_radius horder vertical] using hsimple

/-- Analytic curve selection for a semianalytic germ in a real polynomial
curve whose tangent roots in both normalized slope charts are simple.
The polynomial and the semianalytic set are in the original coordinates. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_polynomial_simple_tangents
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S)
    (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {p : MvPolynomial (Fin 2) ℝ} {m : ℕ} (horder : ∀ d ∈ p.support, m ≤ d 0 + d 1)
    (hzero : ∀ᶠ y in 𝓝[S] ((0, 0) : ℝ × ℝ), planePolynomialEval p y = 0)
    (hsimple : ∀ (vertical : Bool) (s : ℝ), |s| ≤ 1 → planePolynomialTangent p m vertical s = 0 →
      deriv (planePolynomialTangent p m vertical) s ≠ 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  obtain ⟨vertical, s, hs, hscl⟩ := exists_mem_closure_planeSlopeLift_of_mem_closure hcl hmiss
  let A := planeSlopeAxes vertical ⁻¹' S
  have ha : IsSemianalytic A := hS.preimage (analyticOnNhd_planeSlopeAxes vertical)
  have hzeroAxes : planeSlopeAxes vertical (0, 0) = (0, 0) := by cases vertical <;> rfl
  have hlim : Tendsto (planeSlopeAxes vertical) (𝓝[A] ((0, 0) : ℝ × ℝ)) (𝓝[S] (0, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, self_mem_nhdsWithin⟩
    have hc := ((analyticOnNhd_planeSlopeAxes vertical) (0, 0) (mem_univ _)).continuousAt.tendsto
    rw [hzeroAxes] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hArc := ha.hasAnalyticArcWithinAt_of_polynomial_simple_tangent hscl horder vertical
    (hlim.eventually hzero) (hsimple vertical s hs)
  rw [← hzeroAxes]
  exact hArc.mapsTo (analyticOnNhd_planeSlopeAxes vertical) fun y hy ↦ hy.1

end RealAnalyticGeometry
