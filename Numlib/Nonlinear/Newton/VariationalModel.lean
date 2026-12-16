/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.StrictApproximation
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedLineSearch
import Numlib.Nonlinear.Newton.ModelCharts

/-!
# Partial linearization of the normal map of a variational inequality
-/

open Asymptotics Filter Metric Set
open scoped NNReal Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {F : E → E} {a z : E}

/-- The Josephy model keeps the exact projection increment and
linearizes the differentiable field in the normal equation. -/
noncomputable def variationalNormalModel (K : Set E) (F : E → E) (z d : E) : E :=
  (fderiv ℝ F (bestApprox K z) - ContinuousLinearMap.id ℝ E)
    (bestApprox K (z + d) - bestApprox K z) + d

omit [CompleteSpace E] in
/-- The partially linearized normal equation is the normal map for
the affine field at the current projected point. -/
theorem normalMap_add_variationalNormalModel (z d : E) :
    variationalInequalityNormalMap K F z + variationalNormalModel K F z d =
      variationalInequalityNormalMap K (DGap.linearizedField F (bestApprox K z)) (z + d) := by
  simp only [variationalInequalityNormalMap, variationalNormalModel, DGap.linearizedField,
    sub_apply, ContinuousLinearMap.id_apply]
  abel

/-- At a solution, the nonlinear and partially linearized normal maps
differ by a function with zero strict derivative. -/
theorem hasStrictFDerivAt_normalMap_linearizedField_sub_zero
    (hK : IsClosed K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hz : bestApprox K z = a) (hF : ContDiffAt ℝ 1 F a) :
    HasStrictFDerivAt (fun y => variationalInequalityNormalMap K (DGap.linearizedField F a) y -
      variationalInequalityNormalMap K F y) (0 : E →L[ℝ] E) z := by
  let P := bestApprox K
  let e (x : E) := DGap.linearizedField F a x - F x
  have hP := lipschitzWith_bestApprox hne hK hconv
  have hD : HasStrictFDerivAt (DGap.linearizedField F a) (fderiv ℝ F a) a := by
    have h := (((fderiv ℝ F a).hasStrictFDerivAt (x := a)).sub_const
      (fderiv ℝ F a a)).const_add (F a)
    convert h using 1
    funext y
    exact congrArg (F a + ·) (map_sub (fderiv ℝ F a) y a)
  have he : HasStrictFDerivAt e (0 : E →L[ℝ] E) a := by
    change HasStrictFDerivAt (DGap.linearizedField F a - F) (0 : E →L[ℝ] E) a
    simpa only [sub_self] using hD.sub (hF.hasStrictFDerivAt_fderiv one_ne_zero)
  have heq : (fun y => variationalInequalityNormalMap K (DGap.linearizedField F a) y -
      variationalInequalityNormalMap K F y) = e ∘ P := by
    funext y
    simp only [variationalInequalityNormalMap, e, P, Function.comp_apply]
    abel
  rw [heq, hasStrictFDerivAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro ε hε
  have hPz : Tendsto P (𝓝 z) (𝓝 a) := by
    rw [← hz]
    exact hP.continuous.tendsto _
  have hlim : Tendsto (fun p : E × E => (P p.1, P p.2)) (𝓝 (z, z)) (𝓝 (a, a)) :=
    (hPz.comp (continuous_fst.tendsto (z, z))).prodMk_nhds
      (hPz.comp (continuous_snd.tendsto (z, z)))
  filter_upwards [hlim.eventually (he.isLittleO.bound hε)] with p hp
  simp only [zero_apply, sub_zero, Function.comp_apply] at hp ⊢
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hP.dist_le_mul p.1 p.2

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A strongly regular zero yields a model inverse on balls after
translating the root to the origin. -/
theorem modelInverseOn_of_stronglyRegularZero {M : E → E} {L : NNReal}
    (hM : LipschitzWith L M) (hreg : IsEquationStronglyRegularZero univ M z) :
    ∃ r > 0, ∃ s > 0, ∃ C : NNReal, 0 < C ∧ ∃ U V : Set E,
      ModelInverseOn (fun d => M (z + d)) U V r s C := by
  obtain ⟨W, hW⟩ := hreg.1.2
  obtain ⟨s, hs, c, hc, hex, hb⟩ := hreg.2 W hW
  let U : Set E := {d | z + d ∈ W ∧ M (z + d) ∈ ball 0 s}
  let V := ball (0 : E) s
  have hU : IsOpen U :=
    (hW.isOpen.preimage (continuous_const.add continuous_id)).inter
      (isOpen_ball.preimage (hM.continuous.comp (continuous_const.add continuous_id)))
  have h0 : (0 : E) ∈ U := by
    simpa only [U, mem_ofPred_eq, add_zero, hreg.1.1] using
      And.intro hW.mem (mem_ball_self hs : (0 : E) ∈ ball 0 s)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨r, hr, s, hs, ⟨c, hc.le⟩, hc, U, V, hball, subset_rfl, ?_, ?_, ?_⟩
  · refine ⟨fun _ hd => hd.2, ?_, ?_⟩
    · intro d hd e he hde
      have h := hb (z + d) hd.1 (z + e) he.1
        (mem_ball_zero_iff.mp hd.2) (mem_ball_zero_iff.mp he.2)
      change M (z + d) = M (z + e) at hde
      rw [hde, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h
      exact add_left_cancel (sub_eq_zero.mp h)
    · intro q hq
      obtain ⟨y, hy, hq'⟩ := hex q (mem_ball_zero_iff.mp hq)
      refine ⟨y - z, ?_, ?_⟩
      · change z + (y - z) ∈ W ∧ M (z + (y - z)) ∈ V
        rw [show z + (y - z) = y by abel, hq']
        exact ⟨hy, hq⟩
      · change M (z + (y - z)) = q
        rwa [show z + (y - z) = y by abel]
  · refine ⟨L, ?_⟩
    simpa only [mul_one, Function.comp_def] using
      (hM.comp (isometry_add_left z).lipschitzWith).lipschitzOnWith (s := U)
  · apply AntilipschitzWith.of_le_mul_dist
    intro d e
    change dist (d : E) (e : E) ≤ c * dist (M (z + d)) (M (z + e))
    rw [← dist_add_left z, dist_eq_norm, dist_eq_norm]
    exact hb _ d.property.1 _ e.property.1
      (mem_ball_zero_iff.mp d.property.2) (mem_ball_zero_iff.mp e.property.2)

end Newton
