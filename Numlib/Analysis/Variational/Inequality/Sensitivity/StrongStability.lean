/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability
import Numlib.ThirdParty.FixedPoint.Brouwer

/-!
# Stability and regularity of a VI solution
-/

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {a : E}

/-- A continuous field perturbation of size less than the tolerance on the
feasible part of a closed ball. -/
def VIFieldPerturbationWithin (K : Set E) (F : E → E) (a : E) (R ε : ℝ) (G : E → E) : Prop :=
  Continuous G ∧ ∀ x ∈ K ∩ closedBall a R, ‖G x - F x‖ < ε

/-- A stable VI solution is semistable and has nearby solutions under all
sufficiently small localized continuous perturbations. -/
def IsVIStableSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVISemistableSolution K F a ∧
    ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ G, VIFieldPerturbationWithin K F a R ε G →
      ∃ x ∈ ball a R, IsVariationalInequalitySolution G 0 0 K x

/-- A strongly stable solution has localized existence and a pairwise
displacement estimate in terms of the field errors at the two solutions. -/
def IsVIStronglyStableSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K a ∧
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ),
      (∀ G, VIFieldPerturbationWithin K F a R ε G →
        ∃ x ∈ ball a R, IsVariationalInequalitySolution G 0 0 K x) ∧
      ∀ G, VIFieldPerturbationWithin K F a R ε G →
        ∀ H, VIFieldPerturbationWithin K F a R ε H →
          ∀ x ∈ ball a R, ∀ y ∈ ball a R,
            IsVariationalInequalitySolution G 0 0 K x →
              IsVariationalInequalitySolution H 0 0 K y →
                ‖x - y‖ ≤ c * ‖(G x - F x) - (H y - F y)‖

/-- A regular VI solution is semiregular and has nearby solutions for
every sufficiently small constant shift. -/
def IsVIRegularSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVISemiregularSolution K F a ∧
    ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε →
      ∃ x ∈ ball a R, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x

/-- A strongly regular VI solution has localized existence for small constant
shifts, and a Lipschitz estimate comparing any two such shifted solutions. -/
def IsVIStronglyRegularSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K a ∧
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ),
      (∀ q : E, ‖q‖ < ε →
        ∃ x ∈ ball a R, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x) ∧
      ∀ q : E, ‖q‖ < ε → ∀ q' : E, ‖q'‖ < ε →
        ∀ x ∈ ball a R, ∀ y ∈ ball a R,
          IsVariationalInequalitySolution (fun v => q + F v) 0 0 K x →
            IsVariationalInequalitySolution (fun v => q' + F v) 0 0 K y →
              ‖x - y‖ ≤ c * ‖q - q'‖

/-- Strong stability gives stability by comparison to the unperturbed field. -/
theorem IsVIStronglyStableSolution.isVIStableSolution (hF : Continuous F)
    (h : IsVIStronglyStableSolution K F a) : IsVIStableSolution K F a := by
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hb⟩ := h
  refine ⟨⟨ha, c, hc, R, hR, ε, hε, fun G hG hnear x hx hsol => ?_⟩, R, hR, ε, hε, hex⟩
  have hf : VIFieldPerturbationWithin K F a R ε F :=
    ⟨hF, fun _ _ => by simpa only [sub_self, norm_zero] using hε⟩
  simpa only [sub_self, sub_zero] using hb G ⟨hG, hnear⟩ F hf x hx a (mem_ball_self hR) hsol ha

/-- Strong regularity gives regularity by comparison to the zero shift. -/
theorem IsVIStronglyRegularSolution.isVIRegularSolution
    (h : IsVIStronglyRegularSolution K F a) : IsVIRegularSolution K F a := by
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hb⟩ := h
  have hzero : IsVariationalInequalitySolution (fun y => (0 : E) + F y) 0 0 K a := by
    simpa only [zero_add] using ha
  refine ⟨⟨ha, c, hc, R, hR, ε, hε, fun q hq x hx hsol => ?_⟩, R, hR, ε, hε, hex⟩
  simpa only [sub_zero] using
    hb q hq 0 (by simpa only [norm_zero] using hε) x hx a (mem_ball_self hR) hsol hzero

private theorem isVariationalInequalitySolution_const_of_isSolution {G : E → E} {x : E}
    (hx : IsVariationalInequalitySolution G 0 0 K x) :
    IsVariationalInequalitySolution (fun v => (G x - F x) + F v) 0 0 K x := by
  simp only [isVariationalInequalitySolution_zero_zero_iff, sub_add_cancel] at hx ⊢
  exact hx

/-- Strong regularity implies strong stability. The localized shift solution
map is Lipschitz. Brouwer's theorem applied to the field error composed
with that map gives a solution under a continuous perturbation. -/
theorem IsVIStronglyRegularSolution.isVIStronglyStableSolution [FiniteDimensional ℝ E]
    (hF : Continuous F) (h : IsVIStronglyRegularSolution K F a) :
    IsVIStronglyStableSolution K F a := by
  classical
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hb⟩ := h
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  let D := closedBall (0 : E) δ
  have hqε (q : D) : ‖(q : E)‖ < ε := by
    have hq : (q : E) ∈ closedBall (0 : E) δ := q.2
    rw [mem_closedBall, dist_zero_right] at hq
    exact hq.trans_lt hδε
  choose T hTR hTsol using fun q : D => hex q (hqε q)
  have hTdist (q q' : D) : dist (T q) (T q') ≤ c * dist q q' := by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hb q (hqε q) q' (hqε q') _ (hTR q) _ (hTR q') (hTsol q) (hTsol q')
  have hTc : Continuous T := (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) hTdist).continuous
  refine ⟨ha, c, hc, R, hR, δ, hδ, ?_, ?_⟩
  · intro G hG
    have hTloc (q : D) : T q ∈ K ∩ closedBall a R :=
      ⟨(isVariationalInequalitySolution_zero_zero_iff.mp (hTsol q)).1,
        ball_subset_closedBall (hTR q)⟩
    let V (q : D) := G (T q) - F (T q)
    have hVD (q : D) : V q ∈ D := by
      rw [mem_closedBall, dist_zero_right]
      exact (hG.2 (T q) (hTloc q)).le
    let H : C(D, D) := ⟨fun q => ⟨V q, hVD q⟩,
      ((hG.1.comp hTc).sub (hF.comp hTc)).subtype_mk hVD⟩
    have hDne : D.Nonempty := ⟨0, mem_closedBall_self hδ.le⟩
    obtain ⟨q, hq⟩ := Numlib.FixedPoint.brouwer_fixed_point D (convex_closedBall _ _)
      (isCompact_closedBall _ _) hDne H
    have he : G (T q) - F (T q) = (q : E) := congrArg Subtype.val hq
    refine ⟨T q, hTR q, ?_⟩
    have hs := hTsol q
    rw [isVariationalInequalitySolution_zero_zero_iff] at hs ⊢
    rwa [← he, sub_add_cancel] at hs
  · intro G hG H hH x hx y hy hxs hys
    let q := G x - F x
    let q' := H y - F y
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hxs).1
    have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hys).1
    have hq : ‖q‖ < ε := (hG.2 x ⟨hxK, ball_subset_closedBall hx⟩).trans hδε
    have hq' : ‖q'‖ < ε := (hH.2 y ⟨hyK, ball_subset_closedBall hy⟩).trans hδε
    exact hb q hq q' hq' x hx y hy (isVariationalInequalitySolution_const_of_isSolution hxs)
      (isVariationalInequalitySolution_const_of_isSolution hys)
