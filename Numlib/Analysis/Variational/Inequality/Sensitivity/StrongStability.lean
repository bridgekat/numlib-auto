/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability
import Numlib.ThirdParty.FixedPoint.Brouwer

/-!
# Stability and regularity of a VI solution
-/

open Filter Metric Set Topology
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

/-- Strong regularity of a continuous field implies strong stability of
any field agreeing with it near the solution. The Lipschitz shift map stays
in the neighborhood of agreement when the shift tolerance is small. -/
theorem IsVIStronglyRegularSolution.isVIStronglyStableSolution_of_eventuallyEq
    [FiniteDimensional ℝ E] (hF : Continuous F) (h : IsVIStronglyRegularSolution K F a)
    {G : E → E} (hEq : F =ᶠ[𝓝 a] G) : IsVIStronglyStableSolution K G a := by
  classical
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hb⟩ := h
  obtain ⟨r, hr, heq⟩ := Metric.mem_nhds_iff.mp hEq
  let ρ := min R (r / 2)
  have hρ : 0 < ρ := lt_min hR (half_pos hr)
  have hρR : ρ ≤ R := min_le_left _ _
  have hρr : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hag (x : E) (hx : x ∈ closedBall a ρ) : F x = G x :=
    heq (closedBall_subset_ball hρr hx)
  have haEq := hag a (mem_closedBall_self hρ.le)
  have haG : IsVariationalInequalitySolution G 0 0 K a := by
    rw [isVariationalInequalitySolution_zero_zero_iff] at ha ⊢
    rwa [← haEq]
  let δ := min (ε / 2) (ρ / (2 * c))
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos hρ (by positivity))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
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
  have hTρ (q : D) : T q ∈ ball a ρ := by
    have hzε : ‖(0 : E)‖ < ε := by simpa using hε
    have hza : IsVariationalInequalitySolution (fun y => (0 : E) + F y) 0 0 K a := by
      simpa only [zero_add] using ha
    have hle := hb q (hqε q) 0 hzε _ (hTR q) _ (mem_ball_self hR) (hTsol q) hza
    have hq : ‖(q : E)‖ ≤ δ := by simpa only [D, mem_closedBall, dist_zero_right] using q.2
    have hbound : c * ‖(q : E)‖ ≤ ρ / 2 := by
      calc
        c * ‖(q : E)‖ ≤ c * (ρ / (2 * c)) :=
          mul_le_mul_of_nonneg_left (hq.trans (min_le_right _ _)) hc.le
        _ = ρ / 2 := by field_simp
    rw [mem_ball, dist_eq_norm]
    rw [sub_zero] at hle
    exact (hle.trans hbound).trans_lt (half_lt_self hρ)
  refine ⟨haG, c, hc, ρ, hρ, δ, hδ, ?_, ?_⟩
  · intro J hJ
    have hTloc (q : D) : T q ∈ K ∩ closedBall a ρ :=
      ⟨(isVariationalInequalitySolution_zero_zero_iff.mp (hTsol q)).1,
        ball_subset_closedBall (hTρ q)⟩
    let V (q : D) := J (T q) - F (T q)
    have hVD (q : D) : V q ∈ D := by
      rw [mem_closedBall, dist_zero_right]
      change ‖J (T q) - F (T q)‖ ≤ δ
      rw [hag _ (hTloc q).2]
      exact (hJ.2 (T q) (hTloc q)).le
    let H : C(D, D) := ⟨fun q => ⟨V q, hVD q⟩,
      ((hJ.1.comp hTc).sub (hF.comp hTc)).subtype_mk hVD⟩
    have hDne : D.Nonempty := ⟨0, mem_closedBall_self hδ.le⟩
    obtain ⟨q, hq⟩ := Numlib.FixedPoint.brouwer_fixed_point D (convex_closedBall _ _)
      (isCompact_closedBall _ _) hDne H
    have he : J (T q) - F (T q) = (q : E) := congrArg Subtype.val hq
    refine ⟨T q, hTρ q, ?_⟩
    have hs := hTsol q
    rw [isVariationalInequalitySolution_zero_zero_iff] at hs ⊢
    rwa [← he, sub_add_cancel] at hs
  · intro J hJ H hH x hx y hy hxs hys
    let q := J x - F x
    let q' := H y - F y
    have hxG := hag x (ball_subset_closedBall hx)
    have hyG := hag y (ball_subset_closedBall hy)
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hxs).1
    have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hys).1
    have hq : ‖q‖ < ε := by
      change ‖J x - F x‖ < ε
      rw [hxG]
      exact (hJ.2 x ⟨hxK, ball_subset_closedBall hx⟩).trans hδε
    have hq' : ‖q'‖ < ε := by
      change ‖H y - F y‖ < ε
      rw [hyG]
      exact (hH.2 y ⟨hyK, ball_subset_closedBall hy⟩).trans hδε
    rw [← hxG, ← hyG]
    exact hb q hq q' hq' x (ball_subset_ball hρR hx) y (ball_subset_ball hρR hy)
      (isVariationalInequalitySolution_const_of_isSolution hxs)
      (isVariationalInequalitySolution_const_of_isSolution hys)

/-- Strong regularity implies strong stability for a continuous field. -/
theorem IsVIStronglyRegularSolution.isVIStronglyStableSolution [FiniteDimensional ℝ E]
    (hF : Continuous F) (h : IsVIStronglyRegularSolution K F a) :
    IsVIStronglyStableSolution K F a :=
  h.isVIStronglyStableSolution_of_eventuallyEq hF (EventuallyEq.refl _ _)
