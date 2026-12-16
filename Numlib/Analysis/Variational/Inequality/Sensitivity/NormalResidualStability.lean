/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.RootStability
import Numlib.Analysis.Variational.Equation.StabilityDegree
import Numlib.Topology.Degree.IndexApproximation
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability

/-!
# Residual bounds and stability of the normal equation
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {a : E}

private theorem normalMap_continuous {J : E → E} (hF : Continuous J)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) :
    Continuous (variationalInequalityNormalMap K J) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hP := (lipschitzWith_bestApprox hne hcl hcv).continuous
  exact ((hF.comp hP).add continuous_id).sub hP

private theorem normalMap_continuous_of_continuousOn {J : E → E} (hF : ContinuousOn J K)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) :
    Continuous (variationalInequalityNormalMap K J) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hP := (lipschitzWith_bestApprox hne hcl hcv).continuous
  have hJP := hF.comp_continuous hP (bestApprox_mem hne hcl hcv)
  exact (hJP.add continuous_id).sub hP

/-- Stability of the normal equation at the canonical preimage yields
stability of the variational inequality at its solution. -/
theorem IsEquationStableZero.isVIStableSolution_of_normalMap_of_continuousOn
    (h : IsEquationStableZero univ (variationalInequalityNormalMap K F) (a - F a))
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : ContinuousOn F K) (hFa : ContinuousAt F a)
    (ha : IsVariationalInequalitySolution F 0 0 K a) :
    IsVIStableSolution K F a := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let z := a - F a
  let N := variationalInequalityNormalMap K F
  let P := bestApprox K
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hne : K.Nonempty := ⟨a, haK⟩
  have hPz : P z = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp ha)).symm
  have hNc : ContinuousOn N univ :=
    (normalMap_continuous_of_continuousOn hF hne hcl hcv).continuousOn
  obtain ⟨c, hc, hb⟩ := (h.isEquationRegularZero hNc).eventually_error_bound hNc
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  have hclose : ∀ᶠ x in 𝓝 a, x - F x ∈ ball z (R / 2) :=
    (continuous_id.continuousAt.sub hFa : ContinuousAt (fun x => x - F x) a)
      (ball_mem_nhds z (half_pos hR))
  obtain ⟨r, hr, hclose'⟩ := Metric.eventually_nhds_iff_ball.mp hclose
  obtain ⟨U₀, hU₀⟩ := h.1.1.2
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU₀.isOpen z hU₀.mem
  let s := min ρ (r / 2)
  have hs : 0 < s := lt_min hρ (half_pos hr)
  let U := ball z s
  have hU : IsEquationRootNeighborhood univ N z U :=
    hU₀.mono ((ball_subset_ball (min_le_left _ _)).trans hρU) isOpen_ball (mem_ball_self hs)
  obtain ⟨δ, hδ, hex⟩ := h.2 U hU
  let ε := min δ (R / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hR)
  have hpert (G : E → E) (hG : VIFieldPerturbationWithin K F a r ε G) :
      EquationPerturbationWithin univ N (closure U) δ (variationalInequalityNormalMap K G) := by
    refine ⟨(normalMap_continuous hG.1 hne hcl hcv).continuousOn, fun y hy => ?_⟩
    have hy' : dist y z ≤ s := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    have hPy : dist (P y) a ≤ s := by
      rw [← hPz]
      have hD := (lipschitzWith_bestApprox hne hcl hcv).dist_le_mul y z
      rw [NNReal.coe_one, one_mul] at hD
      exact hD.trans hy'
    have hPy' : P y ∈ closedBall a r :=
      mem_closedBall.mpr (hPy.trans ((min_le_right _ _).trans (half_lt_self hr).le))
    have hGclose := hG.2 (P y) ⟨bestApprox_mem hne hcl hcv y, hPy'⟩
    have he : variationalInequalityNormalMap K G y - N y = G (P y) - F (P y) := by
      simp only [variationalInequalityNormalMap, N, P]
      abel
    rw [he]
    exact hGclose.trans_le (min_le_left _ _)
  refine ⟨⟨ha, c, hc, r, hr, ε, hε, ?_⟩, r, hr, ε, hε, ?_⟩
  · intro G _ hGc x hx hxs
    let y := x - G x
    have hdiff : dist y (x - F x) = ‖G x - F x‖ := by
      simp only [dist_eq_norm, y, sub_sub_sub_cancel_left, norm_sub_rev]
    have hGx := hGc x ⟨hxs.1, ball_subset_closedBall hx⟩
    have hyz : y ∈ ball z R := by
      have he := dist_triangle y (x - F x) z
      rw [hdiff] at he
      have hl := mem_ball.mp (hclose' x hx)
      have hGx' : ‖G x - F x‖ < R / 2 := hGx.trans_le (min_le_right _ _)
      exact mem_ball.mpr (he.trans_lt (by linarith))
    have hPx : P y = x := (sub_eq_zero.mp
      ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp hxs)).symm
    have hNy : N y = F x - G x := by
      change F (P y) + y - P y = _
      rw [hPx]
      dsimp only [y]
      abel
    have hbound := norm_bestApprox_sub_bestApprox_le hne hcl hcv y z
    change ‖P y - P z‖ ≤ ‖y - z‖ at hbound
    rw [hPx, hPz] at hbound
    have hb := hball y hyz
    change ‖y - z‖ ≤ c * ‖N y‖ at hb
    rw [hNy, norm_sub_rev (F x)] at hb
    exact hbound.trans hb
  · intro G hG
    obtain ⟨y, hy, hz⟩ := hex _ (hpert G hG)
    have hPy := (lipschitzWith_bestApprox hne hcl hcv).dist_le_mul y z
    change dist (P y) (P z) ≤ (↑(1 : ℝ≥0) : ℝ) * dist y z at hPy
    rw [hPz, NNReal.coe_one, one_mul] at hPy
    have hy' : dist y z < s := mem_ball.mp hy
    exact ⟨P y, mem_ball.mpr (hPy.trans_lt (hy'.trans_le
      ((min_le_right _ _).trans (half_lt_self hr).le))),
      ((variationalInequalityNormalMap_eq_zero_iff hne hcl hcv).mp hz).1⟩

/-- Stability of the normal equation yields VI stability when the field
is continuous on its ambient space. -/
theorem IsEquationStableZero.isVIStableSolution_of_normalMap
    (h : IsEquationStableZero univ (variationalInequalityNormalMap K F) (a - F a))
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a) :
    IsVIStableSolution K F a :=
  h.isVIStableSolution_of_normalMap_of_continuousOn hcl hcv hF.continuousOn hF.continuousAt ha

/-- Semistability of the VI and local Lipschitz control on the field give a
linear residual bound for the associated normal equation. -/
theorem IsVISemistableSolution.eventually_norm_sub_le_mul_norm_normalMap
    (h : IsVISemistableSolution K F a) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0}
    (hL : LipschitzOnWith L F (ball a δ)) :
    ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 (a - F a),
      ‖y - (a - F a)‖ ≤ c * ‖variationalInequalityNormalMap K F y‖ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let z := a - F a
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  have ha := h.1
  have hne : K.Nonempty := ⟨a, ha.1⟩
  have hPz : P z = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp ha)).symm
  have hNz : N z = 0 := by
    change F (P z) + z - P z = 0
    rw [hPz]
    dsimp only [z]
    abel
  have hPc := (lipschitzWith_bestApprox hne hcl hcv).continuous
  have hNc := normalMap_continuous hF hne hcl hcv
  obtain ⟨_, c, hc, R, hR, ε, hε, hsemi⟩ :=
    (isVISemistableSolution_iff_isVISemiregularSolution hF).mp h
  have hnearP : ∀ᶠ y in 𝓝 z, P y ∈ ball a R ∧ P y ∈ ball a δ := by
    have hnear : ball a R ∩ ball a δ ∈ 𝓝 (P z) := by
      rw [hPz]
      exact inter_mem (ball_mem_nhds _ hR) (ball_mem_nhds _ hδ)
    exact (show ContinuousAt P z from hPc.continuousAt).eventually hnear
  have hnearN : ∀ᶠ y in 𝓝 z, ‖N y‖ < ε :=
    (show ContinuousAt N z from hNc.continuousAt).norm.eventually_lt continuousAt_const
      (by simpa only [hNz, norm_zero] using hε)
  refine ⟨1 + (1 + (L : ℝ)) * c, by positivity, ?_⟩
  filter_upwards [hnearP, hnearN] with y hy hy'
  have hNs : variationalInequalityNormalMap K (fun x => -N y + F x) y = 0 := by
    rw [variationalInequalityNormalMap_add_const]
    exact neg_add_cancel (N y)
  have hPy := ((variationalInequalityNormalMap_eq_zero_iff hne hcl hcv).mp hNs).1
  have hb : ‖P y - a‖ ≤ c * ‖N y‖ := by
    simpa only [norm_neg] using hsemi (-N y) (by simpa only [norm_neg] using hy') (P y) hy.1 hPy
  have hFdiff := hL.norm_sub_le hy.2 (mem_ball_self hδ)
  have he : y - z = (N y + (P y - a)) - (F (P y) - F a) := by
    dsimp only [N, P, z, variationalInequalityNormalMap]
    abel
  rw [he]
  calc
    _ ≤ (‖N y‖ + ‖P y - a‖) + ‖F (P y) - F a‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖N y‖ + ‖P y - a‖) + (L : ℝ) * ‖P y - a‖ := add_le_add le_rfl hFdiff
    _ = ‖N y‖ + (1 + (L : ℝ)) * ‖P y - a‖ := by ring
    _ ≤ ‖N y‖ + (1 + (L : ℝ)) * (c * ‖N y‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

/-- Semistability of the VI forces any Bouligand derivative of its normal
map to have a trivial kernel. -/
theorem IsVISemistableSolution.bouligandDerivative_normalMap_kernel_eq_zero
    (h : IsVISemistableSolution K F a) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0}
    (hL : LipschitzOnWith L F (ball a δ)) {B : E → E}
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F) B (a - F a))
    (v : E) (hv : B v = 0) : v = 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨a, h.1.1⟩
  obtain ⟨z, hz, hzero⟩ :=
    (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hcv).mp h.1
  have he := ((variationalInequalityNormalMap_eq_zero_iff hne hcl hcv).mp hzero).2
  rw [← hz] at he
  subst z
  have hb := h.eventually_norm_sub_le_mul_norm_normalMap hcl hcv hF hδ hL
  have hb' : ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 (a - F a),
      ‖y - (a - F a)‖ ≤ c * ‖variationalInequalityNormalMap K F y -
        variationalInequalityNormalMap K F (a - F a)‖ := by
    simpa only [hzero, sub_zero] using hb
  obtain ⟨c, _, hker⟩ := hB.eventually_norm_sub_le_mul_norm_sub_iff.mp hb'
  simpa only [hv, norm_zero, mul_zero, norm_le_zero_iff] using hker v

/-- A Bouligand model of the normal map with trivial kernel and nonzero
translated index yields a stable VI solution. -/
theorem HasBouligandDerivativeAt.isVIStableSolution_of_normalMap_index_ne_zero_of_continuousOn
    (d : BrouwerDegree E) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hF : ContinuousOn F K) (hFa : ContinuousAt F a)
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    {B : E → E}
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F) B (a - F a))
    (hker : ∀ v, B v = 0 → v = 0)
    (hi : d.index (fun y => B (y - (a - F a))) (a - F a) ≠ 0) :
    IsVIStableSolution K F a := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let z := a - F a
  let Γ (y : E) := B (y - z)
  let N := variationalInequalityNormalMap K F
  have hne : K.Nonempty := ⟨a, ha.1⟩
  have hNc : Continuous N := normalMap_continuous_of_continuousOn hF hne hcl hcv
  obtain ⟨y, hy, hzero⟩ :=
    (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hcv).mp ha
  have he := ((variationalInequalityNormalMap_eq_zero_iff hne hcl hcv).mp hzero).2
  rw [← hy] at he
  rw [he] at hzero
  have hNz : N z = 0 := hzero
  have hΓz : Γ z = 0 := by
    change B (z - z) = 0
    rw [sub_self]
    simpa using hB.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨K₀, W, hW, hKW⟩ := hB.1
  have hΓc : Continuous Γ := (hB.lipschitzWith hW hKW).continuous.comp
    (continuous_id.sub continuous_const)
  obtain ⟨c, hc, hb⟩ := hB.exists_lower_growth hker
  have hi' := (d.index_eq_of_firstOrderApproximation (U := univ) isOpen_univ (mem_univ z)
    hNc.continuousOn hΓc.continuousOn
    (by simpa only [hzero, sub_zero] using hB.isLittleO_error) hc
    (Eventually.of_forall fun x => by simpa only [Γ, hΓz, sub_zero] using hb (x - z))).2.2
  have hbound : ∃ c > 0, ∀ᶠ y in 𝓝 z, ‖y - z‖ ≤ c * ‖N y‖ := by
    simpa only [hzero, sub_zero] using hB.eventually_norm_sub_le_mul_norm_sub_of_kernel hker
  have hstable := BrouwerDegree.isEquationStableZero_of_index_ne_zero (d := d)
    univ_mem hNc.continuousOn hNz hbound (hi'.symm ▸ hi)
  exact hstable.isVIStableSolution_of_normalMap_of_continuousOn hcl hcv hF hFa ha

/-- A nonzero normal-map index and a zero-free directional model give VI
stability for an ambient-continuous field. -/
theorem HasBouligandDerivativeAt.isVIStableSolution_of_normalMap_index_ne_zero
    (d : BrouwerDegree E) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hF : Continuous F) (ha : IsVariationalInequalitySolution F 0 0 K a)
    {B : E → E}
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K F) B (a - F a))
    (hker : ∀ v, B v = 0 → v = 0)
    (hi : d.index (fun y => B (y - (a - F a))) (a - F a) ≠ 0) :
    IsVIStableSolution K F a :=
  hB.isVIStableSolution_of_normalMap_index_ne_zero_of_continuousOn
    d hcl hcv hF.continuousOn hF.continuousAt ha hker hi
