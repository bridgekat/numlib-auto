/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Model
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.KKTSecondOrderIsolation

/-!
# Strong and isolated local minima under strict critical-cone curvature
-/

open Constrained Filter InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n p m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin p → ℝ) × (Fin m → ℝ))

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

local notation "K" => equation_1_3_4 h g
local notation "C" => viCriticalCone K (gradient f) x
local notation "H" a => hessianOperator (kktLagrangian f h g a.1 a.2) x

/-- Stationarity of the homogeneous quadratic program (3.3.18) agrees
with the corresponding conic complementarity system. -/
theorem equation_3_3_18_stationarity_iff {S : Set E} (hS : Convex ℝ S)
    (hcone : ConvexAnalysis.IsCone S) (hzero : (0 : E) ∈ S) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E} :
    equation_1_3_3 S (Subproblem.quadModel 0 A) v ↔ Complementarity.IsSolution S A v := by
  have hg : gradient (Subproblem.quadModel 0 A) v = A v := by
    simpa only [zero_add] using (Subproblem.hasGradientAt_quadModel (g := 0) hA v).gradient
  rw [← Complementarity.isVariationalInequalitySolution_iff hcone hzero,
    isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hv, hs⟩
    refine ⟨hv, fun w hw => ?_⟩
    have hd := sub_mem_posTangentConeAt_of_segment_subset (hS.segment_subset hv hw)
    have he := hs (v + (w - v)) ⟨w - v, hd, rfl⟩
    simpa only [hg, add_sub_cancel_left] using he
  · rintro ⟨hv, hs⟩
    refine ⟨hv, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    simpa only [hg, add_sub_cancel_left] using inner_nonneg_on_posTangentConeAt hs hd

private theorem nlp_kkt_of_mfcq_stationary (hx : equation_1_3_3 K f x)
    (hq : IsMFCQPoint h g x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) :
    ∃ a : M, IsVIKKTPoint (gradient f) h g x a.1 a.2 := by
  have hab := hq.isAbadiePoint (fun j => (hh j).hasStrictFDerivAt_fderiv (by norm_num))
    (fun i => (hg i).differentiableAt (by norm_num))
  obtain ⟨μ, lam, hkl⟩ : ∃ μ lam, IsVIKKTPoint (gradient f) h g x μ lam := by
    refine exists_kkt_of_linearized_feasible_directions hx.1 fun d hd hdi => ?_
    have hdir : d ∈ tangentCone K x := by
      rw [show tangentCone K x = posTangentConeAt (feasible h g) x from rfl, hab.2]
      exact mem_linearizationCone_iff.mpr ⟨hd, hdi⟩
    simpa only [toDual_apply_apply, add_sub_cancel_left] using hx.2 (x + d) ⟨d, hdir, rfl⟩
  exact ⟨(μ, lam), hkl⟩

private theorem criticalCone_uniform_curvature {a : M} {D : E →L[ℝ] E}
    (hpos : ∀ d ∈ Constrained.criticalCone (fun j => fderiv ℝ (h j)) g
      (fun i => fderiv ℝ (g i)) x a.2, d ≠ 0 → 0 < inner ℝ d (D d)) :
    ∃ b > (0 : ℝ), ∀ d ∈ Constrained.criticalCone (fun j => fderiv ℝ (h j)) g
      (fun i => fderiv ℝ (g i)) x a.2, d ≠ 0 → b * ‖d‖ ^ 2 ≤ inner ℝ d (D d) := by
  let T := Constrained.criticalCone (fun j => fderiv ℝ (h j)) g
    (fun i => fderiv ℝ (g i)) x a.2
  let S := T ∩ sphere (0 : E) 1
  let Q (d : E) := inner ℝ d (D d)
  have hTc : IsClosed T := by
    let eq (i : Fin m) := {v : E | fderiv ℝ (g i) x v = 0}
    let le (i : Fin m) := {v : E | fderiv ℝ (g i) x v ≤ 0}
    have heq : T = (⋂ j, {v : E | fderiv ℝ (h j) x v = 0}) ∩
        ((⋂ i ∈ activeSet g x, ⋂ _ : 0 < a.2 i, eq i) ∩
          (⋂ i ∈ activeSet g x, ⋂ _ : a.2 i = 0, le i)) := by
      ext d
      simp [T, eq, le]
    rw [heq]
    refine (isClosed_iInter fun j =>
      isClosed_eq (fderiv ℝ (h j) x).continuous continuous_const).inter ?_
    exact
      ((isClosed_biInter fun i _ => isClosed_iInter fun _ =>
        isClosed_eq (fderiv ℝ (g i) x).continuous continuous_const).inter
      (isClosed_biInter fun i _ => isClosed_iInter fun _ =>
        isClosed_le (fderiv ℝ (g i) x).continuous continuous_const))
  have hQ : Continuous Q := continuous_id.inner D.continuous
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hTc
  obtain ⟨b, hb, hbS⟩ : ∃ b > (0 : ℝ), ∀ w ∈ S, b ≤ Q w := by
    by_cases hne : S.Nonempty
    · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne hQ.continuousOn
      refine ⟨Q w, hpos w hw.1 ?_, fun d hd => hmin hd⟩
      intro he
      have hw' := hw.2
      simp [he] at hw'
    · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  refine ⟨b, hb, fun d hd hn => ?_⟩
  let q := ‖d‖⁻¹ • d
  have hr : 0 < ‖d‖ := norm_pos_iff.mpr hn
  have hq : q ∈ S := by
    have ⟨he, hp, hz⟩ := mem_criticalCone.mp hd
    refine ⟨mem_criticalCone.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      simp only [q, map_smul, he j, smul_zero]
    · intro i hi hpi
      simp only [q, map_smul, hp i hi hpi, smul_zero]
    · intro i hi hzi
      rw [show q = ‖d‖⁻¹ • d from rfl, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (hz i hi hzi)
    · simp [q, norm_smul, hr.ne']
  have hscale : Q q = ‖d‖⁻¹ ^ 2 * Q d := by
    simp only [Q, q, D.map_smul, real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]
  calc
    b * ‖d‖ ^ 2 = ‖d‖ ^ 2 * b := mul_comm _ _
    _ ≤ ‖d‖ ^ 2 * Q q := mul_le_mul_of_nonneg_left (hbS q hq) (sq_nonneg _)
    _ = Q d := by rw [hscale]; field_simp

set_option maxHeartbeats 800000 in
-- The perturbation calculation compares two scalar Lagrangian Hessians on the critical cone.
/-- **Corollary 3.3.20** of [facchinei2003finite]. Strict copositivity on the
critical cone for every KKT multiplier proves quadratic growth and isolates the local minimum. -/
theorem corollary_3_3_20 (hx : equation_1_3_3 K f x)
    (hq : IsMFCQPoint h g x) (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hpos : ∀ a ∈ viKKTMultiplierSet h g (gradient f) x,
      ∀ d ∈ C, d ≠ 0 → 0 < inner ℝ d ((H a) d)) :
    definition_3_3_17_a K f x ∧ definition_3_3_17_c K f x := by
  obtain ⟨a, ha⟩ := nlp_kkt_of_mfcq_stationary hx hq hh hg
  have hAb := hq.isAbadiePoint (fun j => (hh j).hasStrictFDerivAt_fderiv (by norm_num))
    (fun i => (hg i).differentiableAt (by norm_num))
  have hCrit := criticalConeAt_eq_criticalCone_of_isVIKKTPoint hAb ha
  obtain ⟨b, hb, hbound⟩ := criticalCone_uniform_curvature (a := a) (D := H a) (by
    rw [← hCrit]
    exact hpos a ha)
  let c := b / 4
  have hc : 0 < c := div_pos hb (by norm_num)
  let N (y : E) := ‖y - x‖ ^ 2
  let fp := f - c • N
  have hdis : ContDiffAt ℝ 2 (fun y : E => y - x) x :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hN : ContDiffAt ℝ 2 N x := hdis.norm_sq ℝ
  have hfp : ContDiffAt ℝ 2 fp x := hf.sub (hN.const_smul c)
  have hNd : fderiv ℝ N x = 0 := by
    have hdx : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x
    rw [show fderiv ℝ N x = _ from hdx.norm_sq.fderiv, sub_self]
    ext z
    simp
  have hfd : fderiv ℝ fp x = fderiv ℝ f x := by
    rw [show fderiv ℝ fp x = _ from
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.sub
        ((hN.differentiableAt (by norm_num)).hasFDerivAt.const_smul c)).fderiv, hNd,
      smul_zero, sub_zero]
  have hka : IsKKTPoint (fderiv ℝ fp) h (fun j => fderiv ℝ (h j))
      g (fun i => fderiv ℝ (g i)) x a.1 a.2 := by
    refine ⟨ha.feasible_eq, ha.feasible_ineq, ?_, ha.nonneg, ha.complementary⟩
    rw [hfd, ← toDual_gradient]
    exact ha.stationary
  have hLf := contDiffAt_kktLagrangian (l := a.1) (μ := a.2) hf hh hg
  have hL : kktLagrangian fp h g a.1 a.2 = kktLagrangian f h g a.1 a.2 - c • N := by
    ext y
    simp only [kktLagrangian, fp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDnorm (d : E) : iteratedFDeriv ℝ 2 N x (fun _ => d) = 2 * ‖d‖ ^ 2 := by
    rw [iteratedFDeriv_two_apply]
    have hr := fderiv_fderiv_norm_sq_apply (h := fun y : E => y - x) (sub_self x) hdis d
    have hdx : fderiv ℝ (fun y : E => y - x) x = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id x).sub_const x).fderiv
    rw [hdx, ContinuousLinearMap.id_apply] at hr
    exact hr
  have hmin : IsLocalMinOn fp K x := by
    apply IsStrictLocalMinOn.isLocalMinOn
    refine isStrictLocalMinOn_of_secondOrder_sufficient hka hfp hh hg
      (hfp.differentiableAt (by norm_num)).hasFDerivAt
      (fun j => ((hh j).differentiableAt (by norm_num)).hasFDerivAt)
      (fun i => ((hg i).differentiableAt (by norm_num)).hasFDerivAt) ?_
    intro d hd hdn
    have hcN : ContDiffAt ℝ 2 (c • N) x := hN.const_smul c
    rw [hL, iteratedFDeriv_sub_apply hLf hcN, iteratedFDeriv_const_smul_apply hN]
    simp only [sub_apply, smul_apply,
      smul_eq_mul, hDnorm]
    have hcurv := hbound d hd hdn
    have hinner := inner_hessianOperator_apply hLf d d
    have htup : (![d, d] : Fin 2 → E) = (fun _ => d) := by ext i; fin_cases i <;> rfl
    rw [htup] at hinner
    have hplus : 0 < b * ‖d‖ ^ 2 := mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr hdn))
    unfold c
    nlinarith only [hinner, hcurv, hplus]
  have hgrowth : definition_3_3_17_c K f x := by
    change ∀ᶠ y in 𝓝[K] x, fp x ≤ fp y at hmin
    refine ⟨hx.1, c, hc, hmin.mono fun y hy => ?_⟩
    dsimp only [fp, N, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy
    rw [sub_self, norm_zero] at hy
    linarith only [hy]
  have hstat := proposition_3_3_19 hx hq hf hh hg fun a ha d hd => by
    by_contra hn
    obtain ⟨hmem, _, horth⟩ := Complementarity.isSolution_iff.mp hd
    exact (hpos a ha d hmem hn).ne' horth
  obtain ⟨U, hU, hiso⟩ := hstat
  have hnear := hf.eventually (by decide)
  have HN := inter_mem hU hnear
  refine ⟨⟨_, HN, ?_⟩, hgrowth⟩
  ext y
  constructor
  · rintro ⟨⟨hy, hly⟩, hyU, hyF⟩
    have hcF : ContDiffAt ℝ 2 f y := hyF
    have hs := equation_1_3_3_of_isLocalMinOn hy hly (hcF.differentiableAt (by norm_num))
    have he : y ∈ {y | equation_1_3_3 K f y} ∩ U := ⟨hs, hyU⟩
    rwa [hiso] at he
  · intro hy
    obtain rfl := mem_singleton_iff.mp hy
    refine ⟨⟨hx.1, ?_⟩, mem_of_mem_nhds HN⟩
    obtain ⟨_, b', hb', hbgrowth⟩ := hgrowth
    exact hbgrowth.mono fun z hz => le_trans
      (le_add_of_nonneg_right (mul_nonneg hb'.le (sq_nonneg ‖z - y‖))) hz

end FacchineiPang.Chapter03
