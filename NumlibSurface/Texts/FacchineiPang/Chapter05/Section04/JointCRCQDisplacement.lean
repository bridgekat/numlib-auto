/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.WeightedParametricStability

/-!
# Linear displacement of parametric VI solutions under joint CRCQ
-/

open AffineVI Constrained ConvexAnalysis Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "V" => E × P
local notation "K" => parametricInequalityFeasible

set_option maxHeartbeats 1200000 in
-- Derive the fixed directional model and the moving projector's uniform local Lipschitz estimate.
/-- **Theorem 5.4.5** of [facchinei2003finite] under joint CRCQ. The
(R_0) pencil of a single base multiplier suffices for local existence
and linear displacement of every nearby solution. -/
theorem theorem_5_4_5_of_joint_crcq
    {g : Fin k → V → ℝ} {F : V → E} {x : E} {p₀ : P} {δ L₁ : ℝ}
    (hcv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hF : Continuous F) (hF₀ : ContDiffAt ℝ 1 (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hδ : 0 < δ) (h₁ : 0 ≤ L₁)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K g p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * ‖p - p₀‖)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsJointInequalityCRCQPoint g (x, p₀))
    (hR : let g₀ (i : Fin k) (y : E) := g i (y, p₀)
      let F₀ (y : E) := F (y, p₀)
      ∃ ell ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x),
        ∀ τ ≥ (0 : ℝ), IsRZero (criticalConeAt (K g p₀) x (-F₀ x))
          ((fixedInequalityLagrangianJacobian F₀ g₀ x ell).toEuclideanLin +
            τ • projectionNewtonMetric g₀ Finset.univ x (WithLp.toLp 2 fun i => ell i))) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y) ∧
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y →
        ‖y - x‖ ≤ c * ‖p - p₀‖ := by
  classical
  let F₀ (y : E) := F (y, p₀)
  let g₀ (i : Fin k) (y : E) := g i (y, p₀)
  let z := x - F₀ x
  let Y := parametricInequalityProjector g
  have hgc (p : P) (i : Fin k) : Continuous (fun y : E => g i (y, p)) :=
    (hcv p i).locallyLipschitz.continuous
  have hK (p : P) : K g p = ⋂ i, {y | g i (y, p) ≤ 0} := by ext y; simp
  have hcl (p : P) : IsClosed (K g p) := by
    rw [hK]
    exact isClosed_iInter fun i => isClosed_le (hgc p i) continuous_const
  have hco (p : P) : Convex ℝ (K g p) := by
    rw [hK]
    exact convex_iInter fun i => by simpa using (hcv p i).convex_le 0
  have hp : Y (z, p₀) = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨x, hx.1⟩
      (hcl p₀) (hco p₀)).mp hx)).symm
  have hgy (i : Fin k) : ContDiffAt ℝ 2 (g i) (Y (z, p₀), p₀) := hp.symm ▸ hg i
  have hMy : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g₀ (Y (z, p₀)) := hp.symm ▸ hM
  have hCy : IsJointInequalityCRCQPoint g (Y (z, p₀), p₀) := hp.symm ▸ hC
  obtain ⟨U, charts, hU, hzU, hpc⟩ :=
    exists_open_piecewiseC1_parametricInequalityProjector g hgc hcv (z, p₀) hgy hMy hCy
  obtain ⟨r, hr, hUr, L₂, hLip⟩ := hpc.exists_lipschitzOnWith hU hzU
  have hPpar : ∀ᶠ p in 𝓝 p₀, ∀ w ∈ ball z r,
      ‖bestApprox (K g p) w - bestApprox (K g p₀) w‖ ≤ (L₂ : ℝ) * ‖p - p₀‖ := by
    filter_upwards [ball_mem_nhds p₀ hr] with p hp' w hw
    have hwp : (w, p) ∈ ball (z, p₀) r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hw, hp'⟩
    have hw₀ : (w, p₀) ∈ ball (z, p₀) r := by
      rw [mem_ball, dist_prod_same_right]
      exact hw
    have hd := hLip.dist_le_mul _ hwp _ hw₀
    rw [dist_prod_same_left] at hd
    simpa only [dist_eq_norm] using hd
  have hnear : ∀ᶠ p in 𝓝 p₀, (K g p).Nonempty := by
    have h := eventually_parametricInequalityProjector_feasible g hgc hcv (z, p₀)
      (fun i => (hgy i).of_le (by decide)) hMy
    have ht : Tendsto (fun p : P => (z, p)) (𝓝 p₀) (𝓝 (z, p₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (ht.eventually h).mono fun p hp' => ⟨Y (z, p), hp'.1⟩
  have hP : ∀ᶠ w in 𝓝 z,
      ContinuousAt (fun q : P × E => bestApprox (K g q.1) q.2) (p₀, w) := by
    have ht : Tendsto (fun w : E => (w, p₀)) (𝓝 z) (𝓝 (z, p₀)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually (hU.mem_nhds hzU)] with w hw
    have hY : ContinuousAt Y (w, p₀) := ((hpc.1.1 (w, p₀) hw).continuousAt (hU.mem_nhds hw))
    have hswap : ContinuousAt (Prod.swap : P × E → E × P) (p₀, w) := continuous_swap.continuousAt
    change ContinuousAt (Y ∘ Prod.swap) (p₀, w)
    exact ContinuousAt.comp (f := Prod.swap) (g := Y) (x := (p₀, w)) hY hswap
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hM₀ : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g₀ x := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rwa [he] at hM
  obtain ⟨C, hCeq, hCpoly, _, hB, _, hModel⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF₀ (hgc p₀) hg₀
      (hcv p₀) hx hM₀ hC.fixed_slice
  let D := bouligandDerivative (bestApprox (K g p₀)) z
  let A := (fderiv ℝ F₀ x).toLinearMap
  obtain ⟨ell, hell, hR⟩ := hR
  have hell' : ell ∈ inequalityMultiplierSet (Finset.univ.filter (fun j => g₀ j x = 0))
      (fun j => gradient (g₀ j) x) (F₀ x) := by
    have hI : ((Finset.univ.filter (fun j => g₀ j x = 0) : Finset (Fin k)) : Set (Fin k)) =
        activeSet g₀ x := by ext i; simp [activeSet]
    rwa [hI]
  obtain ⟨_, hRep, hm⟩ := hModel ell hell'
  let M := projectionNewtonMetric g₀ Finset.univ x (WithLp.toLp 2 fun i => ell i)
  change (C : Set E) = criticalConeAt (K g p₀) x (-F₀ x) at hCeq
  change (fixedInequalityLagrangianJacobian F₀ g₀ x ell).toEuclideanLin = A + M - 1 at hm
  have hR' (τ : ℝ) (hτ : 0 ≤ τ) : IsRZero (C : Set E) (A + M - 1 + τ • M) := by
    rw [hCeq, ← hm]
    exact hR τ hτ
  have hpx : bestApprox (inequalityFeasible g₀) z = x := hp
  have hg₀' (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) (bestApprox (inequalityFeasible g₀) z) := by
    rw [hpx]
    exact hg₀ i
  have hC₀' : IsInequalityCRCQPoint g₀ (bestApprox (inequalityFeasible g₀) z) := by
    rw [hpx]
    exact hC.fixed_slice
  have hProj : HasBouligandDerivativeAt (bestApprox (K g p₀)) D z :=
    hasBouligandDerivativeAt_bestApprox_of_mfcq_crcq_local_c2 (hgc p₀) (hcv p₀) hg₀' hMy hC₀'
  have hD₀ : D 0 = 0 := by
    simpa using hProj.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨L₀, W₀, hW₀, hLW₀⟩ := hProj.1
  have hDC : Continuous D := (hProj.lipschitzWith hW₀ hLW₀).continuous
  obtain ⟨L, V₀, hV₀, hLF⟩ := hF₀.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hrV⟩ := Metric.mem_nhds_iff.mp hV₀
  let δ' := min δ r₀
  have hδ' : 0 < δ' := lt_min hδ hr₀
  have hFpar' : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K g p ∩ ball x δ',
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * ‖p - p₀‖ :=
    hFpar.mono fun _ h y hy => h y ⟨hy.1, ball_subset_ball (min_le_left _ _) hy.2⟩
  exact theorem_5_4_5_of_local_weighted_projection (BrouwerDegree.finiteDimensional E)
    hcl hco hF hnear hP hx hCpoly.isClosed hD₀ hDC hB hRep hR' hδ' hr
    (hLF.mono ((ball_subset_ball (min_le_right _ _)).trans hrV)) h₁ L₂.coe_nonneg hFpar' hPpar

end FacchineiPang.Chapter05
