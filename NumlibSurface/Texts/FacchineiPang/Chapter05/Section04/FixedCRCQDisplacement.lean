/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Numlib.Optimization.Constrained.HomogeneousDirectionalAVI
import Numlib.Optimization.Constrained.ParametricDisplacement
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.WeightedParametricStability

/-!
# Linear displacement of parametric VI solutions under fixed-slice CRCQ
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
-- The frozen weighted model provides the index and homogeneous AVI uniqueness.
/-- **Theorem 5.4.5** of [facchinei2003finite]. The fixed-slice CRCQ
suffices. The given multiplier's homogeneous AVI determines the linear
displacement bound, and its (R_0) pencil gives the local index. -/
theorem theorem_5_4_5
    {g : Fin k → V → ℝ} {F : V → E} {x : E} {p₀ : P} {δ L₁ : ℝ}
    (hcv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hF : Continuous F) (hF₀ : ContDiffAt ℝ 1 (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hδ : 0 < δ) (h₁ : 0 ≤ L₁)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K g p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * ‖p - p₀‖)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsInequalityCRCQPoint (fun i y => g i (y, p₀)) x)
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
  have hnear : ∀ᶠ p in 𝓝 p₀, (K g p).Nonempty := by
    have h := eventually_parametricInequalityProjector_feasible g hgc hcv (z, p₀)
      (fun i => (hgy i).of_le (by decide)) hMy
    have ht : Tendsto (fun p : P => (z, p)) (𝓝 p₀) (𝓝 (z, p₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (ht.eventually h).mono fun p hp' => ⟨Y (z, p), hp'.1⟩
  have hP : ∀ᶠ w in 𝓝 z,
      ContinuousAt (fun q : P × E => bestApprox (K g q.1) q.2) (p₀, w) := by
    have hY := eventually_continuousAt_parametricInequalityProjector g hgc hcv (z, p₀)
      (fun i => (hgy i).of_le (by decide)) hMy
    have ht : Tendsto (fun w : E => (w, p₀)) (𝓝 z) (𝓝 (z, p₀)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hY] with w hw
    have hswap : ContinuousAt (Prod.swap : P × E → E × P) (p₀, w) := continuous_swap.continuousAt
    change ContinuousAt (Y ∘ Prod.swap) (p₀, w)
    exact ContinuousAt.comp (f := Prod.swap) (g := Y) (x := (p₀, w)) hw hswap
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hM₀ : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g₀ x := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rwa [he] at hM
  obtain ⟨C, hCeq, hCpoly, _, hB, _, hModel⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF₀ (hgc p₀) hg₀
      (hcv p₀) hx hM₀ hC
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
    exact hC
  have hProj : HasBouligandDerivativeAt (bestApprox (K g p₀)) D z :=
    hasBouligandDerivativeAt_bestApprox_of_mfcq_crcq_local_c2 (hgc p₀) (hcv p₀) hg₀' hMy hC₀'
  have hD₀ : D 0 = 0 := by
    simpa using hProj.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨L₀, W₀, hW₀, hLW₀⟩ := hProj.1
  have hDC : Continuous D := (hProj.lipschitzWith hW₀ hLW₀).continuous
  let d := BrouwerDegree.finiteDimensional E
  let N₀ := variationalInequalityNormalMap (K g p₀) F₀
  have hNc : Continuous N₀ := by
    have hF' : Continuous F₀ := hF.comp (continuous_id.prodMk continuous_const)
    have hpC := (lipschitzWith_bestApprox ⟨x, hx.1⟩ (hcl p₀) (hco p₀)).continuous
    exact ((hF'.comp hpC).add continuous_id).sub hpC
  have hz₀ : N₀ z = 0 := by
    change F₀ (Y (z, p₀)) + z - Y (z, p₀) = 0
    rw [hp]
    dsimp [z]
    abel
  obtain ⟨hKer, hId⟩ := directionalNormalModel_index_eq_one (ι := Unit) d hCpoly.isClosed
    hD₀ hDC (G := fun _ => M) (fun τ hτ v => ⟨(), hRep v, hR' τ hτ⟩) z
  have hidx : d.index N₀ z = 1 :=
    (d.index_eq_of_hasBouligandDerivativeAt_of_kernel hNc hB hz₀ fun w => (hKer w).mp).trans hId
  have hR₀ : IsRZero (C : Set E) (A + M - 1) := by
    simpa only [zero_smul, add_zero] using hR' 0 le_rfl
  have hUniq (l : EuclideanSpace ℝ (Fin k))
      (hl : l ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x))
      (w : E)
      (hVI : IsVariationalInequalitySolution (fun d =>
        fderiv ℝ (fun y => F₀ y + ∑ i, l i • gradient (g₀ i) y) x d)
        0 0 (criticalConeAt (K g p₀) x (-F₀ x)) w) : w = 0 := by
    have hs := (isVariationalInequalitySolution_homogeneousAVI_iff_of_crcq
      (hcv p₀) hg₀ (hF₀.differentiableAt one_ne_zero) hx hM₀ hC hl hell).mp hVI
    have hh : (fderiv ℝ (fun y => F₀ y + ∑ i, ell i • gradient (g₀ i) y) x).toLinearMap =
        A + M - 1 := by
      rw [← hm, fixedInequalityLagrangianJacobian, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.toLin_toMatrix]
    have hmem : w ∈ AffineVI.kernel (C : Set E) (A + M - 1) := by
      rw [AffineVI.kernel, rayDirections_coe_pointedCone C hCpoly.isClosed]
      rw [← hh, hCeq]
      exact hs
    exact mem_singleton_iff.mp (hR₀ ▸ hmem)
  obtain ⟨c, hc, N, hN, hAll⟩ := exists_local_displacement_bound_of_zero_homogeneous_avi
    (hF₀.differentiableAt one_ne_zero) hg hδ h₁ hFpar hx hM₀ hUniq
  have hex := eventually_exists_isVariationalInequalitySolution_of_local_projector_index_ne_zero
    d hcl hco hF hnear hP hx (hidx.symm ▸ one_ne_zero) hN
  exact ⟨c, hc, N, hN, hex.and hAll⟩

end FacchineiPang.Chapter05
