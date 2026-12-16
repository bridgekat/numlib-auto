/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Optimization.Constrained.LagrangianJacobian
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionMinimax
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrictDisplacement
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.WeightedParametricStability

/-!
# Parametric VI attraction using all base multipliers
-/

open AffineVI Bornology Constrained ContinuousLinearMap ConvexAnalysis Filter
  InnerProductSpace Metric Optimization Set Topology

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "V" => E × P
local notation "K" => parametricInequalityFeasible
local notation "M" => EuclideanSpace ℝ (Fin k)

set_option maxHeartbeats 1500000 in
-- A saddle multiplier represents the projector direction; its rank can vary with the direction.
private theorem exists_directional_metric_of_mfcq
    {g : Fin k → E → ℝ} {F : E → E} {x : E}
    (hcl : IsClosed (inequalityFeasible g)) (hcv : Convex ℝ (inequalityFeasible g))
    (hgc : ∀ i, ConvexOn ℝ univ (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hF : ContDiffAt ℝ 1 F x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x) :
    let K₀ := inequalityFeasible g
    let z := x - F x
    let A := (fderiv ℝ F x).toLinearMap
    ∃ (C : PointedCone ℝ E) (Q : E → E),
      (C : Set E) = criticalConeAt K₀ x (-F x) ∧ IsClosed (C : Set E) ∧
      HasBouligandDerivativeAt (bestApprox K₀) Q z ∧
      HasBouligandDerivativeAt (variationalInequalityNormalMap K₀ F)
        (directionalNormalModel A Q) z ∧
      ∀ v, ∃ ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x),
        IsVariationalInequalitySolution
          (projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun i => ell i)) 0 v
          (C : Set E) (Q v) := by
  classical
  let K₀ := inequalityFeasible g
  let z := x - F x
  let P₀ := bestApprox K₀
  let N := variationalInequalityNormalMap K₀ F
  let A := fderiv ℝ F x
  let h : Fin 0 → E →ᵃ[ℝ] ℝ := fun _ => 0
  let K₁ := feasible (fun i : Fin 0 => (h i : E → ℝ)) g
  have hEq : K₁ = K₀ := by
    ext y
    simp [K₁, K₀, mem_feasible, inequalityFeasible]
  have hne : K₀.Nonempty := ⟨x, hx.1⟩
  have hp : bestApprox K₀ z = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv).mp hx)).symm
  have hp' : bestApprox K₁ z = x := hEq.symm ▸ hp
  have hne' : K₁.Nonempty := hEq.symm ▸ hne
  have hcl' : IsClosed K₁ := hEq.symm ▸ hcl
  have hcv' : Convex ℝ K₁ := hEq.symm ▸ hcv
  have hhs : IsMFCQPoint (fun i : Fin 0 => (h i : E → ℝ)) g (bestApprox K₁ z) := by
    rw [hp']
    have he : (fun i : Fin 0 => (h i : E → ℝ)) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rwa [he]
  have hgs (i : Fin k) : ContDiffAt ℝ 2 (g i) (bestApprox K₁ z) := hp'.symm ▸ hg i
  have hqual : Chapter04.HasProjectionSBCQAt h g z :=
    Chapter04.hasProjectionSBCQAt_of_mfcq hne' hcl' hcv' hhs
      (fun i => i.elim0) (fun i => (hgs i).of_le (by decide))
  obtain ⟨Q, hQ, _, _⟩ := Chapter04.theorem_4_4_1 (h := h) (g := g)
    hne' hcl' hcv' hqual hgs hgc
  have hQ₀ : HasBouligandDerivativeAt P₀ Q z := by
    have hh : HasBouligandDerivativeAt (bestApprox K₁) Q z := hQ
    rwa [hEq] at hh
  have hFp : ContDiffAt ℝ 1 F (P₀ z) := by
    change ContDiffAt ℝ 1 F (bestApprox K₀ z)
    rwa [hp]
  have hN : HasBouligandDerivativeAt N (directionalNormalModel A.toLinearMap Q) z := by
    let addPair := fst ℝ E E + snd ℝ E E
    have hFA : HasBouligandDerivativeAt F A (P₀ z) := by
      have hs := (hFp.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
      change P₀ z = x at hp
      rw [show fderiv ℝ F (P₀ z) = A by rw [hp]] at hs
      exact hs
    have h := addPair.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1.comp
      (((hFA.comp hQ₀).sub hQ₀).prodMk
        (hasStrictFDerivAt_id z).hasStrongBouligandDerivativeAt.1)
    convert h using 1
    · funext y
      change F (P₀ y) + y - P₀ y = F (P₀ y) - P₀ y + y
      abel
    · funext v
      change A (Q v) + v - Q v = A (Q v) - Q v + v
      abel
  obtain ⟨T, hTcl, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hcv hx.1
  let C := T ⊓ PointedCone.ofSubmodule (LinearMap.ker ((innerₗ E).flip (-F x)))
  have hC : (C : Set E) = criticalConeAt K₀ x (-F x) := by
    rw [criticalConeAt, hT]
    rfl
  have hCcl : IsClosed (C : Set E) := hTcl.inter
    (isClosed_eq ((innerₗ E).flip (-F x)).toContinuousLinearMap.continuous continuous_const)
  refine ⟨C, Q, hC, hCcl, hQ₀, hN, fun v => ?_⟩
  obtain ⟨a, ha, hComp, _⟩ := (Chapter04.proposition_4_4_4_corrected (h := h) (g := g)
    hne' hcl' hcv' hqual hgs hgc).mp (hQ.2 v)
  let ell : M := WithLp.toLp 2 a.2
  have hKKT : IsVIKKTPoint (fun y => y - z) (fun i : Fin 0 => (h i : E → ℝ)) g
      (bestApprox K₁ z) a.1 a.2 := ha
  rw [hp'] at hKKT
  have hStat := (isVIKKTPoint_iff.mp hKKT).2
  have hell : ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x) := by
    refine ⟨hStat.2.1, fun i hi => (mul_eq_zero.mp (hStat.2.2 i)).resolve_right hi, ?_⟩
    have hz : x - z = F x := by dsimp [z]; abel
    have hs := hStat.1
    change x - z + ∑ i : Fin 0, a.1 i • gradient (fun y => (h i : E → ℝ) y) x +
      ∑ i, ell i • gradient (g i) x = 0 at hs
    simpa only [hz, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hs
  have hCG : criticalConeAt K₁ (bestApprox K₁ z) (z - bestApprox K₁ z) = (C : Set E) := by
    rw [hp', hEq, hC, show z - x = -F x by dsimp [z]; abel]
  have hG : (Chapter04.projectionDirectionalHessian g x a.2).toLinearMap =
      projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun i => ell i) := by
    change _ = LinearMap.id + ∑ i : (Finset.univ : Finset (Fin k)), ell i •
      (hessianOperator (g i) x).toLinearMap
    have hsum := Finset.sum_coe_sort (Finset.univ : Finset (Fin k))
      (fun i => ell i • (hessianOperator (g i) x).toLinearMap)
    refine Eq.trans ?_ (congrArg (fun T : E →ₗ[ℝ] E => LinearMap.id + T) hsum.symm)
    ext u
    simp only [Chapter04.projectionDirectionalHessian, ContinuousLinearMap.coe_coe,
      add_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  change Complementarity.IsSolution
    (criticalConeAt K₁ (bestApprox K₁ z) (z - bestApprox K₁ z))
    (fun w => Chapter04.projectionDirectionalHessian g (bestApprox K₁ z) a.2 w - v) (Q v)
    at hComp
  rw [hCG, hp'] at hComp
  have hVI := (Complementarity.isVariationalInequalitySolution_iff
    (isCone_coe_pointedCone C) C.zero_mem).mpr hComp
  have he (w : E) :
      Chapter04.projectionDirectionalHessian g x a.2 w =
        projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun i => ell i) w :=
    LinearMap.congr_fun hG w
  simp_rw [he] at hVI
  exact ⟨ell, hell, by
    simpa only [IsVariationalInequalitySolution, Pi.zero_apply, add_zero, sub_zero,
      inner_sub_left, inner_zero_left, sub_nonneg] using hVI⟩

set_option maxHeartbeats 1500000 in
-- The normal-residual estimate fixes a bounded localization and joint local continuity controls it.
/-- The existence and attraction conclusions of **Theorem 5.4.4** of
[facchinei2003finite] with the shifted $R_0$ test imposed on every base
multiplier. The multiplier witnessing the weighted projection can depend
on the direction. Local projector continuity suffices for attraction. -/
theorem theorem_5_4_4_of_all_base_multipliers
    {g : Fin k → V → ℝ} {F : V → E} {x : E} {p₀ : P}
    (hcv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hF : Continuous F) (hF₀ : ContDiffAt ℝ 1 (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x)
    (hR : let g₀ (i : Fin k) (y : E) := g i (y, p₀)
      let F₀ (y : E) := F (y, p₀)
      ∀ ell ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x),
        ∀ τ ≥ (0 : ℝ), IsRZero (criticalConeAt (K g p₀) x (-F₀ x))
          ((fderiv ℝ (fun y => F₀ y + ∑ i, ell i • gradient (g₀ i) y) x).toLinearMap +
            τ • projectionNewtonMetric g₀ Finset.univ x (WithLp.toLp 2 fun i => ell i))) :
    ∃ N ∈ 𝓝 x, IsBounded N ∧ let S (p : P) :=
      {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y} ∩ N
      (∀ᶠ p in 𝓝 p₀, (S p).Nonempty) ∧
        Tendsto (fun p => sSup ((fun y => ‖y - x‖) '' S p)) (𝓝 p₀) (𝓝 0) := by
  classical
  let F₀ (y : E) := F (y, p₀)
  let g₀ (i : Fin k) (y : E) := g i (y, p₀)
  let z := x - F₀ x
  let Y := parametricInequalityProjector g
  let N₀ := variationalInequalityNormalMap (K g p₀) F₀
  let A := (fderiv ℝ F₀ x).toLinearMap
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
  have hgy (i : Fin k) : ContDiffAt ℝ 1 (g i) (Y (z, p₀), p₀) :=
    hp.symm ▸ (hg i).of_le (by decide)
  have hMy : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g₀ (Y (z, p₀)) := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rw [hp, he]
    exact hM
  have hnear : ∀ᶠ p in 𝓝 p₀, (K g p).Nonempty := by
    have h := eventually_parametricInequalityProjector_feasible g hgc hcv (z, p₀) hgy hMy
    have ht : Tendsto (fun p : P => (z, p)) (𝓝 p₀) (𝓝 (z, p₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (ht.eventually h).mono fun p hp' => ⟨Y (z, p), hp'.1⟩
  have hP : ∀ᶠ w in 𝓝 z,
      ContinuousAt (fun q : P × E => bestApprox (K g q.1) q.2) (p₀, w) := by
    have hY := eventually_continuousAt_parametricInequalityProjector g hgc hcv (z, p₀) hgy hMy
    have ht : Tendsto (fun w : E => (w, p₀)) (𝓝 z) (𝓝 (z, p₀)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hY] with w hw
    have hswap : ContinuousAt (Prod.swap : P × E → E × P) (p₀, w) := continuous_swap.continuousAt
    change ContinuousAt (Y ∘ Prod.swap) (p₀, w)
    exact ContinuousAt.comp (f := Prod.swap) (g := Y) (x := (p₀, w)) hw hswap
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨C, Q, hCeq, hCcl, hQ, hB, hRep⟩ :=
    exists_directional_metric_of_mfcq (hcl p₀) (hco p₀) (hcv p₀) hg₀ hF₀ hx hM
  let W (ell : M) := projectionNewtonMetric g₀ Finset.univ x (WithLp.toLp 2 fun i => ell i)
  have hD₀ : Q 0 = 0 := by simpa using hQ.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨L₀, W₀, hW₀, hLW₀⟩ := hQ.1
  have hDC : Continuous Q := (hQ.lipschitzWith hW₀ hLW₀).continuous
  have hRep' (τ : ℝ) (hτ : 0 ≤ τ) (v : E) :
      ∃ ell, IsVariationalInequalitySolution (W ell) 0 v (C : Set E) (Q v) ∧
        IsRZero (C : Set E) (A + W ell - 1 + τ • W ell) := by
    obtain ⟨ell, hell, hVI⟩ := hRep v
    refine ⟨ell, hVI, ?_⟩
    have hjac := fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      (hF₀.differentiableAt one_ne_zero) hg₀ (fun i => ell i)
    change (C : Set E) = criticalConeAt (K g p₀) x (-F₀ x) at hCeq
    change (fderiv ℝ (fun y => F₀ y + ∑ i, ell i • gradient (g₀ i) y) x).toLinearMap =
      A + W ell - 1 at hjac
    rw [hCeq, ← hjac]
    exact hR ell hell τ hτ
  let d := BrouwerDegree.finiteDimensional E
  obtain ⟨hk, hi⟩ := directionalNormalModel_index_eq_one d hCcl hD₀ hDC hRep' z
  have hNc : Continuous N₀ := by
    have hF' : Continuous F₀ := hF.comp (continuous_id.prodMk continuous_const)
    have hpC := (lipschitzWith_bestApprox ⟨x, hx.1⟩ (hcl p₀) (hco p₀)).continuous
    exact ((hF'.comp hpC).add continuous_id).sub hpC
  have hz₀ : N₀ z = 0 := by
    change F₀ (Y (z, p₀)) + z - Y (z, p₀) = 0
    rw [hp]
    dsimp [z]
    abel
  have hkernel (w : E) := (hk w).mp
  have hidx : d.index N₀ z = 1 :=
    (d.index_eq_of_hasBouligandDerivativeAt_of_kernel hNc hB hz₀ hkernel).trans hi
  obtain ⟨c, _, hbound⟩ := hB.eventually_norm_sub_le_mul_norm_sub_of_kernel hkernel
  let Z (y : E) := y - F₀ y
  have hZ : Tendsto Z (𝓝 x) (𝓝 z) :=
    (continuous_id.sub (hF.comp (continuous_id.prodMk continuous_const))).continuousAt
  have hgood := hZ.eventually (hP.and hbound)
  obtain ⟨r, hr, hrP⟩ := Metric.mem_nhds_iff.mp hgood
  let N := ball x (r / 2)
  have hN : N ∈ 𝓝 x := ball_mem_nhds x (half_pos hr)
  have hNr : closure N ⊆ ball x r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hUniq : {y | IsVariationalInequalitySolution F₀ 0 0 (K g p₀) y} ∩ closure N ⊆ {x} := by
    intro y hy
    have ⟨w, hw, hNw⟩ := (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
      ⟨x, hx.1⟩ (hcl p₀) (hco p₀)).mp hy.1
    have he := (variationalInequalityNormalMap_eq_zero_iff ⟨x, hx.1⟩ (hcl p₀) (hco p₀)).mp hNw
    rw [← hw] at he
    have hZ' : w = Z y := he.2
    have hh := (hrP (hNr hy.2)).2
    change ‖Z y - z‖ ≤ c * ‖N₀ (Z y) - N₀ z‖ at hh
    change N₀ w = 0 at hNw
    rw [← hZ', hNw, hz₀, sub_zero, norm_zero, mul_zero] at hh
    have hw' : w = z := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
    apply mem_singleton_iff.mpr
    rw [hw, hw']
    exact hp
  have hex := eventually_exists_isVariationalInequalitySolution_of_local_projector_index_ne_zero
    d hcl hco hF hnear hP hx (hidx.symm ▸ one_ne_zero) hN
  have hConv := tendsto_sSup_norm_sub_movingSet_solutions_of_local_projector
    hcl hco hF hnear hx (N := N) isBounded_ball
    (fun _ hy => (hrP (hNr hy)).1) hUniq hex
  exact ⟨N, hN, isBounded_ball, hex.mono (fun _ ⟨y, hy, hsol⟩ => ⟨y, hsol, hy⟩), hConv⟩


set_option maxHeartbeats 1500000 in
-- Apply the attraction theorem and shrink into the neighborhood of the linear estimate.
/-- The strict-copositivity case of **Theorem 5.4.4** of
[facchinei2003finite]. Strict copositivity of all base Lagrangian
Jacobians gives nearby existence, attraction, and linear displacement of
every localized solution. The shifted (R_0) property follows from
strict copositivity and the positive projection metrics. -/
theorem theorem_5_4_4_of_strict_copositivity
    {g : Fin k → V → ℝ} {F : V → E} {x : E} {p₀ : P} {δ L : ℝ}
    (hcv : ∀ p i, ConvexOn ℝ univ (fun y => g i (y, p)))
    (hF : Continuous F) (hF₀ : ContDiffAt ℝ 1 (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hPar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K g p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L * ‖p - p₀‖)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x)
    (hCop : let g₀ (i : Fin k) (y : E) := g i (y, p₀)
      let F₀ (y : E) := F (y, p₀)
      ∀ ell ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x),
        ((fderiv ℝ (fun y => F₀ y + ∑ i, ell i • gradient (g₀ i) y) x).toLinearMap
          ).IsStrictlyCopositiveOn (criticalConeAt (K g p₀) x (-F₀ x))) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, let S (p : P) :=
      {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y} ∩ N
      (∀ᶠ p in 𝓝 p₀, (S p).Nonempty ∧
        sSup ((fun y => ‖y - x‖) '' S p) ≤ c * ‖p - p₀‖) ∧
      Tendsto (fun p => sSup ((fun y => ‖y - x‖) '' S p)) (𝓝 p₀) (𝓝 0) := by
  classical
  let g₀ (i : Fin k) (y : E) := g i (y, p₀)
  let F₀ (y : E) := F (y, p₀)
  let C₀ := criticalConeAt (K g p₀) x (-F₀ x)
  let B (ell : M) := (fderiv ℝ (fun y => F₀ y + ∑ i, ell i • gradient (g₀ i) y) x).toLinearMap
  let G (ell : M) := projectionNewtonMetric g₀ Finset.univ x (WithLp.toLp 2 fun i => ell i)
  have hK : K g p₀ = ⋂ i, {y | g i (y, p₀) ≤ 0} := by ext y; simp
  have hcl : IsClosed (K g p₀) := by
    rw [hK]
    exact isClosed_iInter fun i =>
      isClosed_le (hcv p₀ i).locallyLipschitz.continuous continuous_const
  have hco : Convex ℝ (K g p₀) := by
    rw [hK]
    exact convex_iInter fun i => by simpa using (hcv p₀ i).convex_le 0
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨C, _, hCe, hCcl, _, _, _⟩ :=
    exists_directional_metric_of_mfcq hcl hco (hcv p₀) hg₀ hF₀ hx hM
  change (C : Set E) = C₀ at hCe
  have hCop' (ell : M)
      (he : ell ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x)) :
      (B ell).IsStrictlyCopositiveOn (C : Set E) := hCe.symm ▸ hCop ell he
  have hR (ell : M)
      (he : ell ∈ inequalityMultiplierSet (activeSet g₀ x) (fun i => gradient (g₀ i) x) (F₀ x))
      (τ : ℝ) (hτ : 0 ≤ τ) : IsRZero C₀ (B ell + τ • G ell) := by
    rw [← hCe]
    apply isRZero_of_inner_apply_pos hCcl
    intro v hv hn
    have hG : (G ell).IsCoercive := ⟨1, one_pos,
      projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt (hcv p₀)
        Finset.univ x hg₀ _ (fun i => he.1 i)⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
    exact add_pos_of_pos_of_nonneg (hCop' ell he v hv hn)
      (mul_nonneg hτ (hG.inner_self_pos hn).le)
  obtain ⟨U, _, hbU, hex, hlim⟩ :=
    theorem_5_4_4_of_all_base_multipliers hcv hF hF₀ hg hx hM hR
  obtain ⟨c, hc, V₀, hV₀, hB⟩ := theorem_5_4_4_local_bound_of_strict_copositivity
    (hF₀.differentiableAt one_ne_zero) hg hδ hL hPar hx hM hCop
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV₀
  let S₀ (p : P) := {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y} ∩ U
  let T₀ (p : P) := (fun y => ‖y - x‖) '' S₀ p
  let S (p : P) := {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K g p) y} ∩ V₀
  let T (p : P) := (fun y => ‖y - x‖) '' S p
  have hS : ∀ᶠ p in 𝓝 p₀, (S p).Nonempty := by
    obtain ⟨r₀, hr₀⟩ := (isBounded_iff_subset_closedBall x).mp hbU
    have hbd (p : P) : BddAbove (T₀ p) := by
      refine ⟨r₀, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mem_closedBall_iff_norm.mp (hr₀ hy.2)
    filter_upwards [hex, hlim.eventually_lt_const hr] with p hp hp'
    obtain ⟨y, hy⟩ := hp
    have hb := (le_csSup (hbd p) (mem_image_of_mem (fun y => ‖y - x‖) hy)).trans_lt hp'
    exact ⟨y, hy.1, hrV (by simpa only [mem_ball, dist_eq_norm] using hb)⟩
  have hTb : ∀ᶠ p in 𝓝 p₀, (S p).Nonempty ∧ 0 ≤ sSup (T p) ∧
      sSup (T p) ≤ c * ‖p - p₀‖ := by
    filter_upwards [hS, hB] with p hp hbp
    have hbd : ∀ u ∈ T p, u ≤ c * ‖p - p₀‖ := by
      rintro _ ⟨y, hy, rfl⟩
      exact hbp y hy.2 hy.1
    obtain ⟨y, hy⟩ := hp
    have hmem : ‖y - x‖ ∈ T p := mem_image_of_mem (fun y => ‖y - x‖) hy
    exact ⟨⟨y, hy⟩, (norm_nonneg _).trans (le_csSup ⟨_, hbd⟩ hmem),
      csSup_le ⟨_, hmem⟩ hbd⟩
  refine ⟨c, hc, V₀, hV₀, hTb.mono (fun _ h => ⟨h.1, h.2.2⟩), ?_⟩
  apply squeeze_zero' (hTb.mono fun _ h => h.2.1) (hTb.mono fun _ h => h.2.2)
  have h : Tendsto (fun p : P => p - p₀) (𝓝 p₀) (𝓝 (p₀ - p₀)) :=
    (continuous_id.sub continuous_const).continuousAt
  simpa only [sub_self, norm_zero, mul_zero] using h.norm.const_mul c

end FacchineiPang.Chapter05
