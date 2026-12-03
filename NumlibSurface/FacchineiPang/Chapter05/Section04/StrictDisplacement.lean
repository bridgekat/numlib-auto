/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Copositive
import Numlib.Analysis.InnerProductSpace.Projection.MFCQMultipliers
import Numlib.Analysis.InnerProductSpace.Projection.ParametricBranch
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Optimization.Constrained.ParametricAVI
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Linear displacement under strict copositivity of the Lagrangian Jacobians
-/

open Bornology Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace
  Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

private theorem criticalSet_zero_eq_criticalCone
    {g : Fin k → E → ℝ} {f : E} {x : E}
    (hd : ∀ i, DifferentiableAt ℝ (g i) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (h : ∀ y ∈ inequalityFeasible g, 0 ≤ ⟪f, y - x⟫) :
    directionalCriticalPrimalSet (activeSet g x) (fun i => gradient (g i) x) (fun _ => 0) f =
      criticalConeAt (inequalityFeasible g) x (-f) := by
  have hT : directionalLinearizedFeasible (activeSet g x) (fun i => gradient (g i) x)
      (fun _ => 0) = posTangentConeAt (inequalityFeasible g) x := by
    rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint hd hM]
    ext u
    simp only [directionalLinearizedFeasible, mem_ofPred_eq, add_zero, inner_gradient_left]
  have h0 : (0 : E) ∈ posTangentConeAt (inequalityFeasible g) x := by
    rw [← hT]
    intro i _
    simp
  unfold directionalCriticalPrimalSet criticalConeAt
  rw [hT]
  ext u
  refine ⟨fun hu => ⟨hu.1, ?_⟩, fun hu => ⟨hu.1, ?_⟩⟩
  · have hh : ⟪f, u⟫ ≤ ⟪f, (0 : E)⟫ := hu.2 h0
    rw [inner_zero_right] at hh
    change ⟪u, -f⟫ = 0
    rw [inner_neg_right, neg_eq_zero, real_inner_comm]
    exact le_antisymm hh (inner_nonneg_on_posTangentConeAt h hu.1)
  · have he : ⟪u, -f⟫ = 0 := hu.2
    rw [inner_neg_right, neg_eq_zero, real_inner_comm] at he
    intro w hw
    change ⟪f, u⟫ ≤ ⟪f, w⟫
    rw [he]
    exact inner_nonneg_on_posTangentConeAt h hw

set_option maxHeartbeats 1500000 in
-- Normalize a hypothetical sequence violating the displacement bound.
/-- The local estimate (5.4.10) in **Theorem 5.4.4** of [facchinei2003finite].
Only fixed-slice differentiability of the VI field is needed. Its parameter
variation is absorbed into an additional shift in the directional AVI. -/
theorem theorem_5_4_4_local_bound_of_strict_copositivity
    {g : Fin k → E × P → ℝ} {F : E × P → E} {x : E} {p₀ : P} {δ L : ℝ}
    (hF : DifferentiableAt ℝ (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hPar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ parametricInequalityFeasible g p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L * ‖p - p₀‖)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      (parametricInequalityFeasible g p₀) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x)
    (hCop : ∀ ell ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)),
      (fderiv ℝ (fun y => F (y, p₀) + ∑ i, ell i • partialGradient (g i) (y, p₀)) x
        ).toLinearMap.IsStrictlyCopositiveOn
          (criticalConeAt (parametricInequalityFeasible g p₀) x (-F (x, p₀)))) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0
        (parametricInequalityFeasible g p) y → ‖y - x‖ ≤ c * ‖p - p₀‖ := by
  classical
  let Sol (q : E × P) := IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0
    (parametricInequalityFeasible g q.2) q.1
  have hlin : ∃ c > (0 : ℝ), ∀ᶠ q : E × P in 𝓝 (x, p₀),
      Sol q → ‖q.1 - x‖ ≤ c * ‖q.2 - p₀‖ := by
    by_contra hn
    let e (j : ℕ) : ℝ := (↑j + 1)⁻¹
    have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
    have het : Tendsto e atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      change Tendsto (fun j : ℕ => ((↑(j + 1) : ℝ))⁻¹) atTop (𝓝 0) at h
      simpa only [e, Nat.cast_add, Nat.cast_one] using h
    have hbad (j : ℕ) : ∃ᶠ q : E × P in 𝓝 (x, p₀),
        Sol q ∧ (↑j + 1) * ‖q.2 - p₀‖ < ‖q.1 - x‖ := by
      change ¬ ∀ᶠ q : E × P in 𝓝 (x, p₀), ¬ (Sol q ∧ (↑j + 1) * ‖q.2 - p₀‖ < ‖q.1 - x‖)
      intro hh
      exact hn ⟨↑j + 1, by positivity, hh.mono fun q hq hs => le_of_not_gt fun h => hq ⟨hs, h⟩⟩
    have hnear (j : ℕ) : ∀ᶠ q : E × P in 𝓝 (x, p₀), q ∈ ball (x, p₀) (e j) :=
      ball_mem_nhds _ (he j)
    choose q hq using fun j => ((hbad j).and_eventually (hnear j)).exists
    have hqt : Tendsto q atTop (𝓝 (x, p₀)) := by
      apply Metric.tendsto_nhds.mpr
      intro r hr
      exact (het.eventually_lt_const hr).mono fun j hj => (hq j).2.trans hj
    have hsol (j : ℕ) := (hq j).1.1
    have hpos (j : ℕ) : 0 < ‖(q j).1 - x‖ :=
      (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt (hq j).1.2
    let t (j : ℕ) := ‖(q j).1 - x‖⁻¹
    let v (j : ℕ) := t j • ((q j).1 - x)
    have hv (j : ℕ) : v j ∈ sphere (0 : E) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
        (norm_nonneg _)), inv_mul_cancel₀ (hpos j).ne']
    obtain ⟨w, hw, φ, hφ, hwlim⟩ := tendsto_subseq_of_frequently_bounded (isBounded_sphere
      (x := (0 : E)) (r := 1)) (Frequently.of_forall hv)
    have hw1 : ‖w‖ = 1 := by
      have h := (isClosed_sphere : IsClosed (sphere (0 : E) 1)).mem_of_tendsto hwlim
        (Eventually.of_forall fun j => hv (φ j))
      simpa only [mem_sphere, dist_zero_right] using h
    have hwn : w ≠ 0 := fun h => by simp [h] at hw1
    let s (j : ℕ) := F (q j) - F ((q j).1, p₀)
    have hp : Tendsto (fun j => (q j).2) atTop (𝓝 p₀) :=
      continuous_snd.continuousAt.tendsto.comp hqt
    have hxs : Tendsto (fun j => (q j).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hqt
    have hsBound : ∀ᶠ j in atTop, ‖s j‖ ≤ L * ‖(q j).2 - p₀‖ := by
      filter_upwards [hp.eventually hPar, hxs.eventually (ball_mem_nhds x hδ)] with j hb hj
      exact hb _ ⟨(hsol j).1, hj⟩
    have hpScaled : ∀ j, ‖t j • ((q j).2 - p₀)‖ ≤ e j := by
      intro j
      have hp' : ‖(q j).2 - p₀‖ ≤ e j * ‖(q j).1 - x‖ := by
        simpa only [e, div_eq_inv_mul] using
          ((le_div_iff₀ (show 0 < (j : ℝ) + 1 by positivity)).mpr
            (by nlinarith only [(hq j).1.2]) : ‖(q j).2 - p₀‖ ≤ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      calc
        t j * ‖(q j).2 - p₀‖ ≤ t j * (e j * ‖(q j).1 - x‖) :=
          mul_le_mul_of_nonneg_left hp' (inv_nonneg.mpr (norm_nonneg _))
        _ = e j := by rw [mul_left_comm]; simp only [t, inv_mul_cancel₀ (hpos j).ne', mul_one]
    have hpScaled' : Tendsto (fun j => t j • ((q j).2 - p₀)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hpScaled het)
    have hsScaled : Tendsto (fun j => t j • s j) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hup : ∀ᶠ j in atTop, ‖t j • s j‖ ≤ L * e j := by
        filter_upwards [hsBound] with j hj
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        calc
          t j * ‖s j‖ ≤ t j * (L * ‖(q j).2 - p₀‖) :=
            mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (norm_nonneg _))
          _ = L * ‖t j • ((q j).2 - p₀)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
            ring
          _ ≤ L * e j := mul_le_mul_of_nonneg_left (hpScaled j) hL
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hup
        (by simpa only [mul_zero] using het.const_mul L)
    have hs0 : Tendsto s atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (hp.sub_const p₀).norm.const_mul L
      rw [sub_self, norm_zero, mul_zero] at h
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hsBound h
    let G (y : E × (P × E)) := F (y.1, p₀) + y.2.2
    let H (i : Fin k) (y : E × (P × E)) := g i (y.1, y.2.1)
    let y₀ : E × (P × E) := (x, (p₀, 0))
    let y (j : ℕ) : E × (P × E) := ((q (φ j)).1, ((q (φ j)).2, s (φ j)))
    have hyt : Tendsto y atTop (𝓝 y₀) :=
      (hxs.comp hφ.tendsto_atTop).prodMk_nhds
        ((hp.comp hφ.tendsto_atTop).prodMk_nhds (hs0.comp hφ.tendsto_atTop))
    have hyd : Tendsto (fun j => t (φ j) • (y j - y₀)) atTop (𝓝 (w, ((0 : P), (0 : E)))) := by
      simpa only [y, y₀, v, Function.comp_apply, Prod.smul_mk, Prod.mk_sub_mk, sub_zero] using
        hwlim.prodMk_nhds ((hpScaled'.comp hφ.tendsto_atTop).prodMk_nhds
          (hsScaled.comp hφ.tendsto_atTop))
    have hGy : DifferentiableAt ℝ G y₀ :=
      (hF.comp y₀ (show DifferentiableAt ℝ (Prod.fst : E × (P × E) → E) y₀
        from differentiableAt_fst)).add (differentiableAt_snd.comp y₀ differentiableAt_snd)
    have hHy (i : Fin k) : ContDiffAt ℝ 2 (H i) y₀ :=
      (hg i).comp y₀ (contDiffAt_fst.prodMk (contDiffAt_fst.comp y₀ contDiffAt_snd))
    have hySol (j : ℕ) : IsVariationalInequalitySolution (fun z => G (z, (y j).2)) 0 0
        {z | ∀ i, H i (z, (y j).2) ≤ 0} (y j).1 := by
      rw [isVariationalInequalitySolution_zero_zero_iff]
      have hj := isVariationalInequalitySolution_zero_zero_iff.mp (hsol (φ j))
      have heq : G (y j) = F (q (φ j)) := by
        dsimp only [G, y, s]
        abel
      change ((q (φ j)).1 ∈ parametricInequalityFeasible g (q (φ j)).2 ∧
        ∀ z ∈ parametricInequalityFeasible g (q (φ j)).2,
          0 ≤ ⟪G (y j), z - (q (φ j)).1⟫)
      rwa [heq]
    have hDir : ∃ d : E, ∀ i, H i y₀ = 0 → ⟪partialGradient (H i) y₀, d⟫ < 0 := by
      obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hM
      exact ⟨d, fun i hi => by simpa only [partialGradient, inner_gradient_left] using hd i hi⟩
    have hy₀Sol : IsVariationalInequalitySolution (fun z => G (z, y₀.2)) 0 0
        {z | ∀ i, H i (z, y₀.2) ≤ 0} y₀.1 := by simpa only [G, H, y₀, add_zero] using hx
    obtain ⟨ell, hell, hAVI⟩ := exists_directional_avi_of_tendsto_parametric_solutions
      hyt (Eventually.of_forall fun j => inv_nonneg.mpr (norm_nonneg _)) hyd hy₀Sol
      (Eventually.of_forall hySol) hGy hHy hDir
    let g₀ (i : Fin k) (z : E) := g i (z, p₀)
    let F₀ (z : E) := F (z, p₀)
    let I := activeSet g₀ x
    let a (i : Fin k) := gradient (g₀ i) x
    let B (z : E) := F₀ z + ∑ i, ell i • gradient (g₀ i) z
    let A := fderiv ℝ B x
    let B' (z : E × (P × E)) := G z + ∑ i, ell i • partialGradient (H i) z
    have hB' : DifferentiableAt ℝ B' y₀ :=
      hGy.add (DifferentiableAt.fun_sum fun i _ =>
        ((contDiffAt_partialGradient_one (hHy i)).differentiableAt one_ne_zero).const_smul (ell i))
    have hA (v : E) : (fderiv ℝ B' y₀) (v, 0) = A v := by
      have hIn : HasFDerivAt (fun z : E => (z, ((p₀, 0) : P × E))) (inl ℝ E (P × E)) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (p₀, (0 : E)) x)
      have hB : HasFDerivAt B ((fderiv ℝ B' y₀).comp (inl ℝ E (P × E))) x := by
        have hh := hB'.hasFDerivAt.comp x hIn
        convert hh using 1
        funext z
        simp only [Function.comp_apply, B, B', G, add_zero]
        rfl
      rw [show A = _ from hB.fderiv]
      rfl
    have hfs (z : E) (hz : z ∈ inequalityFeasible g₀) : 0 ≤ ⟪F₀ x, z - x⟫ :=
      (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 z hz
    have hgd (i : Fin k) : DifferentiableAt ℝ (g₀ i) x :=
      (hg i).differentiableAt (by decide) |>.comp x
        (differentiableAt_id.prodMk (differentiableAt_const p₀))
    have hSet := criticalSet_zero_eq_criticalCone hgd hM hfs
    have hzero (i : Fin k) : (fderiv ℝ (H i) y₀) ((0 : E), (0 : P × E)) = 0 :=
      map_zero (fderiv ℝ (H i) y₀)
    change IsVariationalInequalitySolution (fun v => (fderiv ℝ B' y₀) (v, 0)) 0 0
      (directionalCriticalPrimalSet I a (fun i => (fderiv ℝ (H i) y₀) (0, 0)) (F₀ x + 0)) w
      at hAVI
    change directionalCriticalPrimalSet I a (fun _ => 0) (F₀ x) =
      criticalConeAt (parametricInequalityFeasible g p₀) x (-F₀ x) at hSet
    rw [funext hA, add_zero, funext hzero, hSet] at hAVI
    obtain ⟨hwC, hwVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hAVI
    have hzeroC : (0 : E) ∈ criticalConeAt (parametricInequalityFeasible g p₀) x (-F₀ x) := by
      refine ⟨?_, by simp⟩
      change (0 : E) ∈ posTangentConeAt (inequalityFeasible g₀) x
      rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint hgd hM]
      intro j _
      simp
    have h0 := hwVI 0 hzeroC
    simp only [zero_sub, inner_neg_right, neg_nonneg] at h0
    have hell₀ : ell ∈ inequalityMultiplierSet I a (F₀ x) := by
      have hr := hell.1
      change ell ∈ inequalityMultiplierSet I a (F₀ x + 0) at hr
      rwa [add_zero] at hr
    exact (not_lt_of_ge h0) (hCop ell hell₀ w hwC hwn)
  obtain ⟨c, hc, hnear⟩ := hlin
  obtain ⟨W, hW, N, hN, hprod⟩ := mem_nhds_prod_iff.mp hnear
  have hN' : ∀ᶠ p : P in 𝓝 p₀, p ∈ N := hN
  refine ⟨c, hc, W, hW, hN'.mono fun p hp y hy => ?_⟩
  have hq : Sol (y, p) → ‖y - x‖ ≤ c * ‖p - p₀‖ :=
    hprod (show (y, p) ∈ W ×ˢ N from ⟨hy, hp⟩)
  exact hq

end FacchineiPang.Chapter05
