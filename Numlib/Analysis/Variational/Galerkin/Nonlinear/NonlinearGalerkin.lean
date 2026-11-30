/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Numlib.Analysis.Variational.Galerkin.ProjectionMethod

/-!
# Local quadratic Galerkin approximation

The fixed-parameter argument in Theorem 8.2 of [elman2014finite] uses
an invertible linearization and a quadratic remainder. For strongly
converging trial projections, compactness of the derivative makes the
projected derivative perturbation small in operator norm. The resulting
discrete solutions are locally unique and nonsingular, with error bounded
by the best approximation distance to the trial range.
-/

open Filter
open scoped Topology NNReal

namespace NonlinearGalerkin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

local notation "Op" => X →L[ℝ] X
local notation "Bil" => X →L[ℝ] X →L[ℝ] X

omit [CompleteSpace X] in
private theorem norm_bilinear_diag_sub_le (B : Bil) (x y : X) :
    ‖B x x - B y y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hsplit : B x x - B y y = B x (x - y) + B (x - y) y := by
    simp only [map_sub, sub_apply]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖B x (x - y)‖ + ‖B (x - y) y‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖x‖ * ‖x - y‖ + ‖B‖ * ‖x - y‖ * ‖y‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm₂ B _ _) (ContinuousLinearMap.le_opNorm₂ B _ _)
    _ = _ := by ring

private theorem existsUnique_quadratic_near_withTrialMap (B : Bil) (D : Op)
    (P : Op)
    {x₀ f : X} (hx₀ : x₀ + (D x₀ + B x₀ x₀) = f)
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + P.comp (D + (B x₀ + B.flip x₀)))
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hInv : ‖(J.symm : Op)‖ ≤ C)
    (hsmall : C * ‖P‖ * ‖B‖ * r ≤ 1 / 4)
    (hdefect : 2 * C * ‖P x₀ - x₀‖ ≤ r) :
    ∃ x : X, x + P (D x + B x x) = P f ∧
      ‖x - x₀‖ ≤ 2 * C * ‖P x₀ - x₀‖ ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P (D x' + B x' x') = P f → x' = x := by
  let defect := P x₀ - x₀
  let S := Metric.closedBall (0 : X) r
  let g (e : X) := J.symm (defect - P (B e e))
  let L := C * ‖P‖ * ‖B‖
  have hL : 0 ≤ L := by positivity
  have hLP (e : X) : ‖P (B e e)‖ ≤ (‖P‖ * ‖B‖) * ‖e‖ ^ 2 := by
    calc
      _ ≤ ‖P‖ * ‖B e e‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖B‖ * ‖e‖ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ B _ _) (norm_nonneg _)
      _ = _ := by ring
  have hJbound (v : X) : ‖J.symm v‖ ≤ C * ‖v‖ :=
    ((J.symm : Op).le_opNorm v).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have hmap (e : X) : ‖g e‖ ≤ C * ‖defect‖ + L * ‖e‖ ^ 2 := by
    calc
      _ ≤ C * ‖defect - P (B e e)‖ := hJbound _
      _ ≤ C * (‖defect‖ + ‖P (B e e)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC.le
      _ ≤ C * (‖defect‖ + (‖P‖ * ‖B‖) * ‖e‖ ^ 2) := by gcongr; exact hLP e
      _ = _ := by dsimp only [L]; ring
  have hLsmall : L * r ≤ 1 / 4 := hsmall
  have hbound (e : X) (he : ‖e‖ ≤ r) : L * ‖e‖ ^ 2 ≤ (1 / 4) * ‖e‖ := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he hL).trans hLsmall) (norm_nonneg _)
  have hgS : Set.MapsTo g S S := by
    intro e he
    rw [Metric.mem_closedBall, dist_zero_right] at he ⊢
    have hd : 2 * C * ‖defect‖ ≤ r := hdefect
    linarith only [hmap e, hbound e he, he, hd, hr.le]
  have hLip (e d : X) (he : ‖e‖ ≤ r) (hd : ‖d‖ ≤ r) :
      ‖g e - g d‖ ≤ (1 / 2) * ‖e - d‖ := by
    have heq : g e - g d = J.symm (-(P (B e e - B d d))) := by
      simp only [g, ← map_sub]
      congr 1
      rw [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ C * (‖P‖ * ‖B e e - B d d‖) := by
        refine (hJbound _).trans ?_
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left (P.le_opNorm _) hC.le
      _ ≤ C * (‖P‖ * (‖B‖ * (‖e‖ + ‖d‖) * ‖e - d‖)) := by
        gcongr
        exact norm_bilinear_diag_sub_le B e d
      _ = (L * (‖e‖ + ‖d‖)) * ‖e - d‖ := by dsimp only [L]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          L * (‖e‖ + ‖d‖) ≤ L * (r + r) := mul_le_mul_of_nonneg_left (add_le_add he hd) hL
          _ ≤ 1 / 2 := by rw [mul_add]; linarith only [hLsmall]
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hgS.restrict g S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (g (x : X)) (g (y : X)) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : X) (y : X)
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm]
    exact hLip _ _
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using y.property)
  have hz : (0 : X) ∈ S := Metric.mem_closedBall_self hr.le
  obtain ⟨e, heS, he, -, -⟩ := hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hgS hz (edist_ne_top _ _)
  have heR : ‖e‖ ≤ r := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using heS
  have heq : g e = e := he
  have himp (w : X) : x₀ + w + P (D (x₀ + w) + B (x₀ + w) (x₀ + w)) - P f =
      J w - defect + P (B w w) := by
    have hw := DFunLike.congr_fun hJ w
    change J w = _ at hw
    rw [hw, ← hx₀]
    simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, defect]
    abel
  have hiff (w : X) : g w = w ↔ x₀ + w + P (D (x₀ + w) + B (x₀ + w) (x₀ + w)) = P f := by
    change J.symm (defect - P (B w w)) = w ↔ _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    constructor
    · intro h
      apply sub_eq_zero.mp
      rw [himp, ← h]
      abel
    · intro h
      have hz := sub_eq_zero.mpr h
      rw [himp] at hz
      have hz' : J w + P (B w w) - defect = 0 := by
        rw [show J w + P (B w w) - defect = J w - defect + P (B w w) by abel]
        exact hz
      exact (eq_sub_of_add_eq (sub_eq_zero.mp hz')).symm
  have hsol := (hiff e).mp heq
  have heb : ‖e‖ ≤ 2 * C * ‖defect‖ := by
    have h := hmap e
    rw [heq] at h
    linarith only [h, hbound e heR, norm_nonneg e]
  refine ⟨x₀ + e, hsol, ?_, fun x' hx' hxsol => ?_⟩
  · simpa only [add_sub_cancel_left] using heb
  let e' := x' - x₀
  have hsum : x₀ + e' = x' := by dsimp only [e']; abel
  have hge' : g e' = e' := (hiff e').mpr (by rwa [hsum])
  have h := hLip e' e hx' heR
  rw [hge', heq] at h
  have hz' : ‖e' - e‖ = 0 := le_antisymm (by linarith only [h]) (norm_nonneg _)
  rw [← hsum, sub_eq_zero.mp (norm_eq_zero.mp hz')]

/-- A quadratic equation with an extra linear term projected onto a trial
space has a unique solution in a prescribed ball, provided its projected
linearization is invertible and the projection defect is small. -/
theorem existsUnique_projectedQuadratic_near_withLinearPart (B : Bil) (D : Op)
    (P : Op) (hP : IsIdempotentElem P)
    {x₀ f : X} (hx₀ : x₀ + (D x₀ + B x₀ x₀) = f)
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + P.comp (D + (B x₀ + B.flip x₀)))
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hInv : ‖(J.symm : Op)‖ ≤ C)
    (hsmall : C * ‖P‖ * ‖B‖ * r ≤ 1 / 4)
    (hdefect : 2 * C * ‖P x₀ - x₀‖ ≤ r) :
    ∃ x : X, P x = x ∧ x + P (D x + B x x) = P f ∧
      ‖x - x₀‖ ≤ 2 * C * ‖P x₀ - x₀‖ ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P (D x' + B x' x') = P f → x' = x := by
  obtain ⟨x, hsol, herr, huniq⟩ :=
    existsUnique_quadratic_near_withTrialMap B D P hx₀ J hJ hC hr hInv hsmall hdefect
  refine ⟨x, ?_, hsol, herr, huniq⟩
  have hx : x = P (f - (D x + B x x)) := by
    rw [map_sub]
    exact eq_sub_of_add_eq hsol
  calc
    P x = P (P (f - (D x + B x x))) := congrArg P hx
    _ = P (f - (D x + B x x)) := DFunLike.congr_fun hP _
    _ = x := hx.symm

/-- A quadratic equation projected onto a trial space has a unique solution
in a prescribed ball around a continuous solution, provided its projected
linearization is invertible and the projection defect is small. -/
theorem existsUnique_projectedQuadratic_near (B : Bil) (P : Op) (hP : IsIdempotentElem P)
    {x₀ f : X} (hx₀ : x₀ + B x₀ x₀ = f)
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + P.comp (B x₀ + B.flip x₀))
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hInv : ‖(J.symm : Op)‖ ≤ C)
    (hsmall : C * ‖P‖ * ‖B‖ * r ≤ 1 / 4)
    (hdefect : 2 * C * ‖P x₀ - x₀‖ ≤ r) :
    ∃ x : X, P x = x ∧ x + P (B x x) = P f ∧
      ‖x - x₀‖ ≤ 2 * C * ‖P x₀ - x₀‖ ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P (B x' x') = P f → x' = x := by
  simpa only [zero_apply, zero_add] using
    existsUnique_projectedQuadratic_near_withLinearPart B 0 P hP
      (by simpa only [zero_apply, zero_add] using hx₀) J
      (by simpa only [zero_add] using hJ) hC hr hInv hsmall hdefect

omit [CompleteSpace X] in
/-- The defect of a linear map is controlled by the approximation distance
to any subspace that it fixes, with constant one plus its norm. -/
theorem norm_mapDefect_le_infDist_of_fixed (P : Op) (W : Submodule ℝ X)
    (hW : ∀ w : W, P w = w) (x : X) :
    ‖P x - x‖ ≤ (1 + ‖P‖) * Metric.infDist x (W : Set X) := by
  have hC : 0 < 1 + ‖P‖ := by positivity
  apply (div_le_iff₀' hC).mp
  apply (Metric.le_infDist ⟨0, W.zero_mem⟩).2
  intro y hy
  apply (div_le_iff₀' hC).mpr
  have hy : P y = y := hW ⟨y, hy⟩
  have he : P x - x = P (x - y) - (x - y) := by
    rw [map_sub, hy]
    abel
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖P (x - y)‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ ‖P‖ * ‖x - y‖ + ‖x - y‖ := add_le_add (P.le_opNorm _) le_rfl
    _ = _ := by ring

omit [CompleteSpace X] in
/-- The defect of a bounded projection is bounded by the best approximation
distance to its range, with constant one plus the projection norm. -/
theorem norm_projectionDefect_le_infDist (P : Op) (hP : IsIdempotentElem P) (x : X) :
    ‖P x - x‖ ≤ (1 + ‖P‖) * Metric.infDist x (LinearMap.range (P : X →ₗ[ℝ] X)) := by
  apply norm_mapDefect_le_infDist_of_fixed
  rintro ⟨w, z, rfl⟩
  exact DFunLike.congr_fun hP z

private theorem exists_uniform_trialMap_bound (P : ℕ → Op)
    (hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) :
    ∃ M, ∀ n, ‖P n‖ ≤ M := by
  refine banach_steinhaus fun x => ?_
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto _ (hPt x))
  exact ⟨D, fun n => hD _ ⟨n, rfl⟩⟩

/-- Strongly convergent trial maps give uniform local approximation for
a quadratic equation with compact linearized perturbation. The error is
controlled by the map defect at the exact solution. The maps can include
a mesh-dependent linear stabilization. -/
theorem existsUnique_quadratic_approximation_withTrialMap (B : Bil) (D : Op)
    (P : ℕ → Op)
    (hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {x₀ f : X} (hx₀ : x₀ + (D x₀ + B x₀ x₀) = f)
    (hK : IsCompactOperator (D + (B x₀ + B.flip x₀)))
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + (D + (B x₀ + B.flip x₀))) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ x : X,
      x + P n (D x + B x x) = P n f ∧
      ‖x - x₀‖ ≤ C * ‖P n x₀ - x₀‖ ∧
      ‖x - x₀‖ ≤ r ∧
      (1 + (P n).comp (D + (B x + B.flip x)) : Op).IsInvertible ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P n (D x' + B x' x') = P n f → x' = x := by
  let K := D + (B x₀ + B.flip x₀)
  let M₀ := ‖(J.symm : Op)‖
  let C := 2 * M₀ + 1
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨M, hM⟩ := exists_uniform_trialMap_bound P hPt
  have hM_nn : 0 ≤ M := (norm_nonneg (P 0)).trans (hM 0)
  let L := C * M * ‖B‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let r := (1 / 4 : ℝ) / (L + 1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hLr : L * r ≤ 1 / 4 := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < L + 1)]
    linarith
  let Tn (n : ℕ) := (P n - 1 : Op).comp K
  have hTn : Tendsto (fun n => ‖Tn n‖) atTop (𝓝 0) := by
    apply tendsto_opNorm_comp_of_isCompactOperator _ hK
    intro x
    simpa only [sub_apply, one_apply_eq_self, sub_self] using
      (hPt x).sub (tendsto_const_nhds (x := x))
  have hsmall : ∀ᶠ n in atTop, M₀ * ‖Tn n‖ < 1 / 2 := by
    have hf : Tendsto (fun n => M₀ * ‖Tn n‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hTn.const_mul M₀
    exact hf.eventually (eventually_lt_nhds (by norm_num))
  have hdef0 : Tendsto (fun n => 2 * C * ‖P n x₀ - x₀‖) atTop (𝓝 0) := by
    have h := (hPt x₀).sub (tendsto_const_nhds (x := x₀))
    simpa only [sub_self, norm_zero, mul_zero] using h.norm.const_mul (2 * C)
  have hdef := hdef0.eventually (eventually_lt_nhds hr)
  refine ⟨2 * C, by positivity, r, hr, ?_⟩
  filter_upwards [hsmall, hdef] with n hn hd
  obtain ⟨Jn, hJn, hJnInv, -⟩ :=
    ContinuousLinearEquiv.exists_symm_norm_le_of_add J (Tn n) (by linarith only [hn])
  have hJn' : (Jn : Op) = 1 + (P n).comp K := by
    rw [hJn, hJ]
    ext x
    simp only [Tn, K, add_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply]
    abel
  have hInv : ‖(Jn.symm : Op)‖ ≤ C := by
    refine hJnInv.trans ?_
    change M₀ / (1 - M₀ * ‖Tn n‖) ≤ C
    rw [div_le_iff₀ (by linarith only [hn])]
    have hh : C / 2 ≤ C * (1 - M₀ * ‖Tn n‖) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by linarith only [hn]) hC.le
    dsimp only [C] at hh
    linarith only [hh]
  have hrn : C * ‖P n‖ * ‖B‖ * r ≤ 1 / 4 := by
    calc
      _ ≤ L * r := by dsimp only [L]; gcongr; exact hM n
      _ ≤ _ := hLr
  obtain ⟨x, hsol, hx, huniq⟩ :=
    existsUnique_quadratic_near_withTrialMap B D (P n)
      hx₀ Jn hJn' hC hr hInv hrn hd.le
  have hxR : ‖x - x₀‖ ≤ r := hx.trans hd.le
  let Δ := (P n).comp ((D + (B x + B.flip x)) - K)
  have hΔ : ‖Δ‖ ≤ ‖P n‖ * (2 * ‖B‖ * ‖x - x₀‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : (D + (B x + B.flip x)) - K = B (x - x₀) + B.flip (x - x₀) := by
      simp only [K, map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖B (x - x₀)‖ + ‖B.flip (x - x₀)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖x - x₀‖ + ‖B.flip‖ * ‖x - x₀‖ :=
        add_le_add (B.le_opNorm _) (B.flip.le_opNorm _)
      _ = _ := by rw [ContinuousLinearMap.opNorm_flip]; ring
  have hsmallΔ : ‖(Jn.symm : Op)‖ * ‖Δ‖ < 1 := by
    calc
      _ ≤ C * (‖P n‖ * (2 * ‖B‖ * ‖x - x₀‖)) :=
        mul_le_mul hInv hΔ (norm_nonneg _) hC.le
      _ ≤ C * (M * (2 * ‖B‖ * r)) := by gcongr; exact hM n
      _ = 2 * (L * r) := by dsimp only [L]; ring
      _ < 1 := by linarith only [hLr]
  obtain ⟨Jx, hJx, -, -⟩ := ContinuousLinearEquiv.exists_symm_norm_le_of_add Jn Δ hsmallΔ
  have hJx' : (Jx : Op) = 1 + (P n).comp (D + (B x + B.flip x)) := by
    rw [hJx, hJn']
    ext y
    simp only [Δ, add_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    abel
  exact ⟨x, hsol, hx, hxR, ⟨Jx, hJx'⟩, huniq⟩

/-- Strongly converging trial projections and a compact derivative of the
linear and quadratic perturbation give a unique nearby discrete solution
for all sufficiently fine levels.
The discrete Jacobians stay invertible, and the error is bounded uniformly
by the best approximation distance to the trial ranges. -/
theorem existsUnique_projectedQuadratic_approximation_withLinearPart (B : Bil) (D : Op)
    (P : ℕ → Op) (hP : ∀ n, IsIdempotentElem (P n))
    (hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {x₀ f : X} (hx₀ : x₀ + (D x₀ + B x₀ x₀) = f)
    (hK : IsCompactOperator (D + (B x₀ + B.flip x₀)))
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + (D + (B x₀ + B.flip x₀))) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ x : X,
      P n x = x ∧ x + P n (D x + B x x) = P n f ∧
      ‖x - x₀‖ ≤ C * Metric.infDist x₀ (LinearMap.range (P n : X →ₗ[ℝ] X)) ∧
      ‖x - x₀‖ ≤ r ∧
      (1 + (P n).comp (D + (B x + B.flip x)) : Op).IsInvertible ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P n (D x' + B x' x') = P n f → x' = x := by
  obtain ⟨C, hC, r, hr, hs⟩ :=
    existsUnique_quadratic_approximation_withTrialMap B D P hPt hx₀ hK J hJ
  obtain ⟨M, hM⟩ := exists_uniform_trialMap_bound P hPt
  have hM₀ : 0 ≤ M := (norm_nonneg (P 0)).trans (hM 0)
  refine ⟨C * (1 + M), by positivity, r, hr, ?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨x, hsol, hx, hxR, hJx, huniq⟩ := hn
  have hxrange : x = P n (f - (D x + B x x)) := by
    rw [map_sub]
    exact eq_sub_of_add_eq hsol
  have hPx : P n x = x := by
    calc
      P n x = P n (P n (f - (D x + B x x))) := congrArg (P n) hxrange
      _ = P n (f - (D x + B x x)) := DFunLike.congr_fun (hP n) _
      _ = x := hxrange.symm
  refine ⟨x, hPx, hsol, ?_, hxR, hJx, huniq⟩
  have hd := norm_projectionDefect_le_infDist (P n) (hP n) x₀
  calc
    _ ≤ C * ‖P n x₀ - x₀‖ := hx
    _ ≤ C * ((1 + ‖P n‖) * Metric.infDist x₀
        (LinearMap.range (P n : X →ₗ[ℝ] X))) := mul_le_mul_of_nonneg_left hd hC.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hM n)) Metric.infDist_nonneg) hC.le

/-- Strongly converging trial projections and a compact quadratic derivative
give a unique nearby discrete solution for all sufficiently fine levels.
The discrete Jacobians stay invertible, and the error is bounded uniformly
by the best approximation distance to the trial ranges. -/
theorem existsUnique_projectedQuadratic_approximation (B : Bil)
    (P : ℕ → Op) (hP : ∀ n, IsIdempotentElem (P n))
    (hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {x₀ f : X} (hx₀ : x₀ + B x₀ x₀ = f)
    (hK : IsCompactOperator (B x₀ + B.flip x₀))
    (J : X ≃L[ℝ] X) (hJ : (J : Op) = 1 + (B x₀ + B.flip x₀)) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ x : X,
      P n x = x ∧ x + P n (B x x) = P n f ∧
      ‖x - x₀‖ ≤ C * Metric.infDist x₀ (LinearMap.range (P n : X →ₗ[ℝ] X)) ∧
      ‖x - x₀‖ ≤ r ∧
      (1 + (P n).comp (B x + B.flip x) : Op).IsInvertible ∧
      ∀ x' : X, ‖x' - x₀‖ ≤ r → x' + P n (B x' x') = P n f → x' = x := by
  simpa only [zero_apply, zero_add] using
    existsUnique_projectedQuadratic_approximation_withLinearPart B 0 P hP hPt
      (by simpa only [zero_apply, zero_add] using hx₀)
      (by simpa only [zero_add] using hK) J (by simpa only [zero_add] using hJ)

end NonlinearGalerkin
