/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 5: The explicit sine-target Poisson control solution

This module accompanies Chapter 5 of [elman2014finite]. The sine product is an exact eigenmode of
the negative Laplacian.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open ContinuousLinearMap
open scoped ENNReal Gradient Laplacian

namespace ElmanSilvesterWathen.Chapter05

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => squareControlDomain
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)

private abbrev S (a : Fin 2) (x : V) := Real.sin (Real.pi * x a)
private abbrev C (a : Fin 2) (x : V) := Real.cos (Real.pi * x a)

private theorem smooth_sinCoord (a : Fin 2) (m : WithTop ℕ∞) : ContDiff ℝ m (S a) :=
  Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj a : V →L[ℝ] ℝ).contDiff)

private theorem smooth_cosCoord (a : Fin 2) (m : WithTop ℕ∞) : ContDiff ℝ m (C a) :=
  Real.contDiff_cos.comp (contDiff_const.mul (EuclideanSpace.proj a : V →L[ℝ] ℝ).contDiff)

private theorem fderiv_sinCoord (a : Fin 2) (x : V) :
    fderiv ℝ (S a) x = (Real.cos (Real.pi * x a) * Real.pi) • EuclideanSpace.proj a := by
  have h : HasFDerivAt (fun y : V => Real.pi * y a) (Real.pi • EuclideanSpace.proj a) x :=
    (EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt.const_mul Real.pi
  simpa only [S, Function.comp_def, smul_smul]
    using ((Real.hasDerivAt_sin _).comp_hasFDerivAt x h).fderiv

private theorem fderiv_cosCoord (a : Fin 2) (x : V) :
    fderiv ℝ (C a) x = (-Real.sin (Real.pi * x a) * Real.pi) • EuclideanSpace.proj a := by
  have h : HasFDerivAt (fun y : V => Real.pi * y a) (Real.pi • EuclideanSpace.proj a) x :=
    (EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt.const_mul Real.pi
  simpa only [C, Function.comp_def, smul_smul]
    using ((Real.hasDerivAt_cos _).comp_hasFDerivAt x h).fderiv

private theorem proj_single_real (a b : Fin 2) :
    (EuclideanSpace.proj a : V →L[ℝ] ℝ) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then 1 else 0 := by
  change (EuclideanSpace.single b (1 : ℝ)) a = _
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem sineTarget_smooth : ContDiff ℝ 2 sineTarget :=
  (smooth_sinCoord 0 2).mul (smooth_sinCoord 1 2)

private theorem sineTarget_first (a : Fin 2) (x : V) :
    fderiv ℝ sineTarget x (EuclideanSpace.single a 1) =
      Real.pi * (if a = 0 then C 0 x * S 1 x else S 0 x * C 1 x) := by
  have hS (j : Fin 2) := (smooth_sinCoord j 1).differentiable one_ne_zero x
  have hl : sineTarget = S 0 * S 1 := rfl
  rw [hl, fderiv_mul (hS 0) (hS 1), add_apply, smul_apply, smul_apply,
    fderiv_sinCoord, fderiv_sinCoord, smul_apply, smul_apply, proj_single_real, proj_single_real]
  fin_cases a <;> norm_num [smul_eq_mul] <;> ring

private theorem sineTarget_second (a : Fin 2) (x : V) :
    fderiv ℝ (fun y => fderiv ℝ sineTarget y (EuclideanSpace.single a 1)) x
      (EuclideanSpace.single a 1) = -Real.pi ^ 2 * sineTarget x := by
  have hS (j : Fin 2) := (smooth_sinCoord j 1).differentiable one_ne_zero x
  have hC (j : Fin 2) := (smooth_cosCoord j 1).differentiable one_ne_zero x
  simp_rw [sineTarget_first]
  fin_cases a
  · simp only [Fin.zero_eta, ite_true]
    change fderiv ℝ (fun y => Real.pi * (C 0 * S 1) y) x (EuclideanSpace.single 0 1) = _
    rw [fderiv_const_mul ((hC 0).mul (hS 1)) _, fderiv_mul (hC 0) (hS 1), smul_apply,
      add_apply, smul_apply, smul_apply, fderiv_sinCoord, fderiv_cosCoord, smul_apply, smul_apply,
      proj_single_real, proj_single_real]
    norm_num [smul_eq_mul, sineTarget]
    ring
  · have h : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h, ite_false]
    change fderiv ℝ (fun y => Real.pi * (S 0 * C 1) y) x (EuclideanSpace.single 1 1) = _
    rw [fderiv_const_mul ((hS 0).mul (hC 1)) _, fderiv_mul (hS 0) (hC 1), smul_apply,
      add_apply, smul_apply, smul_apply, fderiv_sinCoord, fderiv_cosCoord, smul_apply, smul_apply,
      proj_single_real, proj_single_real]
    norm_num [smul_eq_mul, sineTarget]
    ring

/-- The sine product is an exact eigenmode of the negative Laplacian. -/
theorem laplacian_sineTarget (x : V) : Δ sineTarget x = -(2 * Real.pi ^ 2) * sineTarget x := by
  have hs : ContDiffAt ℝ 2 sineTarget x := sineTarget_smooth.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ sineTarget) x :=
    (hs.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have he (i : Fin 2) :
      fderiv ℝ (fun y => fderiv ℝ sineTarget y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ sineTarget) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single, Fin.sum_univ_two,
    ← he, ← he, sineTarget_second, sineTarget_second]
  ring

/-- The open square of the control reference examples is bounded. -/
theorem squareControlDomain_bounded : Bornology.IsBounded (Ω : Set V) := by
  refine (Metric.isBounded_closedBall.subset
    (EuclideanSpace.rect_subset_closedBall (-1) 1 (-1) 1)).subset ?_
  intro x hx
  change x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1 at hx
  rw [EuclideanSpace.mem_rect]
  exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩

/-- The sine target has a homogeneous Sobolev representative. It is
a Dirichlet eigenmode with eigenvalue (2pi^2). -/
theorem exists_sineTargetPoissonMode :
    ∃ y : H, fn y =ᵐ[μ] sineTarget ∧ y ∈ SobolevEuclideanZero 2 1 2 Ω ∧
      stateL2 Ω y = example_5_1_3.target ∧
      equation_5_2 y ((2 * Real.pi ^ 2) • example_5_1_3.target) := by
  have hSmooth := sineTarget_smooth.contDiffOn.contDiffOnClosure squareControlDomain.isOpen
  obtain ⟨w, hw⟩ := (hSmooth.memSobolevMultiIndex_of_isBounded_of_le Ω squareControlDomain_bounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  let y := Chapter01.poissonH2ToH1 w
  have hy : fn y =ᵐ[μ] sineTarget := hw
  have hb : Set.EqOn sineTarget 0 (frontier (Ω : Set V)) := by
    intro x hx
    simpa [example_5_1_3_state] using example_5_1_3_state_eq_zero_on_frontier 0 hx
  have hzero : y ∈ SobolevEuclideanZero 2 1 2 Ω :=
    SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top y hy
      sineTarget_smooth.continuous.continuousOn hb
  refine ⟨y, hy, hzero, Lp.ext (hy.trans example_5_1_3_target_ae.symm), ?_⟩
  have hL : -sobolevLaplacianL Ω w = (2 * Real.pi ^ 2) • example_5_1_3.target := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω w),
      Chapter01.poissonLaplacian_ae_eq sineTarget_smooth.contDiffOn hw,
      Lp.coeFn_smul (2 * Real.pi ^ 2) example_5_1_3.target,
      example_5_1_3_target_ae] with x hx hΔ hs htarget
    rw [hx, Pi.neg_apply, hΔ, laplacian_sineTarget, hs, Pi.smul_apply, smul_eq_mul, htarget]
    ring
  apply equation_5_2_iff.mpr
  intro v hv
  have hsame : fn y =ᵐ[μ] fn w := by
    dsimp only [y, Chapter01.poissonH2ToH1, fn_toLowerOrder]
    exact Filter.EventuallyEq.rfl
  exact (Elliptic.dirichletForm_eq_load_neg_sobolevLaplacianL w hsame v hv)
    |>.trans (congrArg (fun g : ControlL2 Ω => Elliptic.load Ω g v) hL)

end
end ElmanSilvesterWathen.Chapter05

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter05

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => squareControlDomain
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "H₀" => SobolevEuclideanZero 2 1 2 Ω
local notation "L²" => ControlL2 Ω
local notation "F" => stateL2 Ω
local notation "A" => Elliptic.dirichletForm Ω
local notation "L" => Elliptic.load Ω
local notation "μ" => volume.restrict (Ω : Set V)

private theorem state_row_sub {y z : H} {u v : L²}
    (hy : equation_5_2 y u) (hz : equation_5_2 z v) : equation_5_2 (z - y) (v - u) := by
  apply equation_5_2_iff.mpr
  intro w hw
  rw [map_sub, sub_apply, equation_5_2_iff.mp hz w hw, equation_5_2_iff.mp hy w hw,
    Elliptic.load_apply_inner, Elliptic.load_apply_inner, Elliptic.load_apply_inner, inner_sub_left]

private theorem state_control_unique {y : H} {u v : L²}
    (hu : equation_5_2 y u) (hv : equation_5_2 y v) : v = u := by
  have hs := equation_5_2_iff.mp (state_row_sub hu hv)
  rw [sub_self] at hs
  have hL : SobolevEuclideanZero.toDualL2 2 Ω (v - u) = 0 := by
    apply ContinuousLinearMap.ext
    intro t
    have ht := hs t t.property
    rw [map_zero, zero_apply] at ht
    exact ht.symm
  exact sub_eq_zero.mp ((@SobolevEuclideanZero.toDualL2_injective 2 squareControlDomain)
    (hL.trans (map_zero _).symm))

private theorem squareControl_minimizers_equal {β : ℝ} (hβ : 0 ≤ β) {target : L²}
    {G y z : H} {u v : L²}
    (hy : distributedPoissonControl β target G y u)
    (hz : distributedPoissonControl β target G z v) : (z, v) = (y, u) := by
  obtain ⟨hyS, hyB, py, hpy, hgu⟩ :=
    (poissonControl_optimality_iff squareControlDomain_bounded hβ).mp hy
  obtain ⟨hzS, hzB, pz, hpz, hgv⟩ :=
    (poissonControl_optimality_iff squareControlDomain_bounded hβ).mp hz
  let dy := z - y
  let dp := pz - py
  let du := v - u
  have hdy : dy ∈ H₀ := by
    change z - y ∈ H₀
    rw [show z - y = (z - G) - (y - G) by abel]
    exact (SobolevEuclideanZero 2 1 2 squareControlDomain).sub_mem (equation_5_3_iff.mp hzB)
      (equation_5_3_iff.mp hyB)
  have hdp : dp ∈ H₀ := (SobolevEuclideanZero 2 1 2 squareControlDomain).sub_mem hpz.1 hpy.1
  have hS := equation_5_2_iff.mp (state_row_sub hyS hzS)
  have hAdjSrc : (target - F z) - (target - F y) = -F dy := by
    dsimp only [dy]
    rw [map_sub]
    abel
  have hAdj := equation_5_2_iff.mp (state_row_sub hpy.2 hpz.2)
  rw [hAdjSrc] at hAdj
  have hguv : β • du = F dp := by
    dsimp only [du, dp]
    rw [smul_sub, map_sub, hgv, hgu]
  have hPair : β * ‖du‖ ^ 2 = -‖F dy‖ ^ 2 := by
    calc
      _ = ⟪β • du, du⟫_ℝ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = ⟪F dp, du⟫_ℝ := by rw [hguv]
      _ = A dy dp := by
        rw [real_inner_comm]
        exact (hS dp hdp).symm
      _ = A dp dy := by simpa using Elliptic.dirichletForm_isHermitian Ω dy dp
      _ = _ := by
        rw [hAdj dy hdy, Elliptic.load_apply_inner]
        change ⟪-F dy, F dy⟫_ℝ = _
        rw [inner_neg_left, real_inner_self_eq_norm_sq]
  have hzF : F dy = 0 := by
    have he : ‖F dy‖ ^ 2 = 0 := le_antisymm
      (by linarith only [hPair, mul_nonneg hβ (sq_nonneg ‖du‖)]) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hdy0 : dy = 0 := SobolevMultiIndex.fnL_injective (hzF.trans (map_zero F).symm)
  have hZY : z = y := sub_eq_zero.mp hdy0
  subst z
  exact Prod.ext rfl (state_control_unique hyS hzS)

set_option maxHeartbeats 2000000 in
-- The state, adjoint, and control all have a common Sobolev or Lebesgue representative.
/-- **Example 5.1.3** of [elman2014finite]. The explicit state and source
are the unique minimizer of the distributed Poisson control problem
for every nonnegative regularization parameter. -/
theorem example_5_1_3_solution (β : ℝ) (hβ : 0 ≤ β) :
    ∃ y : H, ∃ u : L²,
      fn y =ᵐ[μ] example_5_1_3_state β ∧
      (u : V → ℝ) =ᵐ[μ] example_5_1_3_control β ∧
      distributedPoissonControl β example_5_1_3.target example_5_1_3.lift y u ∧
      ∀ (z : H) (v : L²), distributedPoissonControl β example_5_1_3.target example_5_1_3.lift z v →
        (z, v) = (y, u) := by
  obtain ⟨y₀, hrep, h0, htarget, hEq⟩ := exists_sineTargetPoissonMode
  let t := example_5_1_3.target
  let eigenvalue : ℝ := 2 * Real.pi ^ 2
  let d := 1 + β * eigenvalue ^ 2
  let c := d⁻¹
  let y := c • y₀
  let u := (eigenvalue * c) • t
  let p := (β * eigenvalue * c) • y₀
  have hd : 0 < d := by dsimp only [d]; positivity
  have hde : d = 1 + 4 * β * Real.pi ^ 4 := by dsimp only [d, eigenvalue]; ring
  have hcoeff : (β * eigenvalue * c) * eigenvalue = 1 - c := by
    dsimp only [c, d]
    field_simp [(show 1 + β * eigenvalue ^ 2 ≠ 0 from hd.ne')]
    ring
  have state_scaled (k : ℝ) : equation_5_2 (k • y₀) ((k * eigenvalue) • t) := by
    apply equation_5_2_iff.mpr
    intro w hw
    rw [map_smul, smul_apply, equation_5_2_iff.mp hEq w hw,
      Elliptic.load_apply_inner, Elliptic.load_apply_inner, real_inner_smul_left,
      real_inner_smul_left, smul_eq_mul]
    dsimp only [t, eigenvalue]
    ring
  have hyS : equation_5_2 y u := by
    have h := state_scaled c
    simpa only [y, u, mul_comm c eigenvalue] using h
  have hyB : equation_5_3 example_5_1_3.lift y := by
    apply equation_5_3_iff.mpr
    change y - 0 ∈ H₀
    rw [sub_zero]
    exact (SobolevEuclideanZero 2 1 2 squareControlDomain).smul_mem c h0
  have hP : equation_5_9 t y p := by
    refine ⟨(SobolevEuclideanZero 2 1 2 squareControlDomain).smul_mem _ h0, ?_⟩
    have ht : t - F y = (1 - c) • t := by
      rw [show F y = c • t
        from ((stateL2 squareControlDomain).map_smul _ _).trans (congrArg (c • ·) htarget)]
      rw [sub_smul, one_smul]
    rw [ht, ← hcoeff]
    exact state_scaled _
  have hg : β • u = F p := by
    dsimp only [u, p]
    rw [smul_smul, map_smul, htarget, ← mul_assoc]
  have hMin : distributedPoissonControl β t example_5_1_3.lift y u :=
    (poissonControl_optimality_iff squareControlDomain_bounded hβ).mpr ⟨hyS, hyB, p, hP, hg⟩
  refine ⟨y, u, ?_, ?_, hMin, fun z v hv => squareControl_minimizers_equal hβ hMin hv⟩
  · refine (fn_smul c y₀).trans (hrep.mono fun x hx => ?_)
    rw [Pi.smul_apply, smul_eq_mul, hx, example_5_1_3_state, ← hde]
    dsimp only [c]
    exact (div_eq_inv_mul _ _).symm
  · refine (Lp.coeFn_smul (eigenvalue * c) t).trans (example_5_1_3_target_ae.mono fun x hx => ?_)
    rw [Pi.smul_apply, smul_eq_mul, hx, example_5_1_3_control, ← hde]
    dsimp only [c, eigenvalue]
    ring

end
end ElmanSilvesterWathen.Chapter05
