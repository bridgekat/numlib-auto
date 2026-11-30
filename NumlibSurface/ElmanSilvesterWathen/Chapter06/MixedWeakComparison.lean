/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.MaximumPrinciple
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02

/-!
# Elman, Silvester and Wathen, Chapter 6: Positive-part comparison with conservative convection and a natural outlet

This module accompanies Chapter 6 of [elman2014finite]. Nonnegative Sobolev functions have
nonnegative boundary trace.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n ", " Ω "]" => SobolevEuclidean n 1 2 Ω
local notation "μ[" n ", " Ω "]" => volume.restrict (Ω : Set E[n])

variable {n : ℕ} {Ω : Opens E[n]} {B : BoundaryData Ω}

/-- Nonnegative Sobolev functions have nonnegative boundary trace. -/
theorem convectionDiffusion_trace_nonneg (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) (v : H[n, Ω])
    (hv : ∀ᵐ x ∂μ[n, Ω], 0 ≤ fn v x) :
    ∀ᵐ x ∂B.σ, 0 ≤ T.traceL 2 ENNReal.ofNat_ne_top v x := by
  let G := stampacchiaTruncation
  have hG : IsStampacchiaTruncation G 1 := isStampacchiaTruncation_stampacchiaTruncation
  have hzero : fn (0 : H[n, Ω]) =ᵐ[μ[n, Ω]] fun x => G (fn (-v) x) := by
    filter_upwards [fn_zero (F := ℝ) (b := (basisFun (Fin n) ℝ).toBasis)
      (k := 1) (p := 2) (Ω := Ω) (μ := volume), fn_neg v, hv] with x hx hn hval
    rw [hx, hn, Pi.zero_apply, Pi.neg_apply, hG.eq_zero_of_nonpos _ (neg_nonpos.mpr hval)]
  let γ := T.traceL 2 ENNReal.ofNat_ne_top
  have ht := T.traceL_ae_eq_comp ENNReal.ofNat_ne_top hd hG.contDiff hG.abs_deriv_le hzero
  have hz : γ (0 : H[n, Ω]) =ᵐ[B.σ] (0 : E[n] → ℝ) := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 B.σ
  have hn : γ (-v) =ᵐ[B.σ] fun x => -γ v x := by
    rw [map_neg]
    exact Lp.coeFn_neg (γ v)
  filter_upwards [ht, hz, hn] with x h1 h2 h3
  change 0 ≤ γ v x
  have he : G (-γ v x) = 0 := by rw [← h3, ← h1, h2, Pi.zero_apply]
  by_contra! hneg
  exact (hG.pos_of_pos _ (neg_pos.mpr hneg)).ne' he

private theorem positivePart_zero_trace (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) {Γ : Set E[n]}
    {u v : H[n, Ω]} (hv : fn v =ᵐ[μ[n, Ω]] fun x => max (fn u x) 0)
    (hΓ : ∀ᵐ x ∂B.σ.restrict Γ, T.traceL 2 ENNReal.ofNat_ne_top u x ≤ 0) :
    poissonBoundaryTrace T Γ v = 0 := by
  let G := stampacchiaTruncation
  have hG : IsStampacchiaTruncation G 1 := isStampacchiaTruncation_stampacchiaTruncation
  have hcomp (z : H[n, Ω]) : ∃ q : H[n, Ω],
      fn q =ᵐ[μ[n, Ω]] fun x => G (fn z x) :=
    ((memSobolevMultiIndex z).contDiff_comp one_le_two hG.contDiff hG.zero
      hG.abs_deriv_le).exists_sobolevMultiIndex
  obtain ⟨p, hp⟩ := hcomp u
  have hpv : fn p =ᵐ[μ[n, Ω]] fun x => G (fn v x) := by
    filter_upwards [hv, hp] with x hx hy
    rw [hx, hy]
    rcases le_or_gt (fn u x) 0 with h | h
    · rw [max_eq_right h, hG.eq_zero_of_nonpos _ h, hG.zero]
    · rw [max_eq_left h.le]
  let γ := T.traceL 2 ENNReal.ofNat_ne_top
  have ht₁ := T.traceL_ae_eq_comp ENNReal.ofNat_ne_top hd hG.contDiff hG.abs_deriv_le hp
  have ht₂ := T.traceL_ae_eq_comp ENNReal.ofNat_ne_top hd hG.contDiff hG.abs_deriv_le hpv
  have hn := convectionDiffusion_trace_nonneg T hd v (hv.mono fun x hx => by
    rw [hx]
    exact le_max_right _ _)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq T Γ v).trans ?_
  filter_upwards [ae_restrict_of_ae ht₁, ae_restrict_of_ae ht₂,
    ae_restrict_of_ae hn, hΓ] with x h1 h2 h3 hx
  change γ v x = 0
  have hu₀ : G (γ v x) = 0 := by rw [← h2, h1, hG.eq_zero_of_nonpos _ hx]
  exact le_antisymm (le_of_not_gt fun he => (hG.pos_of_pos _ he).ne' hu₀) h3

set_option maxHeartbeats 1000000 in
-- Compare the pointwise representatives of the weak partial derivatives.
private theorem convectionDiffusion_test_positivePart (ε : ℝ)
    (w : Lp E[n] ⊤ μ[n, Ω]) {u v : H[n, Ω]}
    (hv : fn v =ᵐ[μ[n, Ω]] fun x => max (fn u x) 0) :
    convectionDiffusionForm Ω ε w u v = convectionDiffusionForm Ω ε w v v := by
  have hp : fn v =ᵐ[μ[n, Ω]] fun x => max (fn u x - 0) 0 := by simpa only [sub_zero] using hv
  have hd (i : Fin n) :=
    weakDeriv_single_ae_eq_of_fn_ae_eq_posPart_sub_const hp i
  have hD : Elliptic.dirichletForm Ω u v = Elliptic.dirichletForm Ω v v := by
    rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hd] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < fn u x
    · rw [hx i, indicator_of_mem (show x ∈ {x | 0 < fn u x} from h)]
    · rw [hx i, indicator_of_notMem (show x ∉ {x | 0 < fn u x} from h), mul_zero, zero_mul]
  have hC : convectionForm Ω w u v = convectionForm Ω w v v := by
    rw [convectionForm_apply, convectionForm_apply]
    apply integral_congr_ae
    filter_upwards [hv, ae_all_iff.mpr hd] with x hx hy
    by_cases h : 0 < fn u x
    · have he : gradFn v x = gradFn u x := by
        ext i
        simp only [gradFn_apply, hy i, indicator_of_mem (show x ∈ {x | 0 < fn u x} from h)]
      rw [he]
    · rw [hx, max_eq_right (le_of_not_gt h), mul_zero, mul_zero]
  simp only [convectionDiffusionForm_apply, hD, hC]

/-- A weak subsolution with nonpositive essential trace is nonpositive in
the volume when the form is coercive on the homogeneous mixed test space.
It suffices to check the subsolution inequality against nonnegative tests
that vanish wherever the subsolution is nonpositive. -/
theorem convectionDiffusion_nonpos_of_weak_subsolution (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) {Γ : Set E[n]}
    (ε : ℝ) (w : Lp E[n] ⊤ μ[n, Ω]) {γ : ℝ} (hγ : 0 < γ)
    (ha : ((convectionDiffusionForm Ω ε w).restrict
      (poissonBoundaryTrace T Γ).ker).IsCoerciveWith γ)
    (u : H[n, Ω])
    (hΓ : ∀ᵐ x ∂B.σ.restrict Γ, T.traceL 2 ENNReal.ofNat_ne_top u x ≤ 0)
    (hu : ∀ v : H[n, Ω], poissonBoundaryTrace T Γ v = 0 →
      (∀ᵐ x ∂μ[n, Ω], 0 ≤ fn v x ∧ (fn u x ≤ 0 → fn v x = 0)) →
      convectionDiffusionForm Ω ε w u v ≤ 0) :
    ∀ᵐ x ∂μ[n, Ω], fn u x ≤ 0 := by
  obtain ⟨v, hv₀⟩ := ((memSobolevMultiIndex u).posPart_sub_const one_le_two
    (show (0 : ℝ) ≤ 0 from le_rfl)).exists_sobolevMultiIndex
  have hv : fn v =ᵐ[μ[n, Ω]] fun x => max (fn u x) 0 := by simpa only [sub_zero] using hv₀
  have htrace := positivePart_zero_trace T hd hv hΓ
  have htest := hu v htrace (hv.mono fun x hx => by
    rw [hx]
    exact ⟨le_max_right _ _, max_eq_right⟩)
  rw [convectionDiffusion_test_positivePart ε w hv] at htest
  have hvnorm : γ * ‖v‖ ^ 2 ≤ 0 := (ha ⟨v, htrace⟩).trans htest
  have hvz : v = 0 := by
    by_contra hne
    exact (not_le_of_gt (mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hne)))) hvnorm
  have he : fn v =ᵐ[μ[n, Ω]] 0 := hvz ▸ fn_zero
  filter_upwards [he, hv] with x hx hy
  exact (le_max_left (fn u x) 0).trans_eq (hy.symm.trans hx)

end

end ElmanSilvesterWathen.Chapter06
