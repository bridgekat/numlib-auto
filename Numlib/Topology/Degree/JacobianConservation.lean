/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.CPolynomial
import Numlib.Analysis.Calculus.DifferentialForm.CompactFlux
import Numlib.Analysis.Calculus.DifferentialForm.TopDegree
import Numlib.Topology.Degree.JacobianHomotopy

/-!
# Conservation of the localized signed Jacobian integral
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def basisVolume {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    E [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := b.det
  cont := by
    change Continuous (fun v : Fin n → E ↦ b.det v)
    simp only [Module.Basis.det_apply]
    apply Continuous.matrix_det
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)

private theorem basisVolume_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (v : Fin n → E) :
    basisVolume b v = b.det v := rfl

omit [FiniteDimensional ℝ E] in
private theorem contDiff_pullback {n : ℕ} {g : ℝ × E → E}
    {form : E → E [⋀^Fin n]→L[ℝ] ℝ} (hg : ContDiff ℝ ∞ g)
    (hform : ContDiff ℝ ∞ form) :
    ContDiff ℝ 1 (fun z ↦ (form (g z)).compContinuousLinearMap (fderiv ℝ g z)) := by
  let T (L : (ℝ × E) →L[ℝ] E) :
      (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ((ℝ × E) [⋀^Fin n]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L
  have hT : ContDiff ℝ 1 T := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM univ).contDiffOn
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (hT.comp hd).clm_apply ((hform.comp hg).of_le (by simp))

variable {ι : Type*} [Fintype ι]
local notation "S" => EuclideanSpace ℝ ι

/-- The signed spatial Jacobian integral of a smooth homotopy is constant
when its target test function is supported strictly away from the side
boundary. The proof applies compact flux conservation to the closed
pullback of the test function times the volume form. -/
theorem smoothJacobianIntegralInvariance : SmoothJacobianIntegralInvariance ι := by
  classical
  intro U H ho hb hH r _ hclear w hw hwzero s t hs ht
  let n := Module.finrank ℝ S
  let B : Module.Basis (Fin n) ℝ S := Module.finBasis ℝ S
  let ωform (y : S) := w y • basisVolume B
  let α (z : ℝ × S) := (ωform (H z)).compContinuousLinearMap (fderiv ℝ H z)
  have hω : ContDiff ℝ ∞ ωform := hw.smul contDiff_const
  have hα : ContDiff ℝ 1 α := contDiff_pullback hH hω
  have hclosed (z : ℝ × S) : extDeriv α z = 0 :=
    ContinuousAlternatingMap.extDeriv_pullback_eq_zero_of_finrank_le le_rfl
      (hω.differentiable (by simp) (H z)) hH.contDiffAt
  let D : Set (ℝ × S) := Prod.snd ⁻¹' U
  have hDo : IsOpen D := ho.preimage continuous_snd
  let A := D.indicator α
  have hA (z : ℝ × S) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 A z ∧ extDeriv A z = 0 := by
    apply ContinuousAlternatingMap.contDiffAt_extDeriv_indicator_eq_zero hDo hα.contDiffAt
      (hclosed z)
    intro hzf
    have hzc : z.2 ∈ closure U :=
      closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_snd) (frontier_subset_closure hzf)
    have hzn : z.2 ∉ U := fun hh ↦ hzf.2 (hDo.interior_eq.symm ▸ hh)
    have hzx : z.2 ∈ frontier U := by rw [frontier, ho.interior_eq]; exact ⟨hzc, hzn⟩
    have hzR : r < ‖H z‖ := hclear z.1 hz z.2 hzx
    filter_upwards [hH.continuous.norm.continuousAt.eventually_mem (Ioi_mem_nhds hzR)] with z' hz'
    have hnb : H z' ∉ ball (0 : S) r := by
      rw [mem_ball_zero_iff]
      exact not_lt_of_ge (le_of_lt hz')
    simp only [α, ωform, hwzero _ hnb, zero_smul]
    ext f
    simp
  let v : Fin (n + 1) → ℝ × S := Fin.cons (1, 0) (fun i ↦ (0, B i))
  let flux (i : Fin (n + 1)) (z : ℝ × S) := (-1 : ℝ) ^ i.val * A z (i.removeNth v)
  have hcomponent (i : Fin (n + 1)) (z : ℝ × S) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 (fun y ↦ A y (i.removeNth v)) z :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × S) ℝ (i.removeNth v)).contDiff.comp_contDiffAt z
      (hA z hz).1)
  have hflux (i : Fin (n + 1)) (z : ℝ × S) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 (flux i) z :=
    contDiffAt_const.mul (hcomponent i z hz)
  have hderivFlux (i : Fin (n + 1)) (z : ℝ × S) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (flux i) z (v i) =
        (-1 : ℝ) ^ i.val • fderiv ℝ (fun y ↦ A y (i.removeNth v)) z (v i) := by
    have hd := (hcomponent i z hz).differentiableAt one_ne_zero
    exact ((hd.hasFDerivAt.const_mul ((-1 : ℝ) ^ i.val)).fderiv
      |> congrArg (fun L : (ℝ × S) →L[ℝ] ℝ ↦ L (v i)))
  have hzDiv (z : ℝ × S) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ∑ i, fderiv ℝ (flux i) z (v i) = 0 := by
    have he := congrArg (fun Ψ : (ℝ × S) [⋀^Fin (n + 1)]→L[ℝ] ℝ ↦ Ψ v) (hA z hz).2
    change extDeriv A z v = _ at he
    rw [extDeriv_apply ((hA z hz).1.differentiableAt one_ne_zero)] at he
    have hzero : (0 : (ℝ × S) [⋀^Fin (n + 1)]→L[ℝ] ℝ) v = 0 := rfl
    simpa only [hderivFlux _ z hz, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg,
      Int.cast_one, hzero] using he
  have hdiv (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (x : S) (_ : x ∈ closure U) :
      fderiv ℝ (flux 0) (u, x) (1, 0) +
        ∑ i, fderiv ℝ (flux i.succ) (u, x) (0, B i) = 0 := by
    simpa only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ] using
      hzDiv (u, x) (Ioo_subset_Icc_self hu)
  have hsupp (i : Fin n) (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) (x : S) (hx : x ∉ closure U) :
      flux i.succ (u, x) = 0 := by
    have hxU : (u, x) ∉ D := fun hxU ↦ hx (subset_closure hxU)
    simp [flux, A, indicator_of_notMem hxU]
  have hI := setIntegral_timeFlux_eq_of_zero_divergence
    (μ := volume) hb.isCompact_closure B (hflux 0) (fun i ↦ hflux i.succ) hsupp hdiv hs ht
  have heval (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : S) (hx : x ∈ closure U) :
      flux 0 (u, x) = (fderiv ℝ (fun y ↦ H (u, y)) x).det * w (H (u, x)) := by
    by_cases hxU : x ∈ U
    · have huD : (u, x) ∈ D := hxU
      have hd : fderiv ℝ (fun y ↦ H (u, y)) x =
          (fderiv ℝ H (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ S) :=
        (((hH.differentiable (by simp) (u, x)).hasFDerivAt).comp x
          (hasFDerivAt_prodMk_right u x)).fderiv
      simp only [flux, Fin.val_zero, pow_zero, one_mul, A, indicator_of_mem huD, α, ωform,
        Fin.removeNth_zero, v, Fin.tail_cons,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, basisVolume_apply, hd]
      let L := (fderiv ℝ H (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ S)
      change w (H (u, x)) * B.det (L.toLinearMap ∘ B) = L.det * w (H (u, x))
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
      exact mul_comm _ _
    · have hxb : x ∈ frontier U := by rw [frontier, ho.interior_eq]; exact ⟨hx, hxU⟩
      have hnb : H (u, x) ∉ ball (0 : S) r := by
        rw [mem_ball_zero_iff]
        exact not_lt_of_ge (le_of_lt (hclear u hu x hxb))
      have hnuD : (u, x) ∉ D := hxU
      simp [flux, A, indicator_of_notMem hnuD, hwzero _ hnb]
  rw [setIntegral_congr_fun hb.isCompact_closure.measurableSet (heval s hs),
    setIntegral_congr_fun hb.isCompact_closure.measurableSet (heval t ht)] at hI
  exact hI

/-- The signed counts at two regular slices of an admissible smooth
homotopy agree, including when there are singular intermediate slices. -/
theorem smoothRegularHomotopyInvariance : SmoothRegularHomotopyInvariance ι :=
  smoothRegularHomotopyInvariance_of_jacobianIntegral smoothJacobianIntegralInvariance

/-- The Brouwer degree in a finite-dimensional Euclidean space, constructed
from regular signed zero counts on smooth approximations. -/
noncomputable def euclidean (ι : Type*) [Fintype ι] : BrouwerDegree (EuclideanSpace ℝ ι) :=
  of_smoothRegularHomotopyInvariance smoothRegularHomotopyInvariance

end BrouwerDegree
