/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticSymmetryBranches

/-!
# Galerkin approximation of the normalized symmetry-breaking equations

A uniform lower bound for the discrete augmented derivative suffices for
quasi-optimal approximation at zero amplitude. Each sufficiently fine
discretization admits its own local asymmetric branch through that zero.
-/

open Filter
open scoped Topology

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form[" Y "]" => Y →L[ℝ] Dual[Y]

private def restrictQuadratic (N : Z →L[ℝ] Form[Z]) (V : Submodule ℝ Z) :
    V →L[ℝ] Form[V] :=
  let post := (compL ℝ V Z ℝ).flip V.subtypeL
  let push := compL ℝ Z Dual[Z] Dual[V] post
  let pull := (compL ℝ V Z Dual[V]).flip V.subtypeL
  (pull.comp (push.comp N)).comp V.subtypeL

private theorem restrictQuadratic_apply (N : Z →L[ℝ] Form[Z]) (V : Submodule ℝ Z)
    (x y t : V) : restrictQuadratic N V x y t = N x y t := rfl

/-- A regular finite-dimensional Galerkin root gives an even amplitude branch
of the Galerkin equation on the same trial and test space. -/
theorem exists_quadraticGalerkin_amplitude_branch (A : Form[Z]) (N P : Z →L[ℝ] Form[Z])
    (f : Dual[Z]) (V : Submodule ℝ Z) [FiniteDimensional ℝ V] (z : V)
    (hz : ∀ t : V, A z t + N z z t = f t)
    (hJ : ∀ y : V, (∀ t : V, (A + (N z + N.flip z)) y t = 0) → y = 0) :
    ∃ ψ : ℝ → V, ψ 0 = z ∧ ContDiffAt ℝ 1 ψ 0 ∧ (∀ s, ψ (-s) = ψ s) ∧
      ∀ᶠ s in 𝓝 0, ∀ t : V, A (ψ s) t + (N + s ^ 2 • P) (ψ s) (ψ s) t = f t := by
  let Aₕ := A.bilinearComp V.subtypeL V.subtypeL
  let Nₕ := restrictQuadratic N V
  let Pₕ := restrictQuadratic P V
  let fₕ := f.comp V.subtypeL
  let Jₕ : Form[V] := Aₕ + (Nₕ z + Nₕ.flip z)
  have hr : Aₕ z + Nₕ z z = fₕ := ContinuousLinearMap.ext fun t => hz t
  have hj : Function.Injective Jₕ := (injective_iff_map_eq_zero Jₕ).mpr fun y hy =>
    hJ y fun t => DFunLike.congr_fun hy t
  let e : Module.Dual ℝ V ≃ₗ[ℝ] Dual[V] := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ Dual[V] := e.finiteDimensional
  have hd : Module.finrank ℝ V = Module.finrank ℝ Dual[V] :=
    Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Jₕ.toLinearMap) hd).mp hj
  have hi : Jₕ.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr hs), rfl⟩
  obtain ⟨ψ, hψ, hc, he, hq⟩ := exists_quadratic_amplitude_branch Aₕ Nₕ Pₕ fₕ z hr hi
  refine ⟨ψ, hψ, hc, he, hq.mono fun s h t => ?_⟩
  simpa only [Aₕ, Nₕ, Pₕ, fₕ, add_apply, smul_apply, bilinearComp_apply,
    restrictQuadratic_apply, comp_apply, Submodule.subtypeL_apply] using DFunLike.congr_fun h t

variable [CompleteSpace Z]

/-- Uniform stability of the exact augmented derivative restricted to the
trial spaces gives quasi-optimal approximation and a regular Galerkin zero
for all sufficiently fine spaces. -/
theorem existsUnique_quadraticGalerkin_regularRoot (A : Form[Z]) (N : Z →L[ℝ] Form[Z])
    (f : Dual[Z]) (z₀ : Z) (hz₀ : A z₀ + N z₀ z₀ = f)
    (hJ : (A + (N z₀ + N.flip z₀)).IsInvertible)
    (V : ℕ → Submodule ℝ Z) [∀ n, FiniteDimensional ℝ (V n)]
    (hdense : ∀ z, Tendsto (fun n => Metric.infDist z (V n : Set Z)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ z : V n, γ * ‖z‖ ≤ ‖((A + (N z₀ + N.flip z₀)).bilinearComp
      (V n).subtypeL (V n).subtypeL) z‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ z : V n,
      (∀ t : V n, A z t + N z z t = f t) ∧
      ‖(z : Z) - z₀‖ ≤ C * Metric.infDist z₀ (V n : Set Z) ∧ ‖(z : Z) - z₀‖ ≤ r ∧
      (∀ w : V n, ‖(w : Z) - z₀‖ ≤ r → (∀ t : V n, A w t + N w w t = f t) → w = z) ∧
      ∀ y : V n, (∀ t : V n, (A + (N z + N.flip z)) y t = 0) → y = 0 := by
  obtain ⟨S, hS⟩ := hJ
  let D := -(N z₀ + N.flip z₀)
  have hAD : (S : Form[Z]) + D = A := by
    rw [hS]
    exact add_neg_cancel_right _ _
  have hterm (z t : Z) : S z t + (D z t + N z z t) = A z t + N z z t := by
    have he := DFunLike.congr_fun (DFunLike.congr_fun hAD z) t
    change S z t + D z t = A z t at he
    rw [← add_assoc, he]
  have hzero : D + (N z₀ + N.flip z₀) = 0 := neg_add_cancel _
  have hroot : S z₀ + (D z₀ + N z₀ z₀) = f :=
    ContinuousLinearMap.ext fun t => (hterm z₀ t).trans (DFunLike.congr_fun hz₀ t)
  obtain ⟨C, hC, r, hr, hN⟩ := existsUnique_bStable_quadraticGalerkin_withLinearPart
    S N D hroot (hzero.symm ▸ isCompactOperator_zero)
    (by rw [hzero, add_zero]; exact ⟨S, rfl⟩) V hdense hγ (by rw [hS]; exact hstab)
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [hN] with n hn
  obtain ⟨z, hz, herr, hnear, huniq, hlin⟩ := hn
  refine ⟨z, fun t => (hterm z t).symm.trans (hz t), herr, hnear, ?_, ?_⟩
  · intro w hw hf
    exact huniq w hw fun t => (hterm w t).trans (hf t)
  · intro y hy
    apply hlin y
    intro t
    have he := DFunLike.congr_fun (DFunLike.congr_fun hAD (y : Z)) (t : Z)
    change S y t + D y t = A y t at he
    rw [← add_assoc, he]
    exact hy t

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "T" => SymmetryState U W

/-- The scalar remains free and the Galerkin state and null vector
belong to the even and odd trial spaces respectively. -/
def symmetryTrial (V : Submodule ℝ U) (Wₕ : Submodule ℝ W) : Submodule ℝ T :=
  (⊤ : Submodule ℝ ℝ).prod (V.prod Wₕ)

/-- A state belongs to the augmented trial space exactly when its even and odd components belong to
their respective trial subspaces; the scalar parameter is unrestricted. -/
theorem mem_symmetryTrial {V : Submodule ℝ U} {Wₕ : Submodule ℝ W} {z : T} :
    z ∈ symmetryTrial V Wₕ ↔ z.2.1 ∈ V ∧ z.2.2 ∈ Wₕ := by
  simp [symmetryTrial]

instance (V : Submodule ℝ U) (Wₕ : Submodule ℝ W)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Wₕ] :
    FiniteDimensional ℝ (symmetryTrial V Wₕ) := by
  let : FiniteDimensional ℝ (V.prod Wₕ) := (V.prodEquiv Wₕ).symm.finiteDimensional
  exact ((⊤ : Submodule ℝ ℝ).prodEquiv (V.prod Wₕ)).symm.finiteDimensional

/-- The two component best-approximation distances bound the augmented distance. -/
theorem symmetryTrial_infDist_le (V : Submodule ℝ U) (Wₕ : Submodule ℝ W) (z : T) :
    Metric.infDist z (symmetryTrial V Wₕ : Set T) ≤
      Metric.infDist z.2.1 (V : Set U) + Metric.infDist z.2.2 (Wₕ : Set W) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v, hv, hdv⟩ := (Metric.infDist_lt_iff ⟨0, V.zero_mem⟩).mp
    (lt_add_of_pos_right (Metric.infDist z.2.1 (V : Set U)) (half_pos hε))
  obtain ⟨w, hw, hdw⟩ := (Metric.infDist_lt_iff ⟨0, Wₕ.zero_mem⟩).mp
    (lt_add_of_pos_right (Metric.infDist z.2.2 (Wₕ : Set W)) (half_pos hε))
  have hm : (z.1, v, w) ∈ symmetryTrial V Wₕ := mem_symmetryTrial.mpr ⟨hv, hw⟩
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right (dist_nonneg.trans (le_max_left _ _))]
  exact (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)).trans
    (by linarith only [hdv, hdw])

namespace SymmetryQuadraticData

variable (d : SymmetryQuadraticData (U := U) (W := W))

/-- Restrict all three normalized rows to their Galerkin test spaces. -/
def IsGalerkinAmplitude (l : Dual[W]) (f : Dual[U]) (V : Submodule ℝ U)
    (Wₕ : Submodule ℝ W) (s : ℝ) (z : T) : Prop :=
  l z.2.2 = 1 ∧
    (∀ v : V, (d.evenEquation z.1 z.2.1 + s ^ 2 • d.oddQuadratic z.2.2 z.2.2) v = f v) ∧
    ∀ w : Wₕ, d.oddJacobian z.1 z.2.1 z.2.2 w = 0

set_option synthInstance.maxHeartbeats 130000 in
-- Synthesize the continuous bilinear forms on the augmented product space.
/-- Testing the augmented quadratic is equivalent to the three restricted rows. -/
theorem isGalerkinAmplitude_iff (l : Dual[W]) (f : Dual[U]) (V : Submodule ℝ U)
    (Wₕ : Submodule ℝ W) (s : ℝ) (z : T) :
    d.IsGalerkinAmplitude l f V Wₕ s z ↔
      ∀ t : symmetryTrial V Wₕ,
        (d.linear l z + (d.quadratic + s ^ 2 • d.correction) z z) t =
          symmetryLoad (W := W) 1 f 0 t := by
  constructor
  · rintro ⟨hn, he, ho⟩ t
    obtain ⟨hp, hm⟩ := mem_symmetryTrial.mp t.property
    rw [d.equation_rows, symmetryLoad_apply, symmetryLoad_apply, hn,
      he ⟨t.val.2.1, hp⟩, ho ⟨t.val.2.2, hm⟩, zero_apply]
  · intro h
    have h₁ := h ⟨(1, 0, 0), mem_symmetryTrial.mpr ⟨V.zero_mem, Wₕ.zero_mem⟩⟩
    refine ⟨?_, fun v => ?_, fun w => ?_⟩
    · simpa only [d.equation_rows, symmetryLoad_apply, mul_one, map_zero, add_zero] using h₁
    · have h₂ := h ⟨(0, v.val, 0), mem_symmetryTrial.mpr ⟨v.property, Wₕ.zero_mem⟩⟩
      simpa only [d.equation_rows, symmetryLoad_apply, mul_zero, map_zero, zero_add, add_zero]
        using h₂
    · have h₃ := h ⟨(0, 0, w.val), mem_symmetryTrial.mpr ⟨V.zero_mem, w.property⟩⟩
      simpa only [d.equation_rows, symmetryLoad_apply, mul_zero, map_zero, zero_add,
        add_zero, zero_apply] using h₃

variable [CompleteSpace U] [CompleteSpace W]

set_option synthInstance.maxHeartbeats 130000 in
-- Synthesize the continuous bilinear forms on the augmented product space.
/-- Uniform stability on the even-state/odd-null Galerkin spaces yields
quasi-optimal approximation of the normalized bifurcation point and an
amplitude branch on each sufficiently fine space. -/
theorem exists_galerkinAmplitudeBranch (l : Dual[W]) (f : Dual[U]) (z₀ : T)
    (hz₀ : d.residual l f 0 z₀ = 0) (h : d.IsSimpleAt l z₀)
    (V : ℕ → Submodule ℝ U) (Wₕ : ℕ → Submodule ℝ W)
    [∀ n, FiniteDimensional ℝ (V n)] [∀ n, FiniteDimensional ℝ (Wₕ n)]
    (hV : ∀ x, Tendsto (fun n => Metric.infDist x (V n : Set U)) atTop (𝓝 0))
    (hW : ∀ k, Tendsto (fun n => Metric.infDist k (Wₕ n : Set W)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ z : symmetryTrial (V n) (Wₕ n), γ * ‖z‖ ≤ ‖
      ((d.jacobian l z₀).bilinearComp (symmetryTrial (V n) (Wₕ n)).subtypeL
        (symmetryTrial (V n) (Wₕ n)).subtypeL) z‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ z : symmetryTrial (V n) (Wₕ n),
      d.IsGalerkinAmplitude l f (V n) (Wₕ n) 0 z ∧
      ‖(z : T) - z₀‖ ≤ C * (Metric.infDist z₀.2.1 (V n : Set U) +
        Metric.infDist z₀.2.2 (Wₕ n : Set W)) ∧
      ‖(z : T) - z₀‖ ≤ r ∧
      (∀ w : symmetryTrial (V n) (Wₕ n), ‖(w : T) - z₀‖ ≤ r →
        d.IsGalerkinAmplitude l f (V n) (Wₕ n) 0 w → w = z) ∧
      ∃ ψ : ℝ → symmetryTrial (V n) (Wₕ n), ψ 0 = z ∧ ContDiffAt ℝ 1 ψ 0 ∧
        (∀ s, ψ (-s) = ψ s) ∧
        ∀ᶠ s in 𝓝 0, d.IsGalerkinAmplitude l f (V n) (Wₕ n) s (ψ s) := by
  have hres : d.linear l z₀ + d.quadratic z₀ z₀ = symmetryLoad 1 f 0 := by
    simpa only [residual, zero_pow (by decide : (2 : ℕ) ≠ 0), add_apply, smul_apply, zero_smul,
      add_zero, sub_eq_zero]
      using hz₀
  have hd (z : T) : Tendsto (fun n => Metric.infDist z
      (symmetryTrial (V n) (Wₕ n) : Set T)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => symmetryTrial_infDist_le (V n) (Wₕ n) z)
      (by simpa only [add_zero] using (hV z.2.1).add (hW z.2.2))
  obtain ⟨C, hC, r, hr, hn⟩ := existsUnique_quadraticGalerkin_regularRoot
    (d.linear l) d.quadratic (symmetryLoad 1 f 0) z₀ hres (d.jacobian_isInvertible l z₀ h)
    (fun n => symmetryTrial (V n) (Wₕ n)) hd hγ hstab
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [hn] with n hn
  obtain ⟨z, hz, he, hclose, hunique, hinj⟩ := hn
  have hzero (w t : T) :
      (d.linear l w + (d.quadratic + (0 : ℝ) ^ 2 • d.correction) w w) t =
        d.linear l w t + d.quadratic w w t := by simp
  refine ⟨z, (d.isGalerkinAmplitude_iff l f _ _ 0 z).mpr (fun t => (hzero z t).trans (hz t)),
    he.trans (mul_le_mul_of_nonneg_left (symmetryTrial_infDist_le _ _ z₀) hC.le), hclose, ?_, ?_⟩
  · intro w hw hws
    exact hunique w hw fun t => (hzero w t).symm.trans
      ((d.isGalerkinAmplitude_iff l f _ _ 0 w).mp hws t)
  · obtain ⟨ψ, hψ, hs, hsym, hq⟩ := exists_quadraticGalerkin_amplitude_branch
      (d.linear l) d.quadratic d.correction (symmetryLoad 1 f 0) _ z hz hinj
    exact ⟨ψ, hψ, hs, hsym,
      hq.mono fun s heq => (d.isGalerkinAmplitude_iff l f _ _ s (ψ s)).mpr heq⟩

end SymmetryQuadraticData

end
end NonlinearGalerkin
