/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticSymmetryBreaking

/-!
# Local asymmetric branches of desingularized quadratic equations

The solution of the desingularized system is a smooth function of the
square of the odd amplitude. The construction applies to the continuous
and finite-dimensional problems with the same normalization.
-/

open Filter
open scoped Topology ContDiff

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

private theorem implicit_branch {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Z] [CompleteSpace Y]
    (F : ℝ × Z → Y) {r : ℝ} {z : Z} {J : Z →L[ℝ] Y} (hC : ContDiffAt ℝ 1 F (r, z))
    (hJ : HasFDerivAt (fun x => F (r, x)) J z) (hi : J.IsInvertible) :
    ∃ ψ : ℝ → Z, ψ r = z ∧ ContDiffAt ℝ 1 ψ r ∧
      (∀ᶠ s in 𝓝 r, F (s, ψ s) = F (r, z)) ∧
      ∀ᶠ q : ℝ × Z in 𝓝 (r, z), F q = F (r, z) ↔ ψ q.1 = q.2 := by
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let j := ContinuousLinearMap.inr ℝ ℝ Z
  have hh : HasFDerivAt (fun x => F (r, x)) ((fderiv ℝ F (r, z)).comp j) z :=
    (hC.differentiableAt hn).hasFDerivAt.comp z (hasFDerivAt_prodMk_right r z)
  have hj : ((fderiv ℝ F (r, z)).comp j).IsInvertible := by rwa [hh.unique hJ]
  exact ⟨hC.implicitFunction hn hj, hC.implicitFunction_apply_self hn hj,
    hC.contDiffAt_implicitFunction hn hj, hC.eventually_apply_implicitFunction hn hj,
    hC.eventually_apply_eq_iff_implicitFunction hn hj⟩

private theorem hasFDerivAt_diagonal {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (N : Z →L[ℝ] Z →L[ℝ] Y) (z : Z) :
    HasFDerivAt (fun x => N x x) (N z + N.flip z) z := by
  have heq : N.precompR Z z (ContinuousLinearMap.id ℝ Z) +
      N.precompL Z (ContinuousLinearMap.id ℝ Z) z = N z + N.flip z := by
    ext x
    rfl
  simpa only [id_eq, heq] using N.hasFDerivAt_of_bilinear
    (hasFDerivAt_id z) (hasFDerivAt_id z)

/-- A regular zero of an affine-quadratic equation extends to an even local
branch when the quadratic perturbation is multiplied by the square of the amplitude. -/
theorem exists_quadratic_amplitude_branch {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : Z →L[ℝ] Y) (N P : Z →L[ℝ] Z →L[ℝ] Y) (f : Y) (z : Z)
    (hz : A z + N z z = f) (hJ : (A + (N z + N.flip z)).IsInvertible) :
    ∃ ψ : ℝ → Z, ψ 0 = z ∧ ContDiffAt ℝ 1 ψ 0 ∧ (∀ s, ψ (-s) = ψ s) ∧
      ∀ᶠ s in 𝓝 0, A (ψ s) + (N + s ^ 2 • P) (ψ s) (ψ s) = f := by
  let F (p : ℝ × Z) := A p.2 + N p.2 p.2 + p.1 • P p.2 p.2
  have hC : ContDiff ℝ 1 F :=
    ((A.contDiff.comp contDiff_snd).add
      ((N.contDiff.comp contDiff_snd).clm_apply contDiff_snd)).add
      (contDiff_fst.smul ((P.contDiff.comp contDiff_snd).clm_apply contDiff_snd))
  have hD : HasFDerivAt (fun x => F (0, x)) (A + (N z + N.flip z)) z := by
    change HasFDerivAt (fun x => A x + N x x + (0 : ℝ) • P x x) _ _
    simp only [zero_smul, add_zero]
    exact A.hasFDerivAt.add (hasFDerivAt_diagonal N z)
  obtain ⟨ψ, hψ, hsm, heq, _⟩ := implicit_branch F hC.contDiffAt hD hJ
  let square (s : ℝ) := s ^ 2
  have hp : ContDiffAt ℝ 1 square 0 := (contDiff_id.pow 2).contDiffAt
  have hzero : square 0 = 0 := zero_pow (by decide)
  have hs : Tendsto square (𝓝 0) (𝓝 0) := by
    have ht : Tendsto square (𝓝 0) (𝓝 (square 0)) := hp.continuousAt
    rwa [hzero] at ht
  refine ⟨ψ ∘ square, ?_, ?_, fun s => congrArg ψ (neg_sq s), ?_⟩
  · exact (congrArg ψ hzero).trans hψ
  · exact ContDiffAt.comp (f := square) (g := ψ) 0 (hzero.symm ▸ hsm) hp
  · filter_upwards [hs.eventually heq] with s he
    simpa only [F, square, Function.comp_apply, add_apply, smul_apply, zero_smul, add_zero, hz,
      add_assoc] using he

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

namespace SymmetryQuadraticData

local notation "T" => SymmetryState U W
variable (d : SymmetryQuadraticData (U := U) (W := W))

omit [CompleteSpace W] in
/-- The restricted even equation has a regular symmetric branch through
the candidate symmetry-breaking point. -/
theorem exists_evenBranch (f : U →L[ℝ] ℝ) (ν : ℝ) (x : U)
    (h : d.evenEquation ν x = f) (hJ : (d.evenJacobian ν x).IsInvertible) :
    ∃ ψ : ℝ → U, ψ ν = x ∧ ContDiffAt ℝ 1 ψ ν ∧
      (∀ᶠ s in 𝓝 ν, d.evenEquation s (ψ s) = f) ∧
      ∀ᶠ q : ℝ × U in 𝓝 (ν, x), d.evenEquation q.1 q.2 = f ↔ ψ q.1 = q.2 := by
  let F (p : ℝ × U) := d.evenEquation p.1 p.2
  have hC : ContDiff ℝ 1 F :=
    ((d.evenLinear.contDiff.comp contDiff_snd).add
      (contDiff_fst.smul (d.evenParameter.contDiff.comp contDiff_snd))).add
      ((d.evenQuadratic.contDiff.comp contDiff_snd).clm_apply contDiff_snd)
  have hd : HasFDerivAt (fun y => F (ν, y)) (d.evenJacobian ν x) x :=
    ((d.evenLinear.hasFDerivAt.add (d.evenParameter.hasFDerivAt.const_smul ν)).add
      (hasFDerivAt_diagonal d.evenQuadratic x))
  simpa only [F, h] using implicit_branch F hC.contDiffAt hd hJ

set_option synthInstance.maxHeartbeats 100000 in
-- Synthesize the iterated spaces of continuous bilinear forms.
/-- Transversality gives a normalized local asymmetric branch, parameterized
by its signed odd amplitude. Testing the full equation uses parity reduction. -/
theorem exists_amplitudeBranch (l : W →L[ℝ] ℝ) (f : U →L[ℝ] ℝ) (z : T)
    (hz : d.residual l f 0 z = 0) (h : d.IsSimpleAt l z) :
    ∃ ψ : ℝ → T, ψ 0 = z ∧ ContDiffAt ℝ 1 ψ 0 ∧ (∀ s, ψ (-s) = ψ s) ∧
      ∀ᶠ s in 𝓝 0, d.residual l f s (ψ s) = 0 := by
  have hr : d.linear l z + d.quadratic z z = symmetryLoad 1 f 0 := by
    simpa only [residual, zero_pow (by decide : (2 : ℕ) ≠ 0), add_apply, smul_apply, zero_smul,
      add_zero, sub_eq_zero]
      using hz
  obtain ⟨ψ, hψ, hs, hsym, hres⟩ := exists_quadratic_amplitude_branch
    (d.linear l) d.quadratic d.correction (symmetryLoad 1 f 0) z hr (d.jacobian_isInvertible l z h)
  exact ⟨ψ, hψ, hs, hsym, hres.mono fun s he => sub_eq_zero.mpr he⟩

end SymmetryQuadraticData

end
end NonlinearGalerkin
