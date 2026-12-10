/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02

/-!
# Elman, Silvester and Wathen, Chapter 8: Higher-order regularity of a steady solution branch

Definition 8.4 of [elman2014finite] uses continuous velocity and pressure representatives in the
higher-order Sobolev spaces on the parameter set. The lower-order inclusions preserve the original
weak fields and pressure normalization.
-/

open MeasureTheory TopologicalSpace SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "H[" k "]" => SobolevEuclidean d k 2 Ω
local notation "Vel[" k "]" => WithLp 2 (Fin d → H[k])
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The componentwise Sobolev inclusion for velocity fields of order at least one. -/
noncomputable def navierStokesVelocityToH1 {k : ℕ} (hk : 1 ≤ k) :
    Vel[k] →L[ℝ] StokesVelocity Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (toLowerOrderL ℝ basis 2 Ω volume hk).comp
      (PiLp.proj 2 (fun _ : Fin d => H[k]) i))

/-- **Definition 8.4** of [elman2014finite]. A branch is $H^k$ regular if
the velocity and pressure have continuous representatives in $H^k$ and
$H^{k-1}$ on the parameter set. Their images in the original solution
spaces agree with the branch and its pressure normalization. -/
def IsNavierStokesHkRegular (k : ℕ) (Q : Submodule ℝ (StokesPressure Ω)) (I : Set ℝ)
    (u : ℝ → StokesVelocity Ω) (p : ℝ → StokesPressure Ω) : Prop :=
  ∃ hk : 1 ≤ k, ∃ (U : ℝ → Vel[k]) (P : ℝ → H[k - 1]),
    ContinuousOn (fun R => (U R, P R)) I ∧ ∀ R ∈ I,
      navierStokesVelocityToH1 Ω hk (U R) = u R ∧ weakDeriv (P R) 0 = p R ∧ p R ∈ Q

/-- A regular branch is continuous in the original weak velocity and pressure spaces. -/
theorem IsNavierStokesHkRegular.continuousOn {k : ℕ} {Q : Submodule ℝ (StokesPressure Ω)}
    {I : Set ℝ} {u : ℝ → StokesVelocity Ω} {p : ℝ → StokesPressure Ω}
    (h : IsNavierStokesHkRegular Ω k Q I u p) :
    ContinuousOn (fun R => (u R, p R)) I := by
  obtain ⟨hk, U, P, hC, heq⟩ := h
  let pressure := weakDerivL ℝ basis (k - 1) 2 Ω volume (0 : MultiIndexLE (Fin d) (k - 1))
  have hU := (navierStokesVelocityToH1 Ω hk).continuous.comp_continuousOn hC.fst
  have hP := pressure.continuous.comp_continuousOn hC.snd
  exact (hU.prodMk hP).congr fun R hR => Prod.ext (heq R hR).1.symm (heq R hR).2.1.symm

end ElmanSilvesterWathen.Chapter08
