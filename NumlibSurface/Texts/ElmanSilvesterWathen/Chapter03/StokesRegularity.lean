/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Elman, Silvester and Wathen, Chapter 3: Stokes regularity for volume forces

The solution is measured in the velocity $H^2$ norm and pressure $H^1$ norm. The pressure is in the
gauge of the weak problem. This material accompanies Chapter 3 of [elman2014finite].
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

/-- **Definition 3.5** of [elman2014finite]. The homogeneous mixed
Stokes problem is $H^2$ regular if every square-integrable volume force
has a common $H^2$ velocity and $H^1$ pressure bound.
The velocity space imposes the homogeneous essential trace and the
pressure space fixes the gauge. -/
def definition_3_5 {n : ℕ} (Ω : Opens (FlowSpace n))
    (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω)) : Prop :=
  ∃ C > 0, ∀ f : WithLp 2 (Fin n → StokesPressure Ω),
    ∃ u : WithLp 2 (Fin n → SobolevEuclidean n 2 2 Ω), ∃ p : SobolevEuclidean n 1 2 Ω,
      let u₁ := stokesVelocityOfH2 Ω u.ofLp
      let p₀ := weakDeriv p 0
      u₁ ∈ X ∧ p₀ ∈ Q ∧
      (∀ (v : X) (q : Q), stokesMixedForms Ω (u₁, p₀) (v, q) =
        ∑ i : Fin n, Elliptic.load Ω (f i) ((v : StokesVelocity Ω) i)) ∧
      ‖u‖ + ‖p‖ ≤ C * ‖f‖

end ElmanSilvesterWathen.Chapter03
