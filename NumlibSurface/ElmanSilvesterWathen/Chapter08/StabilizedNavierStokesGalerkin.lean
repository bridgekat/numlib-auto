/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import Numlib.Variational.StabilizedGalerkin

/-! # Normalized stabilized Navier–Stokes approximation -/

open Filter MeasureTheory TopologicalSpace Module
open scoped Topology ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03
open scoped Chapter08

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d))
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" X "]" => X →L[ℝ] ℝ

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
-- The ambient and discrete mixed products carry different dependent subspace norms.
/-- At a fixed nonsingular weak solution, a sequence of uniformly stable
mixed Navier–Stokes discretizations with a consistent stabilization on a
dense approximating subspace has locally unique nearby solutions. -/
theorem navierStokes_stabilizedGalerkin_abstract
    (E : NavierStokesL4Embedding Ω)
    {X : Submodule ℝ U} {Q : Submodule ℝ P} [CompleteSpace X] [CompleteSpace Q]
    {σ : Measure (FlowSpace d)} {traceD : U →L[ℝ] StokesBoundaryValues σ}
    {g : StokesBoundaryValues σ} (hX : X ≤ homogeneousVelocitySpace Ω traceD)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν) (lift : U) (x₀ : Pair X Q)
    (hexact : IsWeakNavierStokesForLoad Ω E traceD g ν ℓ
      (lift + (x₀.fst : U)) (ν • (x₀.snd : P)))
    (hE : IsCompactOperator E.toL4)
    (hStokes : (stokesDiscreteMixedForm Ω X Q).IsInvertible)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (lift + x₀.fst)).IsInvertible)
    (Y : ℕ → Type*) [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, FiniteDimensional ℝ (Y n)] (i : ∀ n, Y n →ₗᵢ[ℝ] Pair X Q)
    (W : ℕ → Submodule ℝ (Pair X Q)) (hWV : ∀ n, W n ≤ (i n).toLinearMap.range)
    (hW : ∀ x, Tendsto (fun n => Metric.infDist x (W n : Set (Pair X Q))) atTop (𝓝 0))
    (C : ℕ → Pair X Q →L[ℝ] Dual[Pair X Q])
    (hC : ∀ n (w : W n), C n w = 0)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n (y : Y n), γ * ‖y‖ ≤
      ‖((stokesDiscreteMixedForm Ω X Q - C n).bilinearComp
        (i n).toContinuousLinearMap (i n).toContinuousLinearMap) y‖) :
    ∃ K > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ y : Y n,
      let A := stokesDiscreteMixedForm Ω X Q
      let D := scaledMixedLiftForm Ω E X Q ν lift
      let N := scaledMixedConvection Ω E X Q ν
      let f := scaledMixedLoad Ω E X Q ν lift ℓ
      let row := fun (y z : Y n) =>
        A (i n y) (i n z) - C n (i n y) (i n z) +
          (D (i n y) (i n z) + N (i n y) (i n y) (i n z)) = f (i n z)
      (∀ z, row y z) ∧
      ‖i n y - x₀‖ ≤ K * Metric.infDist x₀ (W n : Set (Pair X Q)) ∧
      ‖i n y - x₀‖ ≤ r ∧
      ∀ z : Y n, ‖i n z - x₀‖ ≤ r → (∀ t, row z t) → z = y := by
  let A := stokesDiscreteMixedForm Ω X Q
  let D := scaledMixedLiftForm Ω E X Q ν lift
  let N := scaledMixedConvection Ω E X Q ν
  let f := scaledMixedLoad Ω E X Q ν lift ℓ
  obtain ⟨S, hS⟩ := hStokes
  have hAS : (S : Pair X Q →L[ℝ] Dual[Pair X Q]) = A := hS
  have hroot : S x₀ + (D x₀ + N x₀ x₀) = f := by
    have hA : A x₀ + (D x₀ + N x₀ x₀) = f := by
      ext v
      change A x₀ v + (D x₀ v + N x₀ x₀ v) = f v
      apply (scaledNavierStokesMixed_iff Ω E X Q ν hν.ne' lift ℓ x₀).mpr _ v
      apply IsDiscreteNavierStokes.of_weak Ω E hX
      simpa only [Submodule.coe_smul] using hexact
    exact (congrArg (fun J : Pair X Q →L[ℝ] Dual[Pair X Q] =>
      J x₀ + (D x₀ + N x₀ x₀)) hAS).trans hA
  have hD : scaledMixedLiftForm Ω E X Q ν (lift + x₀.fst) = D + (N x₀ + N.flip x₀) :=
    scaledMixedLiftForm_add Ω E X Q ν lift x₀
  have hK : IsCompactOperator (D + (N x₀ + N.flip x₀)) :=
    (congrArg (fun L : Pair X Q →L[ℝ] Dual[Pair X Q] => IsCompactOperator L) hD).mp
      (scaledMixedLiftForm_compact Ω E X Q ν _ hE)
  have hJ : ((S : Pair X Q →L[ℝ] Dual[Pair X Q]) + (D + (N x₀ + N.flip x₀))).IsInvertible :=
    ((congrArg₂ (· + ·) hS hD.symm).symm ▸ hNewton)
  have hBS (n : ℕ) (y : Y n) :
      γ * ‖y‖ ≤ ‖(((S : Pair X Q →L[ℝ] Dual[Pair X Q]) - C n).bilinearComp
        (i n).toContinuousLinearMap (i n).toContinuousLinearMap) y‖ :=
    (congrArg (fun J : Pair X Q →L[ℝ] Dual[Pair X Q] =>
      γ * ‖y‖ ≤ ‖((J - C n).bilinearComp
        (i n).toContinuousLinearMap (i n).toContinuousLinearMap) y‖) hAS).mpr (hB n y)
  obtain ⟨K, hK', r, hr, hsol⟩ := NonlinearGalerkin.existsUnique_stabilized_quadraticGalerkin_isometric
    S N D hroot hK hJ Y i W hWV hW C hC hγ hBS
  refine ⟨K, hK', r, hr, ?_⟩
  filter_upwards [hsol] with n hn
  obtain ⟨z, hz, herr, hball, hloc, -⟩ := hn
  have hRow (w t : Y n) :
      S (i n w) (i n t) - C n (i n w) (i n t) +
        (D (i n w) (i n t) + N (i n w) (i n w) (i n t)) =
      A (i n w) (i n t) - C n (i n w) (i n t) +
        (D (i n w) (i n t) + N (i n w) (i n w) (i n t)) := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun hAS (i n w)) (i n t)
    exact congrArg (fun s : ℝ => s - C n (i n w) (i n t) +
      (D (i n w) (i n t) + N (i n w) (i n w) (i n t))) h
  refine ⟨z, fun t => (hRow z t).symm.trans (hz t), herr, hball, ?_⟩
  intro w hw hweak
  exact hloc w hw (fun t => (hRow w t).trans (hweak t))

end ElmanSilvesterWathen.Chapter08
