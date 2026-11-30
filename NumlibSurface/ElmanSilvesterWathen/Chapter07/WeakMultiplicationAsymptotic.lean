/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationSpectral

/-!
# Elman, Silvester and Wathen, Chapter 7: Stationary convergence from the physical weak multiplication limit

This module accompanies Chapter 7 of [elman2014finite]. A real mesh-scaled pencil equation is
equivalent to all its nodal test pairings.
-/

open Asymptotics Filter Matrix TopologicalSpace
open scoped Matrix Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01

local notation "X[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "," Ω "]" => SobolevEuclidean n 1 2 Ω

/-- A real mesh-scaled pencil equation is equivalent to all its nodal test pairings. -/
theorem mem_pencilSpectrum_iff_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (h μ : ℝ) :
    μ ∈ pencilSpectrum A (h ^ 2 • B) ↔
      ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ y, (A *ᵥ x) ⬝ᵥ y = μ * (h ^ 2 * ((B *ᵥ x) ⬝ᵥ y)) := by
  rw [mem_pencilSpectrum_iff_exists]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, fun y => ?_⟩
    simpa only [smul_mulVec, smul_dotProduct, smul_eq_mul] using congrArg (fun v => v ⬝ᵥ y) he
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, funext fun i => ?_⟩
    simpa only [dotProduct_single_one, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using he (Pi.single i 1)

set_option maxHeartbeats 1900000 in
-- Combine the Galerkin pencil limit with the spectral identity of the chosen splitting.
/-- **Remark 7.10** of [elman2014finite]. On any conforming domain and mesh
family with compact volume embedding, a continuous coercive form, and
weak multiplication, the stationary radius has the expansion in (7.30)
whenever the principal eigenvalue is simple with nonzero left–right pairing
and the splitting has a positive real spectral radius below one. -/
theorem remark_7_10 {n : ℕ} {ind : ℕ → Type*} [∀ j, Fintype (ind j)]
    [∀ j, DecidableEq (ind j)] {Ω : Opens X[n]} {V : Submodule ℝ H[n,Ω]} [CompleteSpace V]
    {h : ℕ → ℝ} {F : ∀ j, Matrix (ind j) (ind j) ℝ}
    (s : ∀ j, Stationary.Splitting (F j)) {r : X[n] → ℝ}
    (ht : Tendsto h atTop (𝓝 0)) (hpos : ∀ᶠ j in atTop, h j ≠ 0)
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] V) (hU : ∀ j, Function.Injective (U j))
    (hw : IsWeakMultiplication Ω h (fun j => (s j).n) (fun j => V.subtype.comp (U j)) r)
    (a : SesqForm ℝ V) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hJ : IsCompactOperator (poissonVolumeValue : H[n,Ω] →L[ℝ] poissonL2 Ω))
    (hDense : ∀ (u : V) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ)
    (hAssembly : ∀ j (x y : ind j → ℝ), a (U j x) (U j y) = (F j *ᵥ x) ⬝ᵥ y)
    {μ₀ : ℝ} {u₀ w₀ : V}
    (hu : ∀ v : V, a u₀ v = μ₀ * weakMultiplicationPairing Ω r u₀.val v.val)
    (hmin : IsLeast {m : ℝ | 0 < m ∧ ∃ u : V, u ≠ 0 ∧
      ∀ v : V, a u v = m * weakMultiplicationPairing Ω r u.val v.val} μ₀)
    (hsimple : ∀ u : V, (∀ v : V, a u v = μ₀ * weakMultiplicationPairing Ω r u.val v.val) →
      ∃ k : ℝ, u = k • u₀)
    (hleft : ∀ u : V, a u w₀ = μ₀ * weakMultiplicationPairing Ω r u.val w₀.val)
    (hpair : weakMultiplicationPairing Ω r u₀.val w₀.val ≠ 0)
    (hmax : ∀ᶠ j in atTop,
      let T := (s j).iterationOperator
      let ρ := T.complexSpectralRadius.toReal
      0 < ρ ∧ ρ < 1 ∧ ρ ∈ spectrum ℝ T) :
    (fun j => (s j).iterationOperator.complexSpectralRadius.toReal - (1 - μ₀ * h j ^ 2))
      =o[atTop] fun j => h j ^ 2 := by
  obtain ⟨μ, hμ, hdisc⟩ :=
    theorem_7_8 U hU hw a hc ha hJ hDense hu hmin hsimple hleft hpair
  refine theorem_7_5_leastPositive s hmin.1.1 ht hpos hμ ?_ hmax
  filter_upwards [hdisc] with j hj
  simpa only [mem_pencilSpectrum_iff_dotProduct, ← hAssembly] using hj

end ElmanSilvesterWathen.Chapter07
