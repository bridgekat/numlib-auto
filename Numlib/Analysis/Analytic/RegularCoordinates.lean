/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Numlib.Analysis.Analytic.RegularLineFamily

/-!
# Finite-dimensional analytic coordinates with a prescribed vertical line
-/

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A prescribed nonzero direction is the vertical coordinate of a
continuous linear chart with one fewer horizontal dimension. -/
theorem exists_euclidean_chart_with_vertical {v : E} (hv : v ≠ 0) :
    ∃ e : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) × ℝ) ≃L[ℝ] E,
      ∀ t : ℝ, e (0, t) = t • v := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let K := l.ker
  let L : (K × ℝ) →ₗ[ℝ] E :=
    K.subtype.comp (LinearMap.fst ℝ K ℝ) + (LinearMap.snd ℝ K ℝ).smulRight v
  have hL (p : K × ℝ) : L p = (p.1 : E) + p.2 • v := rfl
  have hcomp (p : K × ℝ) : l (L p) = p.2 := by
    have hker : l (p.1 : E) = 0 := p.1.2
    rw [hL, map_add, hker, map_smul, hl, smul_eq_mul, mul_one, zero_add]
  have hLinj : Function.Injective L := by
    intro p q h
    have hs : p.2 = q.2 := by simpa only [hcomp] using congrArg l h
    have hf : p.1 = q.1 := Subtype.ext (by rwa [hL, hL, hs, add_right_cancel_iff] at h)
    exact Prod.ext hf hs
  have hLsurj : Function.Surjective L := by
    intro x
    have hx : x - (l x) • v ∈ K := by
      change l (x - (l x) • v) = 0
      rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self]
    exact ⟨(⟨x - (l x) • v, hx⟩, l x), by simp [hL]⟩
  have hlrange : l.range = ⊤ := LinearMap.range_eq_top.mpr fun t =>
    ⟨t • v, by rw [map_smul, hl, smul_eq_mul, mul_one]⟩
  have hdim : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have hr := l.finrank_range_add_finrank_ker
    rw [hlrange, finrank_top, Module.finrank_self] at hr
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at hr
    omega
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  let e₀ : H ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq H K (by simpa [H] using hdim.symm)
  let e := ((e₀.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    (LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩)).toContinuousLinearEquiv
  refine ⟨e, fun t => ?_⟩
  change L (e₀ 0, t) = t • v
  simp [hL]

/-- A finite family of nonzero real analytic germs at the same point
has one affine coordinate chart in which every germ has finite vertical order. -/
theorem AnalyticAt.exists_regular_vertical_chart [Nontrivial E] {ι : Type*}
    {f : ι → E → ℝ} {x : E} {s : Finset ι}
    (ha : ∀ i ∈ s, AnalyticAt ℝ (f i) x) (hn : ∀ i ∈ s, ¬ f i =ᶠ[𝓝 x] 0) :
    ∃ e : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) × ℝ) ≃L[ℝ] E,
      ∀ i ∈ s, analyticOrderAt (fun t : ℝ => f i (x + e (0, t))) 0 ≠ ⊤ := by
  obtain ⟨v, hv, hord⟩ := AnalyticAt.exists_line_finite_orders ha hn
  obtain ⟨e, he⟩ := exists_euclidean_chart_with_vertical hv
  exact ⟨e, fun i hi => by simpa only [he] using hord i hi⟩
