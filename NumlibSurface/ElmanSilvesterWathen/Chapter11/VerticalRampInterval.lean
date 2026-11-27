/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Heat.BoundaryRamp
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02

/-! # The scalar interval equation for the vertical wall-temperature ramp -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Elliptic Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section

local notation "V" => FlowSpace 1

private def intervalCoord : V ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem intervalCoord_apply (x : V) : intervalCoord x = x 0 := rfl

/-- The physical vertical interval of height $H$, in one-dimensional
Euclidean coordinates. -/
def verticalCavityRampInterval (H : ℝ) : Opens V :=
  ⟨intervalCoord ⁻¹' Ioo 0 H, isOpen_Ioo.preimage intervalCoord.continuous⟩

local notation "D[" H "]" => verticalCavityRampInterval H

private theorem verticalCavityRampInterval_bounded (H : ℝ) : Bornology.IsBounded (D[H] : Set V) :=
  intervalCoord.antilipschitzWith.isBounded_preimage (Metric.isBounded_Ioo 0 H)

/-- The physical interval boundary consists of its two endpoints. -/
theorem verticalCavityRampInterval_frontier (H : ℝ) (hH : 0 < H) (x : V) :
    x ∈ frontier (D[H] : Set V) ↔ x 0 = 0 ∨ x 0 = H := by
  change x ∈ frontier (intervalCoord.toHomeomorph ⁻¹' Ioo 0 H) ↔ _
  rw [← intervalCoord.toHomeomorph.preimage_frontier, frontier_Ioo hH, mem_preimage]
  change intervalCoord x ∈ ({0, H} : Set ℝ) ↔ _
  simp only [intervalCoord_apply, mem_insert_iff, mem_singleton_iff]

local notation "A[" H "]" => SobolevEuclidean 1 1 2 (D[H])
local notation "A₀[" H "]" => SobolevEuclideanZero 1 1 2 (D[H])
local notation "L[" H "]" => fnL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 1) ℝ)) 1 2 (D[H]) volume
local notation "μ[" H "]" => volume.restrict (D[H] : Set V)

/-- The harmonic unit-temperature-contrast profile on the vertical interval. -/
def verticalRampAffine (H y : ℝ) : ℝ := 1 / 2 - y / H

/-- The shifted harmonic profile with the same endpoint values. -/
def verticalRampShifted (H k y : ℝ) : ℝ :=
  Real.sin (k * (H / 2 - y)) / (2 * Real.sin (k * (H / 2)))

private theorem verticalRampShifted_endpoints {H k : ℝ}
    (hs : Real.sin (k * (H / 2)) ≠ 0) :
    verticalRampShifted H k 0 = 1 / 2 ∧ verticalRampShifted H k H = -(1 / 2) := by
  constructor
  · unfold verticalRampShifted
    rw [sub_zero]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)).2
    ring
  · unfold verticalRampShifted
    rw [show H / 2 - H = -(H / 2) by ring, mul_neg, Real.sin_neg]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)).2
    ring

/-- The physical Laplacian on the interval is the scalar second derivative. -/
theorem verticalRampInterval_laplacian (H : ℝ) (g g₁ g₂ : ℝ → ℝ)
    (h₁ : ∀ y, HasDerivAt g (g₁ y) y) (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y)
    (hReg : ContDiff ℝ 2 (fun x : V => g (x 0))) (x : V) (hx : x ∈ (D[H] : Set V)) :
    Δ (fun y : V => g (y 0)) x = g₂ (x 0) := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfirst : (fun y : V => fderiv ℝ (fun u : V => g (u 0)) y (EuclideanSpace.single 0 1)) =
      fun y => g₁ (y 0) := by
    funext y
    have h := (h₁ (y 0)).comp_hasFDerivAt y p.hasFDerivAt
    change HasFDerivAt (fun u : V => g (u 0)) (g₁ (y 0) • p) y at h
    rw [h.fderiv]
    simp [p]
  have hsecond := (h₂ (x 0)).comp_hasFDerivAt x p.hasFDerivAt
  change HasFDerivAt (fun u : V => g₁ (u 0)) (g₂ (x 0) • p) x at hsecond
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv (D[H]) hReg.contDiffOn hx,
    Fin.sum_univ_one, hfirst, hsecond.fderiv]
  simp [p]

set_option maxHeartbeats 1450000 in
-- Identify the L² function of the Sobolev Laplacian through its smooth representative.
private theorem heatLine_weakProfile (H : ℝ) {f : V → ℝ} (hReg : ContDiff ℝ ∞ f)
    (w : A[H]) (hw : fn w =ᵐ[μ[H]] f) (c : ℝ)
    (hLap : ∀ x ∈ (D[H] : Set V), Δ f x = c * f x) (v : A₀[H]) :
    dirichletForm (D[H]) w v = -(c * ⟪L[H] w, L[H] (v : A[H])⟫_ℝ) := by
  obtain ⟨w₂, hw₂⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff
    (k := 2) (p := 2) (verticalCavityRampInterval_bounded H) hReg
  have hΔ : sobolevLaplacianL (D[H]) w₂ = c • L[H] w := by
    apply Lp.ext
    filter_upwards [poissonLaplacian_ae_eq (hReg.of_le (by simp)).contDiffOn hw₂,
      Lp.coeFn_smul c (L[H] w), hw, ae_restrict_mem (D[H]).isOpen.measurableSet] with x h₁ h₂ h₃ hx
    rw [h₁, h₂, hLap x hx]
    change c * f x = c * fn w x
    rw [h₃]
  rw [dirichletForm_eq_load_neg_sobolevLaplacianL w₂ (hw.trans hw₂.symm) v v.property,
    hΔ, load_apply_inner, inner_neg_left, real_inner_smul_left]
  rfl

set_option maxHeartbeats 4000000 in
-- Use the exact trigonometric shifted profile and its matching endpoint values.
/-- For positive diffusivity and a ramp rate below the first antisymmetric
Dirichlet eigenvalue times diffusivity, the scalar vertical heat equation
has the exponential wall ramp from zero initial data. The trace is the
affine datum times the ramp factor, in the homogeneous Sobolev sense. -/
theorem verticalCavityRampInterval_heat (H : ℝ) (hH : 0 < H) {ε rate : ℝ}
    (hε : 0 < ε) (hrate : 0 < rate) (hfrequency : √(rate / ε) * (H / 2) < Real.pi) :
    ∃ φ χ : A[H], fn φ =ᵐ[μ[H]] (fun x => verticalRampAffine H (x 0)) ∧
      fn χ =ᵐ[μ[H]] (fun x => verticalRampShifted H (√(rate / ε)) (x 0)) ∧
      ∃ g : A₀[H], (g : A[H]) = χ - φ ∧
        ∃ θ : ℝ → A[H], θ 0 = 0 ∧ ContinuousOn (fun t => L[H] (θ t)) (Ici 0) ∧
        ∀ t : ℝ, 0 < t →
          θ t = φ - Real.exp (-rate * t) • χ +
            (Heat.sobolevZeroLift (D[H]) (L[H] (g : A[H])) (ε * t) : A[H]) ∧
          (∃ w : A₀[H], (w : A[H]) = θ t - (1 - Real.exp (-rate * t)) • φ) ∧
          ∃ b, HasDerivAt (fun r => L[H] (θ r)) b t ∧
            ∀ v : A₀[H], ⟪b, L[H] (v : A[H])⟫_ℝ + ε * dirichletForm (D[H]) (θ t) v = 0 := by
  let k := √(rate / ε)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hrate hε)
  have hsin : Real.sin (k * (H / 2)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk (half_pos hH)) hfrequency).ne'
  let f (x : V) := verticalRampAffine H (x 0)
  let q (x : V) := verticalRampShifted H k (x 0)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x : V => 1 / 2 - (EuclideanSpace.proj 0 x) / H)
    fun_prop
  have hq : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ (fun x : V => verticalRampShifted H k (EuclideanSpace.proj 0 x))
    unfold verticalRampShifted
    fun_prop
  obtain ⟨φ, hφ⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff
    (k := 1) (p := 2) (verticalCavityRampInterval_bounded H) hf
  obtain ⟨χ, hχ⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff
    (k := 1) (p := 2) (verticalCavityRampInterval_bounded H) hq
  have hdφ : ∀ y, HasDerivAt (verticalRampAffine H) (-H⁻¹) y := by
    intro y
    convert (hasDerivAt_const y (1 / 2 : ℝ)).sub ((hasDerivAt_id' y).div_const H) using 1
    · rfl
    · simp [one_div]
  have dφ (x : V) (hx : x ∈ (D[H] : Set V)) : Δ f x = 0 :=
    verticalRampInterval_laplacian H _ _ (fun _ => 0) hdφ
      (fun y => hasDerivAt_const y (-H⁻¹)) (hf.of_le (by simp)) x hx
  let a (y : ℝ) := k * (H / 2 - y)
  let s := 2 * Real.sin (k * (H / 2))
  have da (y : ℝ) : HasDerivAt a (-k) y := by
    convert ((hasDerivAt_const y (H / 2)).sub (hasDerivAt_id' y)).const_mul k using 1
    simp
  let q₁ (y : ℝ) := Real.cos (a y) * (-k) / s
  have dq₁ (y : ℝ) : HasDerivAt (verticalRampShifted H k) (q₁ y) y := ((da y).sin).div_const s
  have dq₂ (y : ℝ) : HasDerivAt q₁ (-(k ^ 2) * verticalRampShifted H k y) y := by
    have h := (((da y).cos).mul_const (-k)).div_const s
    convert h using 1
    unfold verticalRampShifted
    dsimp only [a, s]
    ring
  have dχ (x : V) (hx : x ∈ (D[H] : Set V)) : Δ q x = -(k ^ 2) * q x :=
    verticalRampInterval_laplacian H _ q₁ _ dq₁ dq₂ (hq.of_le (by simp)) x hx
  have hzero : χ - φ ∈ A₀[H] := by
    apply SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
      ENNReal.ofNat_ne_top (χ - φ)
      ((SobolevMultiIndex.fn_sub χ φ).trans (hχ.sub hφ))
      ((hq.continuous.sub hf.continuous).continuousOn)
    intro x hx
    obtain ⟨h₀, h₁⟩ := verticalRampShifted_endpoints (H := H) (k := k) hsin
    rcases (verticalCavityRampInterval_frontier H hH x).mp hx with hx | hx
    · simp [q, f, hx, h₀, verticalRampAffine]
    · norm_num [q, f, hx, h₁, verticalRampAffine, hH.ne']
  let g : A₀[H] := ⟨χ - φ, hzero⟩
  refine ⟨φ, χ, hφ, hχ, g, rfl, Heat.exists_exponentialDirichletRamp φ χ g rfl hε rate ?_ ?_⟩
  · intro v
    have hv := heatLine_weakProfile H hf φ hφ 0 (fun x hx => by rw [dφ x hx, zero_mul]) v
    simpa only [zero_mul, neg_zero] using hv
  · intro v
    rw [heatLine_weakProfile H hq χ hχ (-(k ^ 2)) dχ v, neg_mul, neg_neg]
    have hk_sq : k ^ 2 = rate / ε := Real.sq_sqrt (div_nonneg hrate.le hε.le)
    rw [← mul_assoc, hk_sq, mul_div_cancel₀ _ hε.ne']

end

end ElmanSilvesterWathen.Chapter11
