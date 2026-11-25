/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.QuadraticFoldDiscrete
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinPhysicalQuadratic
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesConformingNorms

/-!
# Galerkin approximation of a quadratic enclosed Navier–Stokes fold

With viscosity as parameter and physical pressure as a state variable, the
physical weak equations and the normalized null equation are quadratic.
The error in the positive-viscosity parameter transfers to Reynolds number.
-/

open Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 NonlinearGalerkin ContinuousLinearMap
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => T →L[ℝ] ℝ

variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]

local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Y" => Pair X Q
local notation "T" => FoldState Y
local notation "D" => navierStokesPhysicalViscosityForm Ω X Q
local notation "A" => navierStokesPhysicalCoupling Ω X Q
local notation "B" => scaledMixedConvection Ω E X Q 1
local notation "L" => ℝ ∙ stokesConstantPressure Ω

/-- The norm of the physical velocity-gradient and pressure-quotient
error is bounded by the ambient mixed Sobolev error. -/
theorem enclosedNavierStokesFold_physicalError_le (x y : Y) :
    stokesVelocityGradientNorm ((x.fst : U) - (y.fst : U)) +
      ‖(Submodule.Quotient.mk ((x.snd : P) - (y.snd : P)) : P ⧸ L)‖ ≤ ‖x - y‖ := by
  rw [stokes_meanZero_pressure_quotient_norm Ω ((Q).sub_mem x.snd.property y.snd.property),
    WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
  exact add_le_add (stokesVelocityGradientNorm_le _) le_rfl

private theorem inv_sub_inv_le {ν μ : ℝ} (hν : 0 < ν) (hμ : ν / 2 ≤ μ) :
    |μ⁻¹ - ν⁻¹| ≤ (2 / ν ^ 2) * |μ - ν| := by
  have hp : 0 < μ := (half_pos hν).trans_le hμ
  rw [inv_sub_inv hp.ne' hν.ne', abs_div, abs_mul, abs_of_pos hp, abs_of_pos hν, abs_sub_comm ν μ]
  have hh : ν ^ 2 ≤ 2 * (μ * ν) := by
    nlinarith only [mul_le_mul_of_nonneg_right hμ hν.le]
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (mul_pos hp hν) (sq_pos_of_pos hν)).2
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (μ - ν))]

local notation "i[" hu "," hp "]" => stokesConformingPair Ω hu hp
local notation "V[" hu "," hp "]" =>
  LinearMap.range (LinearIsometry.toLinearMap (stokesConformingPair Ω hu hp))

set_option synthInstance.maxHeartbeats 250000 in
-- Work with the two product norms on both the continuous and discrete Sobolev pairs.
set_option maxHeartbeats 25000000 in
-- The proof identifies the two augmented Galerkin rows with physical mixed tests.
/-- **Remark 8.3** of [elman2014finite], quadratic fold case. Under the
geometric simple-fold conditions and a uniform bound on the restrictions
of the augmented derivative, the conforming Galerkin approximations
have a unique nearby normalized augmented solution with nonsingular
linearization. The estimate bounds physical velocity and pressure and
the error in Reynolds number by the state and null-vector best
approximation distances. -/
theorem remark_8_3_enclosed_quadratic_fold
    (Xh : ℕ → Submodule ℝ U) (Qh : ℕ → Submodule ℝ P)
    (hu : ∀ n, Xh n ≤ X) (hp : ∀ n, Qh n ≤ Q)
    [∀ n, FiniteDimensional ℝ (Xh n)] [∀ n, FiniteDimensional ℝ (Qh n)]
    (hdu : ∀ x : X, Tendsto (fun n => Metric.infDist x (Set.range (Submodule.inclusion (hu n))))
      atTop (𝓝 0))
    (hdp : ∀ p : Q, Tendsto (fun n => Metric.infDist p (Set.range (Submodule.inclusion (hp n))))
      atTop (𝓝 0))
    (ℓ : U →L[ℝ] ℝ) (l : Dual[Y]) {ν : ℝ} (hν : 0 < ν) (x k : Y)
    (hroot : IsEnclosedNavierStokesSolution Ω E ν ℓ x.fst x.snd)
    (hfold : IsSimpleQuadraticFold (navierStokesPhysicalStateJacobian Ω E X Q ν x)
      (D x) (B k k + B k k) l k)
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ v : foldTrial (V[hu n, hp n]), γ * ‖v‖ ≤
      ‖((foldJacobian A D B l (ν, x, k)).bilinearComp
        (foldTrial (V[hu n, hp n])).subtypeL (foldTrial (V[hu n, hp n])).subtypeL) v‖) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ n in atTop,
      let V := V[hu n, hp n]
      let i := i[hu n, hp n]
      ∃ z : foldTrial V,
      let zₕ := (z : T)
      0 < zₕ.1 ∧
      (∃ xₕ kₕ : Pair (Xh n) (Qh n),
        i xₕ = zₕ.2.1 ∧ i kₕ = zₕ.2.2 ∧ l (i kₕ) = 1 ∧
        IsEnclosedNavierStokesSolution Ω E zₕ.1 ℓ xₕ.fst xₕ.snd ∧
        navierStokesPhysicalStateJacobian Ω E (Xh n) (Qh n) zₕ.1 xₕ kₕ = 0) ∧
      |zₕ.1⁻¹ - ν⁻¹| +
        (stokesVelocityGradientNorm ((zₕ.2.1.fst : U) - (x.fst : U)) +
          ‖(Submodule.Quotient.mk ((zₕ.2.1.snd : P) - (x.snd : P)) : P ⧸ L)‖) ≤
        C * (Metric.infDist x (V : Set Y) + Metric.infDist k (V : Set Y)) ∧
      ‖zₕ - (ν, x, k)‖ ≤ r ∧
      IsDiscreteSimpleQuadraticFold A D B l V z ∧
      (∀ w : foldTrial (V), ‖(w : T) - (ν, x, k)‖ ≤ r →
        IsGalerkinFold A D B (ℓ.comp (stokesMixedPairVelocity Ω X Q)) l (V) w → w = z) ∧
      ∀ dw : foldTrial (V), (∀ w : foldTrial (V), foldJacobian A D B l z dw w = 0) → dw = 0 := by
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  let : CompleteSpace Q := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker.completeSpace_coe
  let : ∀ n, FiniteDimensional ℝ (Pair (Xh n) (Qh n)) := fun n =>
    (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).symm.toLinearEquiv.finiteDimensional
  let : ∀ n, FiniteDimensional ℝ (V[hu n, hp n]) := fun n =>
    (i[hu n, hp n]).equivRange.toLinearEquiv.finiteDimensional
  have hd (z : Y) : Tendsto (fun n => Metric.infDist z (V[hu n, hp n] : Set Y)) atTop (𝓝 0) := by
    simpa only [stokesConformingPair_infDist, add_zero] using (hdu z.fst).add (hdp z.snd)
  obtain ⟨K, hK, r, hr, hsolve⟩ := existsUnique_quadraticFold_galerkin A D B
    (ℓ.comp (stokesMixedPairVelocity Ω X Q)) l (ν, x, k)
    ((navierStokesPhysicalQuadratic_eq_iff Ω E X Q ℓ ν x).mpr hroot)
    hfold (fun n => V[hu n, hp n]) hd hγ hstab
  have hsmall : ∀ᶠ n in atTop,
      K * (Metric.infDist x (V[hu n, hp n] : Set Y) +
      Metric.infDist k (V[hu n, hp n] : Set Y)) < ν / 2 := by
    have ht := ((hd x).add (hd k)).const_mul K
    rw [add_zero, mul_zero] at ht
    exact ht.eventually_lt_const (half_pos hν)
  let c := 2 / ν ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨(c + 1) * K, mul_pos (by linarith only [hc]) hK, r, hr, ?_⟩
  filter_upwards [hsolve, hsmall] with n hn hsmalln
  obtain ⟨z, hrows, herr, hnear, huniq, hj⟩ := hn
  let zₕ := (z : T)
  have hpar : |zₕ.1 - ν| ≤ ‖zₕ - (ν, x, k)‖ := le_max_left _ _
  have hs : ν / 2 ≤ zₕ.1 := by
    have ht := (neg_le_abs (zₕ.1 - ν)).trans (hpar.trans (herr.trans hsmalln.le))
    linarith only [ht]
  have hfoldₕ := isDiscreteSimpleQuadraticFold_of_injective A D B
    (ℓ.comp (stokesMixedPairVelocity Ω X Q)) l (V[hu n, hp n]) z hrows hj
  refine ⟨z, (half_pos hν).trans_le hs, ?_, ?_, hnear, hfoldₕ, huniq, hj⟩
  · obtain ⟨hmx, hmk⟩ := mem_foldTrial.mp z.property
    obtain ⟨xₕ, hx⟩ := hmx
    obtain ⟨kₕ, hk⟩ := hmk
    change i[hu n, hp n] xₕ = zₕ.2.1 at hx
    change i[hu n, hp n] kₕ = zₕ.2.2 at hk
    refine ⟨xₕ, kₕ, hx, hk, (congrArg l hk).trans hrows.1, ?_, ?_⟩
    · apply (navierStokesPhysicalQuadratic_eq_iff Ω E (Xh n) (Qh n) ℓ zₕ.1 xₕ).mp
      apply ContinuousLinearMap.ext
      intro w
      have hw := hrows.2.1 ((i[hu n, hp n]).equivRange w)
      rw [← hx] at hw
      exact hw
    · apply ContinuousLinearMap.ext
      intro w
      have hw := hrows.2.2 ((i[hu n, hp n]).equivRange w)
      rw [← hx, ← hk] at hw
      exact hw
  · have hx : ‖zₕ.2.1 - x‖ ≤ ‖zₕ - (ν, x, k)‖ :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc
      _ ≤ c * |zₕ.1 - ν| + ‖zₕ.2.1 - x‖ :=
        add_le_add (inv_sub_inv_le hν hs) (enclosedNavierStokesFold_physicalError_le Ω zₕ.2.1 x)
      _ ≤ c * ‖zₕ - (ν, x, k)‖ + ‖zₕ - (ν, x, k)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hpar hc) hx
      _ = (c + 1) * ‖zₕ - (ν, x, k)‖ := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left herr (by linarith only [hc])

end ElmanSilvesterWathen.Chapter08
