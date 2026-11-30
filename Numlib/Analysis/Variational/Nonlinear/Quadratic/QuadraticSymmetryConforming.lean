/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticAmplitudeUniform
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticInvolution

/-!
# Uniform signed-amplitude approximation in an invariant trial family
-/

open Filter
open scoped Topology

noncomputable section

namespace NonlinearGalerkin

open ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Dual" => X →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual
local notation "Even[" S "]" => involutionEven S
local notation "Odd[" S "]" => involutionOdd S
local notation "State[" S "]" => SymmetryState (Even[S]) (Odd[S])
local notation "Plus[" S "," V "]" => Submodule.comap (Submodule.subtype (Even[S])) V
local notation "Minus[" S "," V "]" => Submodule.comap (Submodule.subtype (Odd[S])) V

/-- The viscosity is free, and the even state and odd null vector lie
in the respective parity subspaces of the same conforming trial space. -/
def involutionAmplitudeTrial (S : X →L[ℝ] X) (V : Submodule ℝ X) :
    Submodule ℝ (State[S]) :=
  symmetryTrial (Plus[S,V]) (Minus[S,V])

/-- The scalar parameter remains unrestricted in the amplitude trial space. -/
theorem mem_involutionAmplitudeTrial {S : X →L[ℝ] X} {V : Submodule ℝ X} {z : State[S]} :
    z ∈ involutionAmplitudeTrial S V ↔ (z.2.1 : X) ∈ V ∧ (z.2.2 : X) ∈ V :=
  mem_symmetryTrial

private theorem finiteDimensional_comap_subtype {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (V W : Submodule ℝ Z) [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (V.comap W.subtype) := by
  let i : V.comap W.subtype →ₗ[ℝ] V :=
    (W.subtype.comp (V.comap W.subtype).subtype).codRestrict V (fun z => z.property)
  apply FiniteDimensional.of_injective i
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun v : V => (v : Z)) h))

local notation "Data[" S "," A "," D "," B "]" => involutionQuadraticData S A D B

private theorem amplitudeParameter_near
    {S : X →L[ℝ] X} {ν K r : ℝ} {x y z : State[S]}
    (hν : 0 < ν) (hK : 0 < K) (hz : z.1 = ν) (hr : r = ν / (8 * (K + 1)))
    (hx : ‖x - z‖ ≤ r) (hy : ‖y - x‖ ≤ K * (3 * r)) :
    ν / 2 ≤ x.1 ∧ ν / 2 ≤ y.1 := by
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  have hscale : 8 * (K + 1) * r = ν := by
    rw [hr, mul_div_cancel₀ _ (by positivity : 8 * (K + 1) ≠ 0)]
  have hb : r + K * (3 * r) ≤ ν / 2 := by
    nlinarith only [hscale, hr₀, mul_nonneg hK.le hr₀]
  have hx₁ : |x.1 - z.1| ≤ ‖x - z‖ := le_max_left _ _
  have hy₁ : |y.1 - x.1| ≤ ‖y - x‖ := le_max_left _ _
  have hx₂ := (neg_le_abs (x.1 - z.1)).trans (hx₁.trans hx)
  have hy₂ := (neg_le_abs (y.1 - x.1)).trans (hy₁.trans hy)
  constructor <;> linarith only [hx₂, hy₂, hb, mul_nonneg hK.le (by positivity : 0 ≤ 3 * r), hz]

private theorem amplitudeDist_le_center {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : Submodule ℝ U) (V' : Submodule ℝ W) (x z : SymmetryState U W) :
    Metric.infDist x.2.1 (V : Set U) + Metric.infDist x.2.2 (V' : Set W) ≤
      Metric.infDist z.2.1 (V : Set U) + Metric.infDist z.2.2 (V' : Set W) +
        2 * ‖x - z‖ := by
  have h₁ := Metric.infDist_le_infDist_add_dist
    (x := x.2.1) (y := z.2.1) (s := (V : Set U))
  have h₂ := Metric.infDist_le_infDist_add_dist
    (x := x.2.2) (y := z.2.2) (s := (V' : Set W))
  rw [dist_eq_norm] at h₁ h₂
  have hp : ‖x.2.1 - z.2.1‖ ≤ ‖x - z‖ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hm : ‖x.2.2 - z.2.2‖ ≤ ‖x - z‖ :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h₁, h₂, hp, hm]

variable [CompleteSpace X]

set_option synthInstance.maxHeartbeats 250000 in
-- The scalar, state, and null trial spaces each contribute to the augmented dual.
set_option maxHeartbeats 5500000 in
-- Transfer the parity distances and identify the augmented rows on one interval.
/-- Under uniform augmented stability, a dense invariant conforming family
approximates a simple symmetry-breaking branch on one signed-amplitude interval.
Both parameters are at least half the positive value at the exact crossing.
The two approximation distances use the original conforming space. -/
theorem exists_uniform_involutionAmplitudeBranch
    {S : X →L[ℝ] X} {A D : Form} {B : X →L[ℝ] Form} {f : Dual}
    (hS : IsQuadraticInvolution S A D B f)
    (l : Odd[S] →L[ℝ] ℝ) (z₀ : State[S]) (hν : 0 < z₀.1)
    (hroot : involutionFullResidual A D B f z₀.1 (z₀.2.1 : X) = 0)
    (hsimple : (Data[S,A,D,B]).IsSimpleAt l z₀)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : ∀ n, ∀ u ∈ V n, S u ∈ V n)
    (hd : ∀ u, Tendsto (fun n => Metric.infDist u (V n : Set X)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ z : involutionAmplitudeTrial S (V n), γ * ‖z‖ ≤
      ‖(((Data[S,A,D,B]).jacobian l z₀).bilinearComp
        (involutionAmplitudeTrial S (V n)).subtypeL
        (involutionAmplitudeTrial S (V n)).subtypeL) z‖) :
    ∃ x : ℝ → State[S], x 0 = z₀ ∧ ContDiffAt ℝ 1 x 0 ∧ (∀ s, x (-s) = x s) ∧
      ∃ ε > 0, ε ≤ 1 ∧ ∃ K > 0,
      (∀ s : ℝ, |s| ≤ ε → z₀.1 / 2 ≤ (x s).1 ∧ l (x s).2.2 = 1 ∧
        involutionFullResidual A D B f (x s).1 ((x s).2.1.val + s • (x s).2.2.val) = 0) ∧
      ∀ᶠ n in atTop, ∃ y : ℝ → State[S], (∀ s, y (-s) = y s) ∧
        ∀ s : ℝ, |s| ≤ ε →
          let u := y s
          z₀.1 / 2 ≤ u.1 ∧ (u.2.1 : X) ∈ V n ∧ (u.2.2 : X) ∈ V n ∧ l u.2.2 = 1 ∧
          (∀ v : Even[S], (v : X) ∈ V n →
            ((Data[S,A,D,B]).evenEquation u.1 u.2.1 +
              s ^ 2 • (Data[S,A,D,B]).oddQuadratic u.2.2 u.2.2) v = f v) ∧
          (∀ w : Odd[S], (w : X) ∈ V n → (Data[S,A,D,B]).oddJacobian u.1 u.2.1 u.2.2 w = 0) ∧
          ‖u - x s‖ ≤ K * (Metric.infDist (x s).2.1.val (V n : Set X) +
            Metric.infDist (x s).2.2.val (V n : Set X)) := by
  let d := Data[S,A,D,B]
  let fEven := f.comp (Even[S]).subtypeL
  let VEven (n : ℕ) := Plus[S,V n]
  let VOdd (n : ℕ) := Minus[S,V n]
  let : ∀ n, FiniteDimensional ℝ (VEven n) := fun n => finiteDimensional_comap_subtype (V n) _
  let : ∀ n, FiniteDimensional ℝ (VOdd n) := fun n => finiteDimensional_comap_subtype (V n) _
  let p := ‖involutionEvenProjection S hS.involutive‖
  let q := ‖involutionOddProjection S hS.involutive‖
  have hdEven (z : Even[S]) :
      Tendsto (fun n => Metric.infDist z (VEven n : Set (Even[S]))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => involutionEven_infDist_le S hS.involutive (V n) (hV n) z)
      (by simpa only [mul_zero] using (hd z.val).const_mul p)
  have hdOdd (z : Odd[S]) :
      Tendsto (fun n => Metric.infDist z (VOdd n : Set (Odd[S]))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => involutionOdd_infDist_le S hS.involutive (V n) (hV n) z)
      (by simpa only [mul_zero] using (hd z.val).const_mul q)
  have he : d.evenEquation z₀.1 z₀.2.1 = fEven := by
    apply ContinuousLinearMap.ext
    intro v
    have h := (involutionFullResidual_rows hS z₀.1 0 z₀.2.1 v (0 : Odd[S]) 0).1
    simp only [zero_smul, add_zero, hroot, zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_apply] at h
    exact sub_eq_zero.mp h.symm
  have hz₀ : d.residual l fEven 0 z₀ = 0 :=
    (d.residual_eq_zero_iff l fEven 0 z₀).2
      ⟨hsimple.normalized, by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_smul, add_zero] using he, hsimple.null⟩
  obtain ⟨x, hx, hxC, hsign, hxQ⟩ := d.exists_amplitudeBranch l fEven z₀ hz₀ hsimple
  obtain ⟨a, ha, K, hK, hN⟩ := d.exists_uniform_galerkinAmplitudeBranch l fEven x hxC hsign hxQ
    (by rwa [hx]) VEven VOdd hdEven hdOdd hγ (by rw [hx]; exact hstab)
  let r := z₀.1 / (8 * (K + 1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hclose : ∀ᶠ s in 𝓝 0, ‖x s - z₀‖ < r := by
    apply (hxC.continuousAt.sub continuousAt_const).norm.eventually_lt_const
    change ‖x 0 - z₀‖ < r
    simpa only [hx, sub_self, norm_zero] using hr
  obtain ⟨δ, hδ, hδmem⟩ := Metric.mem_nhds_iff.mp (hclose.and hxQ)
  let ε := min (δ / 2) (min a 1)
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min ha zero_lt_one)
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hlocal (s : ℝ) (hs : |s| ≤ ε) : ‖x s - z₀‖ < r ∧ d.residual l fEven s (x s) = 0 := by
    apply hδmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hsmall : ∀ᶠ n in atTop, Metric.infDist z₀.2.1 (VEven n : Set (Even[S])) +
      Metric.infDist z₀.2.2 (VOdd n : Set (Odd[S])) < r := by
    have ht := (hdEven z₀.2.1).add (hdOdd z₀.2.2)
    rw [add_zero] at ht
    exact ht.eventually_lt_const hr
  let M := 1 + p + q
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hM : 0 < M := by dsimp only [M]; linarith
  refine ⟨x, hx, hxC, hsign, ε, hε, hε₁, K * M, mul_pos hK hM, ?_, ?_⟩
  · intro s hs
    obtain ⟨hnear, hres⟩ := hlocal s hs
    obtain ⟨hl, hEven, hOdd⟩ := (d.residual_eq_zero_iff l fEven s (x s)).mp hres
    have hsame : ‖x s - x s‖ ≤ K * (3 * r) := by rw [sub_self, norm_zero]; positivity
    refine ⟨(amplitudeParameter_near hν hK rfl rfl hnear.le hsame).1, hl, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (involutionFullResidual_galerkin hS ⊤ (fun _ _ => Submodule.mem_top) (x s).1 s
      (x s).2.1 (x s).2.2 Submodule.mem_top Submodule.mem_top
      (fun w _ => DFunLike.congr_fun hEven w) (fun w _ => DFunLike.congr_fun hOdd w)).2
      ⟨v, Submodule.mem_top⟩
  · filter_upwards [hN, hsmall] with n hn hnSmall
    obtain ⟨y, hySign, hy⟩ := hn
    refine ⟨fun s => (y s).val, fun s => congrArg Subtype.val (hySign s), ?_⟩
    intro s hs
    have hsa : |s| ≤ a := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨hrows, herr⟩ := hy s hsa
    have hlocal' := (hlocal s hs).1
    have hdist := amplitudeDist_le_center (VEven n) (VOdd n) (x s) z₀
    have hnear : ‖(y s).val - x s‖ ≤ K * (3 * r) :=
      herr.trans (mul_le_mul_of_nonneg_left
        (hdist.trans (by linarith only [hnSmall, hlocal'])) hK.le)
    obtain ⟨hmEven, hmOdd⟩ := mem_involutionAmplitudeTrial.mp (y s).property
    refine ⟨(amplitudeParameter_near hν hK rfl rfl hlocal'.le hnear).2, hmEven, hmOdd, hrows.1,
      fun v hv => hrows.2.1 ⟨v, hv⟩, fun w hw => hrows.2.2 ⟨w, hw⟩, ?_⟩
    have hEvenApprox := involutionEven_infDist_le S hS.involutive (V n) (hV n) (x s).2.1
    have hOddApprox := involutionOdd_infDist_le S hS.involutive (V n) (hV n) (x s).2.2
    have hEvenApprox' := hEvenApprox.trans (mul_le_mul_of_nonneg_right
      (show p ≤ M by dsimp only [M]; linarith) Metric.infDist_nonneg)
    have hOddApprox' := hOddApprox.trans (mul_le_mul_of_nonneg_right
      (show q ≤ M by dsimp only [M]; linarith) Metric.infDist_nonneg)
    refine herr.trans ?_
    rw [mul_assoc, mul_add M]
    exact mul_le_mul_of_nonneg_left (add_le_add hEvenApprox' hOddApprox') hK.le

end NonlinearGalerkin
