/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.CurvilinearLaplacian
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section01

/-!
# A no-slip stationary Stokes mode in the reentrant sector

The symmetric wedge has half-angle `3 * π / 4`. The even stream profile pairs
the two angular frequencies `α + 1` and `α - 1`. Its characteristic equation is
`sin (3 * π * α / 2) = α`.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. This constructs a local homogeneous
  Stokes mode. The coefficient of a local mode in the prescribed flow of
  Example 3.1.2 depends on the global problem.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter InnerProductSpace Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "β" => (3 * Real.pi / 4)

/-- The characteristic equation of the even mode has a root strictly between
one half and five ninths. -/
theorem stokesCornerExponent_exists :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 5 / 9 ∧ Real.sin (2 * β * α) = α := by
  let f (x : ℝ) := Real.sin (2 * β * x) - x
  have hc : Continuous f :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub continuous_id
  have hlo : 0 < f (1 / 2) := by
    change 0 < Real.sin (2 * β * (1 / 2)) - 1 / 2
    rw [show 2 * β * (1 / 2) = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
    have h : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hhi : f (5 / 9) < 0 := by
    change Real.sin (2 * β * (5 / 9)) - 5 / 9 < 0
    rw [show 2 * β * (5 / 9) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc' (show (1 / 2 : ℝ) ≤ 5 / 9 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f (5 / 9)) (f (1 / 2)) from ⟨hhi.le, hlo.le⟩)
  refine ⟨a, ha.1.lt_of_ne ?_, ha.2.lt_of_ne ?_, sub_eq_zero.mp hfa⟩
  · intro h
    rw [h, hfa] at hlo
    exact lt_irrefl _ hlo
  · intro h
    rw [← h, hfa] at hhi
    exact lt_irrefl _ hhi

/-- The even stream-function profile on the symmetric wedge. -/
def stokesCornerAngular (α θ : ℝ) : ℝ :=
  Real.cos ((α - 1) * β) * Real.cos ((α + 1) * θ) -
    Real.cos ((α + 1) * β) * Real.cos ((α - 1) * θ)

private def cornerAngularD (α θ : ℝ) : ℝ :=
  -Real.cos ((α - 1) * β) * (α + 1) * Real.sin ((α + 1) * θ) +
    Real.cos ((α + 1) * β) * (α - 1) * Real.sin ((α - 1) * θ)

private def cornerAngularDD (α θ : ℝ) : ℝ :=
  -Real.cos ((α - 1) * β) * (α + 1) ^ 2 * Real.cos ((α + 1) * θ) +
    Real.cos ((α + 1) * β) * (α - 1) ^ 2 * Real.cos ((α - 1) * θ)

private def cornerAngularDDD (α θ : ℝ) : ℝ :=
  Real.cos ((α - 1) * β) * (α + 1) ^ 3 * Real.sin ((α + 1) * θ) -
    Real.cos ((α + 1) * β) * (α - 1) ^ 3 * Real.sin ((α - 1) * θ)

private theorem hasDerivAt_cos_mul (a θ : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * θ)) θ := by
  convert (Real.hasDerivAt_cos (a * θ)).comp θ ((hasDerivAt_id θ).const_mul a) using 1
  · rfl
  · ring

private theorem hasDerivAt_sin_mul (a θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * θ)) θ := by
  convert (Real.hasDerivAt_sin (a * θ)).comp θ ((hasDerivAt_id θ).const_mul a) using 1
  · rfl
  · ring

private theorem hasDerivAt_cornerAngular (α θ : ℝ) :
    HasDerivAt (stokesCornerAngular α) (cornerAngularD α θ) θ := by
  convert ((hasDerivAt_cos_mul (α + 1) θ).const_mul (Real.cos ((α - 1) * β))).sub
    ((hasDerivAt_cos_mul (α - 1) θ).const_mul (Real.cos ((α + 1) * β))) using 1
  · rfl
  · unfold cornerAngularD
    ring

private theorem hasDerivAt_cornerAngularD (α θ : ℝ) :
    HasDerivAt (cornerAngularD α) (cornerAngularDD α θ) θ := by
  convert ((hasDerivAt_sin_mul (α + 1) θ).const_mul
    (-Real.cos ((α - 1) * β) * (α + 1))).add
    ((hasDerivAt_sin_mul (α - 1) θ).const_mul (Real.cos ((α + 1) * β) * (α - 1))) using 1
  · rfl
  · unfold cornerAngularDD
    ring

private theorem hasDerivAt_cornerAngularDD (α θ : ℝ) :
    HasDerivAt (cornerAngularDD α) (cornerAngularDDD α θ) θ := by
  convert ((hasDerivAt_cos_mul (α + 1) θ).const_mul
    (-Real.cos ((α - 1) * β) * (α + 1) ^ 2)).add
    ((hasDerivAt_cos_mul (α - 1) θ).const_mul (Real.cos ((α + 1) * β) * (α - 1) ^ 2)) using 1
  · rfl
  · unfold cornerAngularDDD
    ring

private theorem cornerAngularD_halfAngle (α : ℝ) :
    cornerAngularD α β = α - Real.sin (2 * β * α) := by
  have h₁ : Real.sin (2 * β * α) =
      Real.sin ((α + 1) * β) * Real.cos ((α - 1) * β) +
      Real.cos ((α + 1) * β) * Real.sin ((α - 1) * β) := by
    rw [show 2 * β * α = (α + 1) * β + (α - 1) * β by ring, Real.sin_add]
  have h₂ : -1 =
      Real.sin ((α + 1) * β) * Real.cos ((α - 1) * β) -
      Real.cos ((α + 1) * β) * Real.sin ((α - 1) * β) := by
    rw [← Real.sin_sub, show (α + 1) * β - (α - 1) * β = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  unfold cornerAngularD
  linear_combination (α : ℝ) * h₂ + h₁

/-- Both angular wall traces vanish, including the first derivative which
gives the radial velocity. -/
theorem stokesCornerAngular_clamped {α : ℝ} (hα : Real.sin (2 * β * α) = α) :
    stokesCornerAngular α (-β) = 0 ∧ stokesCornerAngular α β = 0 ∧
      deriv (stokesCornerAngular α) (-β) = 0 ∧ deriv (stokesCornerAngular α) β = 0 := by
  have hval : stokesCornerAngular α β = 0 := by unfold stokesCornerAngular; ring
  have hder : cornerAngularD α β = 0 := by rw [cornerAngularD_halfAngle, hα, sub_self]
  refine ⟨?_, hval, ?_, (hasDerivAt_cornerAngular α β).deriv.trans hder⟩
  · simpa only [stokesCornerAngular, mul_neg, Real.cos_neg] using hval
  · rw [(hasDerivAt_cornerAngular α (-β)).deriv]
    have hneg : cornerAngularD α (-β) = -cornerAngularD α β := by
      simp only [cornerAngularD, mul_neg, Real.sin_neg]
      ring
    rw [hneg, hder, neg_zero]

/-- The mode is nonzero at the bisector. -/
theorem stokesCornerAngular_zero_pos {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    0 < stokesCornerAngular α 0 := by
  have hb₀ : 0 < β := by linarith [Real.pi_pos]
  have h : stokesCornerAngular α 0 = 2 * Real.sin (α * β) * Real.sin β := by
    simp only [stokesCornerAngular, mul_zero, Real.cos_zero, mul_one]
    rw [show (α - 1) * β = α * β - β by ring, show (α + 1) * β = α * β + β by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [h]
  apply mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hb₀) ?_))
    (Real.sin_pos_of_pos_of_lt_pi hb₀ (by linarith [Real.pi_pos]))
  have := mul_lt_mul_of_pos_right hb hb₀
  linarith [Real.pi_pos]

private def cornerLapAngular (α θ : ℝ) : ℝ :=
  -4 * α * Real.cos ((α + 1) * β) * Real.cos ((α - 1) * θ)

/-- The angular pressure for the stream convention (u=(psi_y,-psi_x)). -/
def stokesCornerPressureAngular (α θ : ℝ) : ℝ :=
  4 * α * Real.cos ((α + 1) * β) * Real.sin ((α - 1) * θ)

private theorem cornerAngularDD_eq (α θ : ℝ) :
    cornerAngularDD α θ + (α + 1) ^ 2 * stokesCornerAngular α θ = cornerLapAngular α θ := by
  unfold cornerAngularDD stokesCornerAngular cornerLapAngular
  ring

private theorem cornerAngularDDD_eq (α θ : ℝ) :
    cornerAngularDDD α θ + (α + 1) ^ 2 * cornerAngularD α θ =
      (α - 1) * stokesCornerPressureAngular α θ := by
  unfold cornerAngularDDD cornerAngularD stokesCornerPressureAngular
  ring

private theorem hasDerivAt_cornerPressureAngular (α θ : ℝ) :
    HasDerivAt (stokesCornerPressureAngular α) (-(α - 1) * cornerLapAngular α θ) θ := by
  convert (hasDerivAt_sin_mul (α - 1) θ).const_mul
    (4 * α * Real.cos ((α + 1) * β)) using 1
  · rfl
  · unfold cornerLapAngular
    ring

/-- The clamped angular profile solves the separated biharmonic stream equation.
The angular Laplacian factor has the harmonic frequency `α - 1`. -/
theorem stokesCornerAngular_biharmonic (α θ : ℝ) :
    deriv (deriv fun t ↦ deriv (deriv (stokesCornerAngular α)) t +
        (α + 1) ^ 2 * stokesCornerAngular α t) θ +
      (α - 1) ^ 2 * (deriv (deriv (stokesCornerAngular α)) θ +
        (α + 1) ^ 2 * stokesCornerAngular α θ) = 0 := by
  have hF : deriv (stokesCornerAngular α) = cornerAngularD α :=
    funext fun t ↦ (hasDerivAt_cornerAngular α t).deriv
  have hDD : deriv (cornerAngularD α) = cornerAngularDD α :=
    funext fun t ↦ (hasDerivAt_cornerAngularD α t).deriv
  have hL :
      (fun t ↦ cornerAngularDD α t + (α + 1) ^ 2 * stokesCornerAngular α t) =
        cornerLapAngular α := funext (cornerAngularDD_eq α)
  have hLD : deriv (cornerLapAngular α) = (α - 1) • stokesCornerPressureAngular α := by
    funext t
    rw [show cornerLapAngular α =
      (fun y ↦ (-4 * α * Real.cos ((α + 1) * β)) * Real.cos ((α - 1) * y)) from rfl,
      ((hasDerivAt_cos_mul (α - 1) t).const_mul _).deriv]
    simp only [Pi.smul_apply, smul_eq_mul, stokesCornerPressureAngular]
    ring
  rw [hF, hDD, hL, hLD, (hasDerivAt_cornerPressureAngular α θ).const_smul (α - 1) |>.deriv,
    cornerAngularDD_eq]
  simp only [smul_eq_mul]
  ring

local notation "frame" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The radial and counterclockwise unit vectors of the wedge. -/
def stokesCornerRadial (θ : ℝ) : V := Curvilinear.polarPoint frame 1 θ

private def cornerTangential (θ : ℝ) : V := Curvilinear.polarAngularVel frame 1 θ

private theorem hasDerivAt_cornerRadial (θ : ℝ) :
    HasDerivAt stokesCornerRadial (cornerTangential θ) θ :=
  Curvilinear.hasDerivAt_polarPoint_snd frame 1 θ

private theorem hasDerivAt_cornerTangential (θ : ℝ) :
    HasDerivAt cornerTangential (-stokesCornerRadial θ) θ := by
  convert Curvilinear.hasDerivAt_polarAngularVel frame 1 θ using 1 <;>
    first | rfl | simp only [stokesCornerRadial, Curvilinear.polarPoint, neg_add, neg_smul, mul_neg]

/-- The angular velocity (F'e_r-(alpha+1)F e_	heta) of the separated mode. -/
def stokesCornerVelocityAngular (α θ : ℝ) : V :=
  cornerAngularD α θ • stokesCornerRadial θ -
    ((α + 1) * stokesCornerAngular α θ) • cornerTangential θ

private def cornerVelocityD (α θ : ℝ) : V :=
  (cornerAngularDD α θ + (α + 1) * stokesCornerAngular α θ) • stokesCornerRadial θ -
    (α * cornerAngularD α θ) • cornerTangential θ

private def cornerVelocityDD (α θ : ℝ) : V :=
  (cornerAngularDDD α θ + (2 * α + 1) * cornerAngularD α θ) • stokesCornerRadial θ +
    ((1 - α) * cornerAngularDD α θ + (α + 1) * stokesCornerAngular α θ) •
      cornerTangential θ

private theorem hasDerivAt_cornerVelocityAngular (α θ : ℝ) :
    HasDerivAt (stokesCornerVelocityAngular α) (cornerVelocityD α θ) θ := by
  convert ((hasDerivAt_cornerAngularD α θ).smul (hasDerivAt_cornerRadial θ)).sub
    (((hasDerivAt_cornerAngular α θ).const_mul (α + 1)).smul
      (hasDerivAt_cornerTangential θ)) using 1
  · rfl
  · unfold cornerVelocityD
    module

private theorem hasDerivAt_cornerVelocityD (α θ : ℝ) :
    HasDerivAt (cornerVelocityD α) (cornerVelocityDD α θ) θ := by
  convert (((hasDerivAt_cornerAngularDD α θ).add
    ((hasDerivAt_cornerAngular α θ).const_mul (α + 1))).smul
      (hasDerivAt_cornerRadial θ)).sub
    (((hasDerivAt_cornerAngularD α θ).const_mul α).smul
      (hasDerivAt_cornerTangential θ)) using 1
  · rfl
  · unfold cornerVelocityDD
    simp only [Pi.add_apply]
    module

private theorem cornerVelocityDD_add (α θ : ℝ) :
    cornerVelocityDD α θ + α ^ 2 • stokesCornerVelocityAngular α θ =
      ((α - 1) * stokesCornerPressureAngular α θ) • stokesCornerRadial θ +
        (-(α - 1) * cornerLapAngular α θ) • cornerTangential θ := by
  rw [← cornerAngularDDD_eq, ← cornerAngularDD_eq]
  unfold cornerVelocityDD stokesCornerVelocityAngular
  module

/-- The separated angular velocity vanishes on both walls. -/
theorem stokesCornerVelocityAngular_noSlip {α : ℝ} (hα : Real.sin (2 * β * α) = α) :
    stokesCornerVelocityAngular α (-β) = 0 ∧ stokesCornerVelocityAngular α β = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := stokesCornerAngular_clamped hα
  rw [(hasDerivAt_cornerAngular α (-β)).deriv] at h₃
  rw [(hasDerivAt_cornerAngular α β).deriv] at h₄
  simp [stokesCornerVelocityAngular, h₁, h₂, h₃, h₄]

private def cornerCoordinates : V ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private def cornerRadius (x : V) : ℝ := ‖cornerCoordinates x‖

private def cornerAngle (x : V) : ℝ := (cornerCoordinates x).arg

local notation "point" => Curvilinear.polarPoint frame

private theorem cornerCoordinates_point (r θ : ℝ) :
    cornerCoordinates (point r θ) =
      (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
  have h₀ : cornerCoordinates (frame 0) = 1 := by
    simp [cornerCoordinates, EuclideanSpace.basisFun_apply]
  have h₁ : cornerCoordinates (frame 1) = Complex.I := by
    simp [cornerCoordinates, EuclideanSpace.basisFun_apply]
  rw [Curvilinear.polarPoint, map_add, map_smul, map_smul, h₀, h₁]
  simp only [Complex.real_smul, Complex.ofReal_mul, mul_one]
  ring

private theorem cornerPolar_coordinates {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    cornerRadius (point r θ) = r ∧ cornerAngle (point r θ) = θ ∧
      cornerCoordinates (point r θ) ∈ Complex.slitPlane := by
  have hR : cornerRadius (point r θ) = r := by
    rw [cornerRadius, cornerCoordinates_point, Complex.ofReal_cos, Complex.ofReal_sin,
      norm_mul, Complex.norm_cos_add_sin_mul_I,
      Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hθ' : cornerAngle (point r θ) = θ := by
    rw [cornerAngle, cornerCoordinates_point, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  refine ⟨hR, hθ', ?_⟩
  have hn : cornerCoordinates (point r θ) ≠ 0 := by
    have hpos : 0 < cornerRadius (point r θ) := by rw [hR]; exact hr
    exact norm_pos_iff.mp hpos
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hn⟩
  change cornerAngle (point r θ) ≠ Real.pi
  rw [hθ']
  exact hθ.2.ne

/-- The open sector of opening (3pi/2), with its bisector along the positive horizontal axis. -/
def stokesCornerWedge : Set V :=
  {x | cornerCoordinates x ∈ Complex.slitPlane ∧ cornerAngle x ∈ Ioo (-β) β}

/-- A positive radius and an angle strictly between the walls belong to the sector. -/
theorem stokesCornerWedge_mem_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-β) β) :
    point r θ ∈ stokesCornerWedge := by
  have h : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_trans (by linarith [Real.pi_pos]) hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨_, hangle, hslit⟩ := cornerPolar_coordinates hr h
  exact ⟨hslit, hangle.symm ▸ hθ⟩

private theorem cornerPoint_coordinates (x : V) :
    point (cornerRadius x) (cornerAngle x) = x := by
  apply cornerCoordinates.injective
  rw [cornerCoordinates_point, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.norm_mul_cos_add_sin_mul_I _

private theorem cornerRadius_pos {x : V} (h : cornerCoordinates x ∈ Complex.slitPlane) :
    0 < cornerRadius x := norm_pos_iff.mpr (Complex.slitPlane_ne_zero h)

private theorem contDiffAt_cornerCoordinates {n : WithTop ℕ∞} {x : V}
    (h : cornerCoordinates x ∈ Complex.slitPlane) :
    ContDiffAt ℝ n cornerRadius x ∧ ContDiffAt ℝ n cornerAngle x := by
  have hf : ContDiffAt ℝ n (Complex.log ∘ cornerCoordinates) x :=
    ((analyticAt_clog h).contDiffAt.restrict_scalars ℝ).comp x cornerCoordinates.contDiff.contDiffAt
  refine ⟨(contDiffAt_norm ℝ (Complex.slitPlane_ne_zero h)).comp x
    cornerCoordinates.contDiff.contDiffAt, ?_⟩
  have hg : ContDiffAt ℝ n (fun y ↦ (Complex.log (cornerCoordinates y)).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hf
  change ContDiffAt ℝ n (fun y ↦ (cornerCoordinates y).arg) x
  simpa only [Complex.log_im] using hg

/-- The wedge lies in a smooth polar coordinate chart and is open. -/
theorem isOpen_stokesCornerWedge : IsOpen stokesCornerWedge := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hslit := cornerCoordinates.continuous.continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hx.1)
  have hθ := ((contDiffAt_cornerCoordinates (n := 1) hx.1).2.continuousAt).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hx.2)
  exact inter_mem hslit hθ

/-- Separated velocity with homogeneity degree `α`. -/
def stokesCornerVelocity (α : ℝ) (x : V) : V :=
  cornerRadius x ^ α • stokesCornerVelocityAngular α (cornerAngle x)

/-- Separated pressure with homogeneity degree `α - 1`. -/
def stokesCornerPressure (α : ℝ) (x : V) : ℝ :=
  cornerRadius x ^ (α - 1) * stokesCornerPressureAngular α (cornerAngle x)

/-- Separated stream function with homogeneity degree `α + 1`. -/
def stokesCornerStream (α : ℝ) (x : V) : ℝ :=
  cornerRadius x ^ (α + 1) * stokesCornerAngular α (cornerAngle x)

private theorem contDiff_cornerAngular (α : ℝ) :
    ContDiff ℝ ∞ (stokesCornerAngular α) := by
  unfold stokesCornerAngular
  fun_prop

private theorem contDiff_cornerVelocityAngular (α : ℝ) :
    ContDiff ℝ ∞ (stokesCornerVelocityAngular α) := by
  have hF := contDiff_cornerAngular α
  have hD : ContDiff ℝ ∞ (cornerAngularD α) := by
    unfold cornerAngularD
    fun_prop
  have hr : ContDiff ℝ ∞ stokesCornerRadial := by
    unfold stokesCornerRadial Curvilinear.polarPoint
    fun_prop
  have ht : ContDiff ℝ ∞ cornerTangential := by
    unfold cornerTangential Curvilinear.polarAngularVel
    fun_prop
  unfold stokesCornerVelocityAngular
  fun_prop

private theorem contDiff_cornerPressureAngular (α : ℝ) :
    ContDiff ℝ ∞ (stokesCornerPressureAngular α) := by
  unfold stokesCornerPressureAngular
  fun_prop

private theorem contDiffAt_cornerSeparated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : ℝ → E} (hA : ContDiff ℝ n A) (q : ℝ) {x : V}
    (hx : cornerCoordinates x ∈ Complex.slitPlane) :
    ContDiffAt ℝ n (fun y ↦ cornerRadius y ^ q • A (cornerAngle y)) x := by
  obtain ⟨hr, hθ⟩ := contDiffAt_cornerCoordinates (n := n) hx
  exact (hr.rpow_const_of_ne (cornerRadius_pos hx).ne').smul (hA.contDiffAt.comp x hθ)

private theorem cornerSeparated_polar {E : Type*} [SMul ℝ E]
    (q : ℝ) (A : ℝ → E) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    cornerRadius (point r θ) ^ q • A (cornerAngle (point r θ)) = r ^ q • A θ := by
  obtain ⟨hR, hT, _⟩ := cornerPolar_coordinates hr hθ
  rw [hR, hT]

/-- The separated fields are smooth in the open wedge. -/
theorem stokesCornerMode_contDiffOn (α : ℝ) :
    ContDiffOn ℝ ∞ (stokesCornerVelocity α) stokesCornerWedge ∧
      ContDiffOn ℝ ∞ (stokesCornerPressure α) stokesCornerWedge ∧
      ContDiffOn ℝ ∞ (stokesCornerStream α) stokesCornerWedge := by
  exact ⟨fun _ hx ↦ (contDiffAt_cornerSeparated (contDiff_cornerVelocityAngular α) α
      hx.1).contDiffWithinAt,
    fun _ hx ↦ (contDiffAt_cornerSeparated (contDiff_cornerPressureAngular α) (α - 1)
      hx.1).contDiffWithinAt,
    fun _ hx ↦ (contDiffAt_cornerSeparated (contDiff_cornerAngular α) (α + 1)
      hx.1).contDiffWithinAt⟩

/-- Both components of velocity vanish along both physical walls, for every
positive radius. -/
theorem stokesCornerVelocity_noSlip {α : ℝ} (hα : Real.sin (2 * β * α) = α)
    {r : ℝ} (hr : 0 < r) :
    stokesCornerVelocity α (point r (-β)) = 0 ∧ stokesCornerVelocity α (point r β) = 0 := by
  obtain ⟨h₁, h₂⟩ := stokesCornerVelocityAngular_noSlip hα
  have hlo : -β ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhi : β ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  unfold stokesCornerVelocity
  rw [cornerSeparated_polar _ _ hr hlo, cornerSeparated_polar _ _ hr hhi, h₁, h₂, smul_zero]
  exact ⟨rfl, rfl⟩

private theorem point_eq_smul (r θ : ℝ) : point r θ = r • stokesCornerRadial θ := by
  simp only [stokesCornerRadial, Curvilinear.polarPoint, one_mul, smul_add, smul_smul]

private theorem cornerAngularVel_eq_smul (r θ : ℝ) :
    Curvilinear.polarAngularVel frame r θ = r • cornerTangential θ := by
  simp only [cornerTangential, Curvilinear.polarAngularVel, one_mul, smul_add, smul_smul]

section PolarDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem secondAlongCurve {f : V → E} {γ γ' : ℝ → V} {a : V} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (γ t))
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : HasDerivAt γ' a t) :
    deriv (deriv fun s ↦ f (γ s)) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (γ' t) (γ' t) + fderiv ℝ f (γ t) a := by
  have hh : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 f (γ s) :=
    (hγ t).continuousAt.eventually (hf.eventually (by simp))
  have he : (deriv fun s ↦ f (γ s)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (γ s) (γ' s) := by
    filter_upwards [hh] with s hs
    exact (hasDerivAt_comp_curve (hs.differentiableAt (by norm_num)) (hγ s)).deriv
  rw [he.deriv_eq]
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  exact (((hd.hasFDerivAt.comp_hasDerivAt t (hγ t))).clm_apply hγ').deriv

private theorem laplacian_polar_at {f : V → E} {r : ℝ} (hr : r ≠ 0) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (point r θ)) :
    Δ f (point r θ) =
      deriv (deriv fun s ↦ f (point s θ)) r +
        r⁻¹ • deriv (fun s ↦ f (point s θ)) r +
        (r ^ 2)⁻¹ • deriv (deriv fun t ↦ f (point r t)) θ := by
  have hrad₂ := secondAlongCurve (γ := fun s ↦ point s θ)
    (γ' := fun _ ↦ point 1 θ) (t := r) hf
    (fun s ↦ Curvilinear.hasDerivAt_polarPoint_fst frame θ s) (hasDerivAt_const r (point 1 θ))
  have hrad₁ := (hasDerivAt_comp_curve (γ := fun s ↦ point s θ) (t := r)
    (hf.differentiableAt (by norm_num)) (Curvilinear.hasDerivAt_polarPoint_fst frame θ r)).deriv
  have hang₂ := secondAlongCurve (γ := fun t ↦ point r t)
    (γ' := fun t ↦ Curvilinear.polarAngularVel frame r t) (t := θ) hf
    (fun t ↦ Curvilinear.hasDerivAt_polarPoint_snd frame r t)
    (Curvilinear.hasDerivAt_polarAngularVel frame r θ)
  rw [hrad₂, hrad₁, hang₂, laplacian_eq_iteratedFDeriv_orthonormalBasis f frame]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_two, Curvilinear.polarPoint, Curvilinear.polarAngularVel, map_add, map_smul,
    map_zero, add_apply, smul_apply, smul_add, smul_smul, add_zero]
  match_scalars <;> field_simp <;> (try simp only [Real.cos_sq']) <;> ring

/-- The Cartesian Laplacian at a nonzero polar radius, in the fixed corner frame. -/
theorem stokesCorner_laplacian_polar_at {f : V → ℝ} {r : ℝ} (hr : r ≠ 0) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f (point r θ)) :
    Δ f (point r θ) =
      deriv (deriv fun s ↦ f (point s θ)) r +
        r⁻¹ * deriv (fun s ↦ f (point s θ)) r +
        (r ^ 2)⁻¹ * deriv (deriv fun t ↦ f (point r t)) θ :=
  laplacian_polar_at hr θ hf

private def separated (q : ℝ) (A : ℝ → E) (x : V) : E :=
  cornerRadius x ^ q • A (cornerAngle x)

private theorem hasDerivAt_separated_radius (q : ℝ) (A : ℝ → E)
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (fun s ↦ separated q A (point s θ)) ((q * r ^ (q - 1)) • A θ) r := by
  have hd := (Real.hasDerivAt_rpow_const (p := q) (.inl hr.ne')).smul_const (A θ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact cornerSeparated_polar q A hs hθ

private theorem hasDerivAt_separated_angle (q : ℝ) {A : ℝ → E} {A' : E}
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hA : HasDerivAt A A' θ) :
    HasDerivAt (fun t ↦ separated q A (point r t)) (r ^ q • A') θ := by
  refine (hA.const_smul (r ^ q)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  exact cornerSeparated_polar q A hr ht

private theorem laplacian_separated (q : ℝ) {A A' A'' : ℝ → E}
    (hA : ContDiff ℝ 2 A) (h₁ : ∀ t, HasDerivAt A (A' t) t)
    (h₂ : ∀ t, HasDerivAt A' (A'' t) t)
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Δ (separated q A) (point r θ) = r ^ (q - 2) • (A'' θ + q ^ 2 • A θ) := by
  have hd : ContDiffAt ℝ 2 (separated q A) (point r θ) :=
    contDiffAt_cornerSeparated hA q (cornerPolar_coordinates hr hθ).2.2
  rw [laplacian_polar_at hr.ne' θ hd, (hasDerivAt_separated_radius q A hr hθ).deriv]
  have hR : (deriv fun s ↦ separated q A (point s θ)) =ᶠ[𝓝 r]
      fun s ↦ (q * s ^ (q - 1)) • A θ := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (hasDerivAt_separated_radius q A hs hθ).deriv
  have hT : (deriv fun t ↦ separated q A (point r t)) =ᶠ[𝓝 θ] fun t ↦ r ^ q • A' t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact (hasDerivAt_separated_angle q hr ht (h₁ t)).deriv
  rw [hR.deriv_eq, hT.deriv_eq]
  have hR₁ := (Real.hasDerivAt_rpow_const (p := q - 1) (.inl hr.ne')).const_mul q
  have hR₂ := hR₁.smul_const (A θ)
  have hT₂ : HasDerivAt (fun t ↦ r ^ q • A' t) (r ^ q • A'' θ) θ :=
    (h₂ θ).const_smul (r ^ q)
  rw [hR₂.deriv, hT₂.deriv]
  have hrad : r⁻¹ * (q * r ^ (q - 1)) = q * r ^ (q - 2) := by
    rw [show q - 2 = q - 1 - 1 by ring, Real.rpow_sub_one hr.ne' (q - 1)]
    ring
  have hang : (r ^ 2)⁻¹ * r ^ q = r ^ (q - 2) := by
    rw [Real.rpow_sub hr, Real.rpow_two]
    ring
  simp only [smul_smul]
  rw [hrad, hang, show q - 1 - 1 = q - 2 by ring]
  module

/-- The stream and its Cartesian Laplacian on the positive-radius polar arc. -/
theorem stokesCornerStream_polar_traces (α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    stokesCornerStream α (point r θ) = r ^ (1 + α) * stokesCornerAngular α θ ∧
      Δ (stokesCornerStream α) (point r θ) = r ^ (1 + α - 2) *
        (deriv (deriv (stokesCornerAngular α)) θ + (1 + α) ^ 2 * stokesCornerAngular α θ) := by
  have h₁ : deriv (stokesCornerAngular α) = cornerAngularD α :=
    funext fun t ↦ (hasDerivAt_cornerAngular α t).deriv
  have h₂ : deriv (cornerAngularD α) = cornerAngularDD α :=
    funext fun t ↦ (hasDerivAt_cornerAngularD α t).deriv
  rw [add_comm 1 α, h₁, h₂]
  constructor
  · exact cornerSeparated_polar (α + 1) (stokesCornerAngular α) hr hθ
  · exact laplacian_separated (α + 1) ((contDiff_cornerAngular α).of_le (by simp))
      (hasDerivAt_cornerAngular α) (hasDerivAt_cornerAngularD α) hr hθ

private theorem fderiv_separated_radial (q : ℝ) {A : ℝ → E} (hA : ContDiff ℝ 1 A)
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    fderiv ℝ (separated q A) (point r θ) (stokesCornerRadial θ) =
      (q * r ^ (q - 1)) • A θ := by
  have hd : ContDiffAt ℝ 1 (separated q A) (point r θ) :=
    contDiffAt_cornerSeparated hA q (cornerPolar_coordinates hr hθ).2.2
  exact (hasDerivAt_comp_curve (γ := fun s ↦ point s θ) (t := r)
    (hd.differentiableAt one_ne_zero) (Curvilinear.hasDerivAt_polarPoint_fst frame θ r)).unique
      (hasDerivAt_separated_radius q A hr hθ)

private theorem fderiv_separated_tangential (q : ℝ) {A : ℝ → E} {A' : E}
    (hA : ContDiff ℝ 1 A) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hθA : HasDerivAt A A' θ) :
    fderiv ℝ (separated q A) (point r θ) (cornerTangential θ) = r ^ (q - 1) • A' := by
  have hd : ContDiffAt ℝ 1 (separated q A) (point r θ) :=
    contDiffAt_cornerSeparated hA q (cornerPolar_coordinates hr hθ).2.2
  have h := (hasDerivAt_comp_curve (γ := fun t ↦ point r t) (t := θ)
    (hd.differentiableAt one_ne_zero) (Curvilinear.hasDerivAt_polarPoint_snd frame r θ)).unique
      (hasDerivAt_separated_angle q hr hθ hθA)
  rw [cornerAngularVel_eq_smul, map_smul] at h
  have he := congrArg (fun u : E ↦ r⁻¹ • u) h
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Real.rpow_sub_one hr.ne',
    div_eq_mul_inv, mul_comm r⁻¹] using he

end PolarDerivatives

private theorem radial_coords (θ : ℝ) :
    stokesCornerRadial θ 0 = Real.cos θ ∧ stokesCornerRadial θ 1 = Real.sin θ := by
  constructor <;> simp [stokesCornerRadial, Curvilinear.polarPoint, EuclideanSpace.basisFun_apply,
    PiLp.smul_apply, PiLp.add_apply]

private theorem tangential_coords (θ : ℝ) :
    cornerTangential θ 0 = -Real.sin θ ∧ cornerTangential θ 1 = Real.cos θ := by
  constructor <;> simp [cornerTangential, Curvilinear.polarAngularVel,
    EuclideanSpace.basisFun_apply,
    PiLp.smul_apply, PiLp.add_apply]

private theorem frame_eq_radialTangential (θ : ℝ) :
    frame 0 = Real.cos θ • stokesCornerRadial θ - Real.sin θ • cornerTangential θ ∧
    frame 1 = Real.sin θ • stokesCornerRadial θ + Real.cos θ • cornerTangential θ := by
  have h := Real.sin_sq_add_cos_sq θ
  constructor <;> ext i <;> fin_cases i <;>
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      (radial_coords θ).1, (radial_coords θ).2, (tangential_coords θ).1,
      (tangential_coords θ).2, ↓reduceIte, one_ne_zero, zero_ne_one] <;> nlinarith

private theorem polar_inner (θ : ℝ) :
    ⟪stokesCornerRadial θ, stokesCornerRadial θ⟫_ℝ = 1 ∧
    ⟪cornerTangential θ, cornerTangential θ⟫_ℝ = 1 ∧
    ⟪stokesCornerRadial θ, cornerTangential θ⟫_ℝ = 0 ∧
    ⟪cornerTangential θ, stokesCornerRadial θ⟫_ℝ = 0 := by
  simp only [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two, (radial_coords θ).1,
    (radial_coords θ).2, (tangential_coords θ).1, (tangential_coords θ).2]
  have h := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem gradient_eq_radialTangential (p : V → ℝ) (x : V) (θ : ℝ) :
    ∇ p x =
      fderiv ℝ p x (stokesCornerRadial θ) • stokesCornerRadial θ +
        fderiv ℝ p x (cornerTangential θ) • cornerTangential θ := by
  have hg (i : Fin 2) : (∇ p x) i = fderiv ℝ p x (frame i) := by
    rw [EuclideanSpace.basisFun_apply]
    calc
      _ = ⟪∇ p x, EuclideanSpace.single i 1⟫_ℝ := by
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      _ = _ := inner_gradient_left
  ext i
  rw [hg]
  fin_cases i
  · change fderiv ℝ p x (frame 0) =
      (fderiv ℝ p x (stokesCornerRadial θ) • stokesCornerRadial θ +
        fderiv ℝ p x (cornerTangential θ) • cornerTangential θ) 0
    rw [(frame_eq_radialTangential θ).1]
    simp only [map_sub, map_smul, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      (radial_coords θ).1, (tangential_coords θ).1]
    ring
  · change fderiv ℝ p x (frame 1) =
      (fderiv ℝ p x (stokesCornerRadial θ) • stokesCornerRadial θ +
        fderiv ℝ p x (cornerTangential θ) • cornerTangential θ) 1
    rw [(frame_eq_radialTangential θ).2]
    simp only [map_add, map_smul, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      (radial_coords θ).2, (tangential_coords θ).2]
    ring

private theorem div_eq_radialTangential (u : V → V) (x : V) (θ : ℝ) :
    EuclideanSpace.div u x =
      ⟪stokesCornerRadial θ, fderiv ℝ u x (stokesCornerRadial θ)⟫_ℝ +
        ⟪cornerTangential θ, fderiv ℝ u x (cornerTangential θ)⟫_ℝ := by
  have h :
      EuclideanSpace.div u x = (fderiv ℝ u x (frame 0)) 0 + (fderiv ℝ u x (frame 1)) 1 := by
    simp only [EuclideanSpace.div, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
  rw [h, (frame_eq_radialTangential θ).1, (frame_eq_radialTangential θ).2]
  simp only [map_sub, map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two, (radial_coords θ).1,
    (radial_coords θ).2, (tangential_coords θ).1, (tangential_coords θ).2]
  ring

/-- The separated fields solve the physical, Cartesian steady Stokes equations
with zero forcing at every interior point of the wedge. -/
theorem stokesCornerMode_stokesEquations (α : ℝ) :
    StokesEquations stokesCornerWedge (stokesCornerVelocity α) (stokesCornerPressure α) 0 := by
  intro x hx
  let r := cornerRadius x
  let θ := cornerAngle x
  have hr : 0 < r := cornerRadius_pos hx.1
  have hθ : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_trans (by linarith [Real.pi_pos]) hx.2.1, hx.2.2.trans (by linarith [Real.pi_pos])⟩
  have hpoint : point r θ = x := cornerPoint_coordinates x
  rw [← hpoint]
  have hA := contDiff_cornerVelocityAngular α
  have hP := contDiff_cornerPressureAngular α
  constructor
  · change -Δ (separated α (stokesCornerVelocityAngular α)) (point r θ) +
      ∇ (separated (α - 1) (stokesCornerPressureAngular α)) (point r θ) = 0
    rw [laplacian_separated α (hA.of_le (by simp)) (hasDerivAt_cornerVelocityAngular α)
        (hasDerivAt_cornerVelocityD α) hr hθ, cornerVelocityDD_add,
      gradient_eq_radialTangential _ _ θ,
      fderiv_separated_radial _ (hP.of_le (by simp)) hr hθ,
      fderiv_separated_tangential _ (hP.of_le (by simp)) hr hθ
        (hasDerivAt_cornerPressureAngular α θ),
      show α - 1 - 1 = α - 2 by ring]
    simp only [smul_eq_mul]
    module
  · change EuclideanSpace.div (separated α (stokesCornerVelocityAngular α)) (point r θ) = 0
    rw [div_eq_radialTangential _ _ θ,
      fderiv_separated_radial α (hA.of_le (by simp)) hr hθ,
      fderiv_separated_tangential α (hA.of_le (by simp)) hr hθ
        (hasDerivAt_cornerVelocityAngular α θ)]
    obtain ⟨hRR, hTT, hRT, hTR⟩ := polar_inner θ
    simp only [stokesCornerVelocityAngular, cornerVelocityD, real_inner_smul_right, inner_sub_right,
      hRR, hTT, hRT, hTR]
    ring

/-- The stream function generates the separated velocity with the book's clockwise
rotation convention. -/
theorem stokesCornerStream_velocity (α : ℝ) {x : V} (hx : x ∈ stokesCornerWedge) :
    stokesCornerVelocity α x =
      planeVector ((∇ (stokesCornerStream α) x) 1) (-(∇ (stokesCornerStream α) x) 0) := by
  let r := cornerRadius x
  let θ := cornerAngle x
  have hr : 0 < r := cornerRadius_pos hx.1
  have hθ : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_trans (by linarith [Real.pi_pos]) hx.2.1, hx.2.2.trans (by linarith [Real.pi_pos])⟩
  have hpoint : point r θ = x := cornerPoint_coordinates x
  rw [← hpoint]
  have hg : ∇ (stokesCornerStream α) (point r θ) =
      (((α + 1) * r ^ α) * stokesCornerAngular α θ) • stokesCornerRadial θ +
        (r ^ α * cornerAngularD α θ) • cornerTangential θ := by
    change ∇ (separated (α + 1) (stokesCornerAngular α)) (point r θ) = _
    have hF : ContDiff ℝ 1 (stokesCornerAngular α) := (contDiff_cornerAngular α).of_le (by simp)
    rw [gradient_eq_radialTangential _ _ θ, fderiv_separated_radial _ hF hr hθ,
      fderiv_separated_tangential _ hF hr hθ (hasDerivAt_cornerAngular α θ),
      show α + 1 - 1 = α by ring]
    rfl
  rw [hg, stokesCornerVelocity, cornerSeparated_polar _ _ hr hθ]
  ext i
  fin_cases i
  · change (r ^ α • stokesCornerVelocityAngular α θ) 0 = planeVector _ _ 0
    simp only [planeVector_zero_coord, stokesCornerVelocityAngular, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, (radial_coords θ).1, (radial_coords θ).2,
      (tangential_coords θ).1, (tangential_coords θ).2]
    ring
  · change (r ^ α • stokesCornerVelocityAngular α θ) 1 = planeVector _ _ 1
    simp only [planeVector_one_coord, stokesCornerVelocityAngular, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, (radial_coords θ).1, (radial_coords θ).2,
      (tangential_coords θ).1, (tangential_coords θ).2]
    ring

private theorem stokesCornerPolar_smul {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ stokesCornerWedge) :
    t • x ∈ stokesCornerWedge ∧
      cornerRadius (t • x) = t * cornerRadius x ∧ cornerAngle (t • x) = cornerAngle x := by
  let r := cornerRadius x
  let θ := cornerAngle x
  have hr : 0 < r := cornerRadius_pos hx.1
  have htθ : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_trans (by linarith [Real.pi_pos]) hx.2.1, hx.2.2.trans (by linarith [Real.pi_pos])⟩
  have he : t • x = point (t * r) θ := by
    change t • x = point (t * cornerRadius x) (cornerAngle x)
    rw [point_eq_smul, mul_smul, ← point_eq_smul, cornerPoint_coordinates]
  rw [he]
  exact ⟨stokesCornerWedge_mem_polar (mul_pos ht hr) hx.2,
    (cornerPolar_coordinates (mul_pos ht hr) htθ).1,
    (cornerPolar_coordinates (mul_pos ht hr) htθ).2.1⟩

/-- Positive dilations preserve the wedge and give the exact exponents of the
velocity, pressure and stream function. -/
theorem stokesCornerMode_homogeneous (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : x ∈ stokesCornerWedge) :
    t • x ∈ stokesCornerWedge ∧
      stokesCornerVelocity α (t • x) = t ^ α • stokesCornerVelocity α x ∧
      stokesCornerPressure α (t • x) = t ^ (α - 1) * stokesCornerPressure α x ∧
      stokesCornerStream α (t • x) = t ^ (α + 1) * stokesCornerStream α x := by
  obtain ⟨hmem, hr, hθ⟩ := stokesCornerPolar_smul ht hx
  have hR := cornerRadius_pos hx.1
  refine ⟨hmem, ?_, ?_, ?_⟩
  · rw [stokesCornerVelocity, stokesCornerVelocity, hr, hθ, Real.mul_rpow ht.le hR.le, mul_smul]
  · rw [stokesCornerPressure, stokesCornerPressure, hr, hθ, Real.mul_rpow ht.le hR.le, mul_assoc]
  · rw [stokesCornerStream, stokesCornerStream, hr, hθ, Real.mul_rpow ht.le hR.le, mul_assoc]

/-- A velocity with exponent in `(0,1)` is nonzero on every positive-radius point
of the bisector. -/
theorem stokesCornerVelocity_bisector_nonzero {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {r : ℝ} (hr : 0 < r) : stokesCornerVelocity α (point r 0) ≠ 0 := by
  have hθ : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hval : stokesCornerVelocity α (point r 0) 1 =
      -(r ^ α * ((α + 1) * stokesCornerAngular α 0)) := by
    rw [stokesCornerVelocity, cornerSeparated_polar _ _ hr hθ]
    simp only [stokesCornerVelocityAngular, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      (radial_coords 0).2, (tangential_coords 0).2, Real.sin_zero, Real.cos_zero,
      mul_zero, mul_one, zero_sub, mul_neg]
  have hp : 0 < r ^ α * ((α + 1) * stokesCornerAngular α 0) :=
    mul_pos (Real.rpow_pos_of_pos hr _)
      (mul_pos (by linarith) (stokesCornerAngular_zero_pos hα hα₁))
  intro hz
  have h := congrArg (fun v : V ↦ v 1) hz
  change stokesCornerVelocity α (point r 0) 1 = 0 at h
  rw [hval] at h
  linarith

/-- **Remark 3.10** of [elman2014finite]. The (3pi/2) wedge has a nontrivial
separated no-slip Stokes mode of sublinear velocity exponent. -/
theorem remark_3_10_stokesCornerMode :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 5 / 9 ∧ Real.sin (2 * β * α) = α ∧
      StokesEquations stokesCornerWedge (stokesCornerVelocity α) (stokesCornerPressure α) 0 ∧
      (∀ r : ℝ, 0 < r →
        stokesCornerVelocity α (point r (-β)) = 0 ∧ stokesCornerVelocity α (point r β) = 0) ∧
      (∃ x ∈ stokesCornerWedge, stokesCornerVelocity α x ≠ 0) := by
  obtain ⟨α, hlo, hhi, hroot⟩ := stokesCornerExponent_exists
  have hθ : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨α, hlo, hhi, hroot, stokesCornerMode_stokesEquations α,
    fun _ hr ↦ stokesCornerVelocity_noSlip hroot hr, point 1 0,
    stokesCornerWedge_mem_polar zero_lt_one hθ, ?_⟩
  exact stokesCornerVelocity_bisector_nonzero (by linarith) (by linarith) zero_lt_one

/-- Away from the logarithm's slit, all three fields are smooth, including
at positive-radius points of the two wedge walls. -/
theorem stokesCornerMode_contDiffAt_of_slit (α : ℝ) {x : V}
    (hx : Complex.orthonormalBasisOneI.repr.symm x ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (stokesCornerVelocity α) x ∧
      ContDiffAt ℝ ∞ (stokesCornerPressure α) x ∧
      ContDiffAt ℝ ∞ (stokesCornerStream α) x :=
  ⟨contDiffAt_cornerSeparated (contDiff_cornerVelocityAngular α) α hx,
    contDiffAt_cornerSeparated (contDiff_cornerPressureAngular α) (α - 1) hx,
    contDiffAt_cornerSeparated (contDiff_cornerAngular α) (α + 1) hx⟩

private theorem stokesCornerFDeriv_scale (α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    fderiv ℝ (stokesCornerVelocity α) (point r θ) =
      r ^ (α - 1) • fderiv ℝ (stokesCornerVelocity α) (point 1 θ) := by
  let A := stokesCornerVelocityAngular α
  let f := stokesCornerVelocity α
  let D := fderiv ℝ f (point r θ)
  let D₁ := fderiv ℝ f (point 1 θ)
  have hA : ContDiff ℝ 1 A := (contDiff_cornerVelocityAngular α).of_le (by simp)
  have hder := hasDerivAt_cornerVelocityAngular α θ
  have hR : D (stokesCornerRadial θ) = r ^ (α - 1) • D₁ (stokesCornerRadial θ) := by
    change fderiv ℝ (separated α A) (point r θ) (stokesCornerRadial θ) =
      r ^ (α - 1) • fderiv ℝ (separated α A) (point 1 θ) (stokesCornerRadial θ)
    rw [fderiv_separated_radial α hA hr hθ, fderiv_separated_radial α hA zero_lt_one hθ,
      Real.one_rpow, mul_one, smul_smul, mul_comm α]
  have hT : D (cornerTangential θ) = r ^ (α - 1) • D₁ (cornerTangential θ) := by
    change fderiv ℝ (separated α A) (point r θ) (cornerTangential θ) =
      r ^ (α - 1) • fderiv ℝ (separated α A) (point 1 θ) (cornerTangential θ)
    rw [fderiv_separated_tangential α hA hr hθ hder,
      fderiv_separated_tangential α hA zero_lt_one hθ hder, Real.one_rpow, one_smul]
  change D = r ^ (α - 1) • D₁
  have hlin : D.toLinearMap = (r ^ (α - 1) • D₁).toLinearMap := by
    apply Module.Basis.ext (OrthonormalBasis.toBasis frame)
    intro i
    fin_cases i
    · change D (frame 0) = r ^ (α - 1) • D₁ (frame 0)
      rw [(frame_eq_radialTangential θ).1]
      simp only [map_sub, map_smul, hR, hT, smul_sub, smul_smul]
      rw [mul_comm (Real.cos θ), mul_comm (Real.sin θ)]
    · change D (frame 1) = r ^ (α - 1) • D₁ (frame 1)
      rw [(frame_eq_radialTangential θ).2]
      simp only [map_add, map_smul, hR, hT, smul_add, smul_smul]
      rw [mul_comm (Real.sin θ), mul_comm (Real.cos θ)]
  exact ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hlin v

/-- The separated velocity and pressure satisfy uniform radial bounds up to
the two real wedge rays. The derivative bound uses the physical operator norm. -/
theorem stokesCornerMode_radial_bounds (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ stokesCornerWedge,
      ‖stokesCornerVelocity α x‖ ≤ C * ‖x‖ ^ α ∧
      ‖fderiv ℝ (stokesCornerVelocity α) x‖ ≤ C * ‖x‖ ^ (α - 1) ∧
      ‖stokesCornerPressure α x‖ ≤ C * ‖x‖ ^ (α - 1) := by
  let H (θ : ℝ) := ‖stokesCornerVelocity α (point 1 θ)‖ +
    ‖fderiv ℝ (stokesCornerVelocity α) (point 1 θ)‖ + ‖stokesCornerPressure α (point 1 θ)‖
  have hβ : 0 < β := by linarith [Real.pi_pos]
  have hinterval (θ : ℝ) (hθ : θ ∈ Icc (-β) β) : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hcont : ContinuousOn H (Icc (-β) β) := by
    intro θ hθ
    have hz := (cornerPolar_coordinates zero_lt_one (hinterval θ hθ)).2.2
    obtain ⟨hu, hp, _⟩ := stokesCornerMode_contDiffAt_of_slit α hz
    have he := (Curvilinear.hasDerivAt_polarPoint_snd frame 1 θ).continuousAt
    have hu₁ := (hu.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).fderiv_right (m := 1) le_rfl
    have hh : ContinuousAt H θ :=
      (((hu.continuousAt.comp he).norm.add (hu₁.continuousAt.comp he).norm).add
        (hp.continuousAt.comp he).norm)
    exact hh.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hC₀ : 0 ≤ C := (show 0 ≤ H 0 by dsimp only [H]; positivity).trans
    (hC ⟨0, ⟨(neg_nonpos.mpr hβ.le), hβ.le⟩, rfl⟩)
  refine ⟨C, hC₀, fun x hx ↦ ?_⟩
  let r := cornerRadius x
  let θ := cornerAngle x
  have hθ : θ ∈ Icc (-β) β := Ioo_subset_Icc_self hx.2
  have hr : 0 < r := cornerRadius_pos hx.1
  have hre : r = ‖x‖ := cornerCoordinates.norm_map x
  have hpoint : point r θ = x := cornerPoint_coordinates x
  have hu : stokesCornerVelocity α x = r ^ α • stokesCornerVelocity α (point 1 θ) := by
    rw [← hpoint, stokesCornerVelocity, cornerSeparated_polar _ _ hr (hinterval θ hθ),
      stokesCornerVelocity, cornerSeparated_polar _ _ zero_lt_one (hinterval θ hθ),
      Real.one_rpow, one_smul]
  have hd := stokesCornerFDeriv_scale α hr (hinterval θ hθ)
  rw [hpoint] at hd
  have hp : stokesCornerPressure α x = r ^ (α - 1) • stokesCornerPressure α (point 1 θ) := by
    change separated (α - 1) (stokesCornerPressureAngular α) x =
      r ^ (α - 1) • separated (α - 1) (stokesCornerPressureAngular α) (point 1 θ)
    rw [← hpoint, separated, cornerSeparated_polar _ _ hr (hinterval θ hθ),
      separated, cornerSeparated_polar _ _ zero_lt_one (hinterval θ hθ),
      Real.one_rpow, one_smul]
  have hh : H θ ≤ C := hC ⟨θ, hθ, rfl⟩
  have hm (z : ℝ) (hz : z ≤ C) (q : ℝ) : r ^ q * z ≤ C * ‖x‖ ^ q := by
    rw [← hre, mul_comm C]
    exact mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr.le _)
  rw [hu, hd, hp, norm_smul, norm_smul, norm_smul]
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  dsimp only [H] at hh
  have hu₀ := norm_nonneg (stokesCornerVelocity α (point 1 θ))
  have hd₀ := norm_nonneg (fderiv ℝ (stokesCornerVelocity α) (point 1 θ))
  have hp₀ := norm_nonneg (stokesCornerPressure α (point 1 θ))
  refine ⟨hm _ ?_ α, hm _ ?_ (α - 1), hm _ ?_ (α - 1)⟩ <;> linarith

end

end ElmanSilvesterWathen.Chapter03
