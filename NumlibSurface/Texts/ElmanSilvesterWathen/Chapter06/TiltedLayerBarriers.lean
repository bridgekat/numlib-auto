/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Calculus.LaplacianLocalMax
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01

/-!
# Elman, Silvester and Wathen, Chapter 6: Physical elliptic barriers for the tilted jump

The two exponential barriers use the exact streamline coordinate of Example 6.1.3. The horizontal
and vertical outflow barriers solve the full elliptic equation. Comparison on an open subset uses
compact positive superlevels and permits isolated discontinuities of boundary values. This material
accompanies Chapter 6 of [elman2014finite].
-/

open Filter Set TopologicalSpace
open scoped InnerProductSpace Laplacian Topology

namespace ElmanSilvesterWathen.Chapter06

open InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "L[" ε "]" => convectionDiffusionOperator ε example_6_1_3.wind

/-- The physical affine defining function of the inflow jump streamline. -/
def tiltedLayerCoordinate (x : V) : ℝ :=
  tiltedStreamlineCoordinate x + 1

/-- An interior barrier with signed transverse decay from the jump. -/
def tiltedLayerSideBarrier (ε σ : ℝ) (x : V) : ℝ :=
  Real.exp (16 * (x 1 + 1) - σ * tiltedLayerCoordinate x / Real.sqrt ε)

/-- The exact layer attached to the horizontal outflow. -/
def tiltedLayerTopBarrier (ε : ℝ) (x : V) : ℝ :=
  Real.exp ((x 1 - 1) * (Real.sqrt 3 / 2) / ε)

/-- The exact layer attached to the left outflow. -/
def tiltedLayerLeftBarrier (ε : ℝ) (x : V) : ℝ :=
  Real.exp ((x 0 + 1) * (-(1 / 2)) / ε)

/-- A positive affine test on the square with strictly positive drift. -/
def tiltedLayerStrictTest (x : V) : ℝ := x 1 + 2

private def coord (i : Fin 2) : V →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem coord_basis (i j : Fin 2) :
    coord i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [coord, EuclideanSpace.single, h]

private def affineLinear (a b : ℝ) : V →L[ℝ] ℝ := a • coord 0 + b • coord 1

private def affineExp (a b c : ℝ) (x : V) : ℝ :=
  Real.exp (affineLinear a b x + c)

private theorem affineExp_regular (a b c : ℝ) : ContDiff ℝ 2 (affineExp a b c) :=
  ((affineLinear a b).contDiff.add contDiff_const).exp

private theorem affineExp_fderiv (a b c : ℝ) (x : V) :
    fderiv ℝ (affineExp a b c) x = affineExp a b c x • affineLinear a b := by
  exact (((affineLinear a b).hasFDerivAt (x := x)).add_const c).exp.fderiv

private theorem affineExp_laplacian (a b c : ℝ) (x : V) :
    Δ (affineExp a b c) x = (a ^ 2 + b ^ 2) * affineExp a b c x := by
  have h (i : Fin 2) :
      (fun y => fderiv ℝ (affineExp a b c) y (EuclideanSpace.single i 1)) =
        fun y => affineExp a b c y * affineLinear a b (EuclideanSpace.single i 1) := by
    funext y
    rw [affineExp_fderiv, smul_apply, smul_eq_mul]
  have hd (i : Fin 2) :
      fderiv ℝ (fun y => affineExp a b c y * affineLinear a b (EuclideanSpace.single i 1)) x =
        affineLinear a b (EuclideanSpace.single i 1) •
          (affineExp a b c x • affineLinear a b) := by
    exact (((affineExp_regular a b c).differentiable (by norm_num) x).hasFDerivAt.mul_const
      (affineLinear a b (EuclideanSpace.single i 1))).fderiv.trans
        (congrArg (fun T : V →L[ℝ] ℝ => affineLinear a b (EuclideanSpace.single i 1) • T)
          (affineExp_fderiv a b c x))
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv (⊤ : Opens V)
      (affineExp_regular a b c).contDiffOn (by simp), Fin.sum_univ_two, h 0, h 1, hd 0, hd 1]
  simp [affineLinear, coord_basis]
  ring

private theorem affineExp_operator (ε a b c : ℝ) (x : V) :
    L[ε] (affineExp a b c) x =
      (-ε * (a ^ 2 + b ^ 2) - a / 2 + (Real.sqrt 3 / 2) * b) * affineExp a b c x := by
  rw [convectionDiffusionOperator, affineExp_laplacian, classicalConvection, real_inner_comm,
    inner_gradient_left, affineExp_fderiv, smul_apply, smul_eq_mul]
  change -ε * ((a ^ 2 + b ^ 2) * affineExp a b c x) +
      affineExp a b c x * (a * (-(1 / 2)) + b * (Real.sqrt 3 / 2)) = _
  ring

/-- The full tilted convection–diffusion operator on an exponential with
a physical affine exponent. -/
theorem tiltedLayer_affineExp_operator (ε a b c : ℝ) (x : V) :
    L[ε] (fun y : V => Real.exp (a * y 0 + b * y 1 + c)) x =
      (-ε * (a ^ 2 + b ^ 2) - a / 2 + (Real.sqrt 3 / 2) * b) *
        Real.exp (a * x 0 + b * x 1 + c) :=
  affineExp_operator ε a b c x

private theorem sideBarrier_affine (ε σ : ℝ) :
    tiltedLayerSideBarrier ε σ =
      affineExp (-σ * Real.sqrt 3 / Real.sqrt ε) (16 - σ / Real.sqrt ε)
        (16 - σ / Real.sqrt ε) := by
  funext x
  unfold tiltedLayerSideBarrier tiltedLayerCoordinate tiltedStreamlineCoordinate affineExp
  congr 1
  change _ = (-σ * Real.sqrt 3 / Real.sqrt ε) * x 0 +
    (16 - σ / Real.sqrt ε) * x 1 + (16 - σ / Real.sqrt ε)
  ring

private theorem topBarrier_affine (ε : ℝ) :
    tiltedLayerTopBarrier ε = affineExp 0 (Real.sqrt 3 / 2 / ε) (-(Real.sqrt 3 / 2 / ε)) := by
  funext x
  unfold tiltedLayerTopBarrier affineExp
  congr 1
  change _ = 0 * x 0 + (Real.sqrt 3 / 2 / ε) * x 1 - Real.sqrt 3 / 2 / ε
  ring

private theorem leftBarrier_affine (ε : ℝ) :
    tiltedLayerLeftBarrier ε = affineExp (-(1 / 2) / ε) 0 (-(1 / 2) / ε) := by
  funext x
  unfold tiltedLayerLeftBarrier affineExp
  congr 1
  change _ = (-(1 / 2) / ε) * x 0 + 0 * x 1 + (-(1 / 2) / ε)
  ring

/-- All three barrier families are smooth in the physical plane. -/
theorem tiltedLayerBarriers_regular (ε σ : ℝ) :
    ContDiff ℝ 2 (tiltedLayerSideBarrier ε σ) ∧
    ContDiff ℝ 2 (tiltedLayerTopBarrier ε) ∧ ContDiff ℝ 2 (tiltedLayerLeftBarrier ε) := by
  rw [sideBarrier_affine, topBarrier_affine, leftBarrier_affine]
  exact ⟨affineExp_regular _ _ _, affineExp_regular _ _ _, affineExp_regular _ _ _⟩

/-- The full operator, including both second derivatives, on either side barrier. -/
theorem tiltedLayerSideBarrier_operator {ε σ : ℝ} (hε : 0 < ε) (hσ : σ ^ 2 = 1)
    (x : V) :
    L[ε] (tiltedLayerSideBarrier ε σ) x =
      (8 * Real.sqrt 3 - 4 - 256 * ε + 32 * σ * Real.sqrt ε) *
        tiltedLayerSideBarrier ε σ x := by
  rw [sideBarrier_affine, affineExp_operator]
  congr 1
  let d := Real.sqrt ε
  have hd : d ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hd₂ : d ^ 2 = ε := Real.sq_sqrt hε.le
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : ε * ((-σ * Real.sqrt 3 / d) ^ 2 + (16 - σ / d) ^ 2) =
      4 + 256 * ε - 32 * σ * d := by
    calc
      _ = (-σ * Real.sqrt 3) ^ 2 + (16 * d - σ) ^ 2 := by
        rw [← hd₂]
        field_simp
      _ = _ := by
        ring_nf
        rw [hσ, hd₂, h₃]
        ring
  have hdrift :
      -(-σ * Real.sqrt 3 / d) / 2 + (Real.sqrt 3 / 2) * (16 - σ / d) = 8 * Real.sqrt 3 := by
    ring
  change -ε * ((-σ * Real.sqrt 3 / d) ^ 2 + (16 - σ / d) ^ 2) -
    (-σ * Real.sqrt 3 / d) / 2 + (Real.sqrt 3 / 2) * (16 - σ / d) = _
  linarith only [hdiff, hdrift]

/-- For the explicit small-diffusion threshold both signed barriers are supersolutions. -/
theorem tiltedLayerSideBarrier_supersolution {ε σ : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64)
    (hσ : σ = -1 ∨ σ = 1) (x : V) : 0 ≤ L[ε] (tiltedLayerSideBarrier ε σ) x := by
  have hs : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rw [tiltedLayerSideBarrier_operator hε hs]
  apply mul_nonneg _ (Real.exp_pos _).le
  have hh : Real.sqrt ε ≤ 1 / 8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt hε.le]
    norm_num
    exact hes
  have h₃ : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rcases hσ with h | h <;> rw [h] <;> linarith [Real.sqrt_nonneg ε]

/-- Both outflow barriers are exact solutions of the full elliptic equation. -/
theorem tiltedLayerOutflowBarriers_operator {ε : ℝ} (hε : 0 < ε) (x : V) :
    L[ε] (tiltedLayerTopBarrier ε) x = 0 ∧ L[ε] (tiltedLayerLeftBarrier ε) x = 0 := by
  rw [topBarrier_affine, leftBarrier_affine, affineExp_operator, affineExp_operator]
  constructor <;> apply mul_eq_zero.mpr <;> left <;> field_simp <;> ring

private theorem convection_eq_fderiv (w : V → V) (u : V → ℝ) (x : V) :
    classicalConvection w u x = fderiv ℝ u x (w x) := by
  rw [classicalConvection, real_inner_comm, inner_gradient_left]

/-- The full physical operator is additive on locally twice differentiable functions. -/
theorem tiltedLayerOperator_add {ε : ℝ} {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L[ε] (u + v) x = L[ε] u x + L[ε] v x := by
  simp only [convectionDiffusionOperator, convection_eq_fderiv, hu.laplacian_add hv,
    fderiv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)), add_apply]
  ring

/-- The full physical operator respects subtraction. -/
theorem tiltedLayerOperator_sub {ε : ℝ} {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L[ε] (u - v) x = L[ε] u x - L[ε] v x := by
  simp only [convectionDiffusionOperator, convection_eq_fderiv, hu.laplacian_sub hv,
    fderiv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)), sub_apply]
  ring

/-- Scaling a locally twice differentiable function scales the full operator. -/
theorem tiltedLayerOperator_smul (a ε : ℝ) {u : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) : L[ε] (a • u) x = a * L[ε] u x := by
  simp only [convectionDiffusionOperator, convection_eq_fderiv, laplacian_smul a hu,
    fderiv_const_smul (hu.differentiableAt (by norm_num)), smul_apply, smul_eq_mul]
  ring

/-- Constants solve the homogeneous full elliptic equation. -/
theorem tiltedLayerOperator_const (ε a : ℝ) (x : V) :
    L[ε] (fun _ => a) x = 0 := by
  simp [convectionDiffusionOperator, convection_eq_fderiv]

/-- The affine comparison test is smooth. -/
theorem tiltedLayerStrictTest_regular : ContDiff ℝ 2 tiltedLayerStrictTest :=
  (coord 1).contDiff.add contDiff_const

/-- The affine strict comparison test has strictly positive drift and zero Laplacian. -/
theorem tiltedLayerStrictTest_operator (ε : ℝ) (x : V) :
    L[ε] tiltedLayerStrictTest x = Real.sqrt 3 / 2 := by
  have hD (y : V) : fderiv ℝ tiltedLayerStrictTest y = coord 1 :=
    (((coord 1).hasFDerivAt (x := y)).add_const 2).fderiv
  have hΔ : Δ tiltedLayerStrictTest x = 0 := by
    rw [Elliptic.laplacian_eq_sum_fderiv_fderiv (⊤ : Opens V)
      tiltedLayerStrictTest_regular.contDiffOn (by simp)]
    simp [hD]
  rw [convectionDiffusionOperator, hΔ, convection_eq_fderiv, hD, mul_zero, zero_add]
  rfl

/-- A strict classical comparison on an open bounded set with one-sided
boundary control. Boundary values of the subsolution may be discontinuous. -/
theorem tiltedLayer_strictComparison {ε : ℝ} (hε : 0 < ε) {U : Set V}
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U) {f : V → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hstrict : ∀ x ∈ U, L[ε] f x < 0)
    (hboundary : ∀ y ∈ closure U, y ∉ U → ∀ᶠ x in 𝓝[U] y, f x ≤ 0) :
    ∀ x ∈ U, f x ≤ 0 := by
  intro x hx
  by_contra! hp
  let S := {y ∈ U | f x ≤ f y}
  have hxS : x ∈ S := ⟨hx, le_rfl⟩
  have hsub : S ⊆ U := fun _ hy => hy.1
  have hclosed : closure S ⊆ U := by
    intro y hy
    by_contra hn
    have hyU := closure_mono hsub hy
    have he : {z | z ∈ U → f z ≤ 0} ∈ 𝓝 y :=
      eventually_nhdsWithin_iff.1 (hboundary y hyU hn)
    obtain ⟨z, hz, hzS⟩ := mem_closure_iff_nhds.1 hy _ he
    exact hp.not_ge (hzS.2.trans (hz hzS.1))
  obtain ⟨z, hz, hzmax⟩ := (hbounded.subset hsub).isCompact_closure.exists_isMaxOn
    ⟨x, subset_closure hxS⟩ (hf.continuousOn.mono hclosed)
  have hloc : IsLocalMax f z := by
    filter_upwards [hU.mem_nhds (hclosed hz)] with y hy
    by_cases hyS : y ∈ S
    · exact hzmax (subset_closure hyS)
    · have hyx : ¬ f x ≤ f y := fun h => hyS ⟨hy, h⟩
      exact (lt_of_not_ge hyx).le.trans (hzmax (subset_closure hxS))
  have hΔ := hloc.laplacian_nonpos (hf.contDiffAt (hU.mem_nhds (hclosed hz)))
  have hne := hstrict z (hclosed hz)
  rw [convectionDiffusionOperator, convection_eq_fderiv, hloc.fderiv_eq_zero,
    zero_apply, add_zero] at hne
  exact hne.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) hΔ)

end

end ElmanSilvesterWathen.Chapter06
