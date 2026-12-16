/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.CharacteristicWeakSolution
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.MixedWeakComparison

/-!
# Elman, Silvester and Wathen, Chapter 6: Barriers for the characteristic layers of Example 6.1.2

The coordinate $s$ is distance from the left wall, and $t$ is distance from the inflow. Both range
from zero to two. The defect $1-u$ obeys the same full elliptic equation and has zero inflow and
homogeneous outflow derivative. This material accompanies Chapter 6 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter06

open Filter Set
open scoped Topology

noncomputable section

/-- The full stationary convection–diffusion operator for a vertical wind
in horizontal distance and downstream distance coordinates. -/
def characteristicEllipticOperator (ε : ℝ) (w : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  -ε * (deriv (deriv (fun x => u x t)) s + deriv (deriv (u s)) t) +
    w s * deriv (u s) t

private theorem secondDerivative_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hf : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y h₁ h₂
    exact le_antisymm h₁ h₂
  have hz := he.deriv.deriv_eq
  simp at hz
  linarith

private theorem deriv_nonneg_of_isMaxOn_right {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (h : IsMaxOn f (Icc a b) b) (hf : DifferentiableAt ℝ f b) :
    0 ≤ deriv f b := by
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset ⟨hab.le, le_rfl⟩ ⟨le_rfl, hab.le⟩)
  have he := h.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hf.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hcone
  change (a - b) * deriv f b ≤ 0 at he
  exact nonneg_of_mul_nonpos_right he (sub_neg.mpr hab)

private theorem localMax_of_isMaxOn_Icc {f : ℝ → ℝ} {a b z : ℝ} (h : IsMaxOn f (Icc a b) z)
    (hz : z ∈ Ioo a b) : IsLocalMax f z := by
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy
  exact h hy

set_option maxHeartbeats 1200000 in
-- An interior positive maximum contradicts the elliptic sign, and the top has a one-sided test.
/-- A strict classical comparison principle for a rectangular strip. The left,
right and lower boundaries have a sign condition. A positive maximum on the
upper boundary is excluded by an inward increase or by its prescribed sign. -/
theorem characteristicElliptic_nonpos {ε a b : ℝ} (hε : 0 < ε) (hab : a < b)
    (w : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f))
    (hdt : ∀ s ∈ Ioo (0 : ℝ) 2, DifferentiableAt ℝ (f s) b)
    (hleft : ∀ t ∈ Icc a b, f 0 t ≤ 0) (hright : ∀ t ∈ Icc a b, f 2 t ≤ 0)
    (hbottom : ∀ s ∈ Icc (0 : ℝ) 2, f s a ≤ 0)
    (htop : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < f s b → deriv (f s) b < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ t ∈ Ioo a b,
      0 < f s t → characteristicEllipticOperator ε w f s t < 0) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc a b, f s t ≤ 0 := by
  intro s hs t ht
  let box := Icc (0 : ℝ) 2 ×ˢ Icc a b
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show box.Nonempty from ⟨(s, t), hs, ht⟩) hc.continuousOn
  obtain ⟨x, y⟩ := q
  rcases hq with ⟨hx, hy⟩
  change x ∈ Icc (0 : ℝ) 2 at hx
  change y ∈ Icc a b at hy
  have hcompare : f s t ≤ f x y := hmax (show (s, t) ∈ box from ⟨hs, ht⟩)
  by_contra! hpos
  have hp : 0 < f x y := hpos.trans_le hcompare
  have hxlo : 0 < x := lt_of_le_of_ne hx.1 (fun h => hp.not_ge (h ▸ hleft y hy))
  have hxhi : x < 2 := lt_of_le_of_ne hx.2 (fun h => hp.not_ge (h ▸ hright y hy))
  have hylo : a < y := lt_of_le_of_ne hy.1 (fun h => hp.not_ge (h ▸ hbottom x hx))
  have hxmax : IsMaxOn (fun z => f z y) (Icc (0 : ℝ) 2) x :=
    fun z hz => hmax (show (z, y) ∈ box from ⟨hz, hy⟩)
  have hymax : IsMaxOn (f x) (Icc a b) y :=
    fun z hz => hmax (show (x, z) ∈ box from ⟨hx, hz⟩)
  rcases hy.2.lt_or_eq with hyhi | rfl
  · have hxl := localMax_of_isMaxOn_Icc hxmax ⟨hxlo, hxhi⟩
    have hyl := localMax_of_isMaxOn_Icc hymax ⟨hylo, hyhi⟩
    have hxC : Continuous (fun z => f z y) := hc.comp (continuous_id.prodMk continuous_const)
    have hyC : Continuous (f x) := hc.comp (continuous_const.prodMk continuous_id)
    have hx₂ := secondDerivative_nonpos_of_isLocalMax hxl hxC.continuousAt
    have hy₂ := secondDerivative_nonpos_of_isLocalMax hyl hyC.continuousAt
    have hd := heq x ⟨hxlo, hxhi⟩ y ⟨hylo, hyhi⟩ hp
    rw [characteristicEllipticOperator, hyl.deriv_eq_zero, mul_zero, add_zero] at hd
    exact hd.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) (add_nonpos hx₂ hy₂))
  · exact (htop x ⟨hxlo, hxhi⟩ hp).not_ge
      (deriv_nonneg_of_isMaxOn_right hab hymax (hdt x ⟨hxlo, hxhi⟩))

/-- Regularity used for pointwise comparison with the full elliptic operator.
The function is continuous and has twice continuously differentiable coordinate slices. -/
structure CharacteristicEllipticRegular (u : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (Function.uncurry u)
  horizontal : ∀ t, ContDiff ℝ 2 (fun s => u s t)
  downstream : ∀ s, ContDiff ℝ 2 (u s)

private theorem CharacteristicEllipticRegular.sub {f g : ℝ → ℝ → ℝ}
    (hf : CharacteristicEllipticRegular f) (hg : CharacteristicEllipticRegular g) :
    CharacteristicEllipticRegular (fun s t => f s t - g s t) :=
  ⟨hf.continuous.sub hg.continuous, fun t => (hf.horizontal t).sub (hg.horizontal t),
    fun s => (hf.downstream s).sub (hg.downstream s)⟩

private theorem CharacteristicEllipticRegular.add {f g : ℝ → ℝ → ℝ}
    (hf : CharacteristicEllipticRegular f) (hg : CharacteristicEllipticRegular g) :
    CharacteristicEllipticRegular (fun s t => f s t + g s t) :=
  ⟨hf.continuous.add hg.continuous, fun t => (hf.horizontal t).add (hg.horizontal t),
    fun s => (hf.downstream s).add (hg.downstream s)⟩

private theorem deriv_sub_contDiff_two {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (fun x => f x - g x) = fun x => deriv f x - deriv g x := by
  funext x
  exact deriv_sub (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)

private theorem second_sub_contDiff_two {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun y => f y - g y)) x = deriv (deriv f) x - deriv (deriv g) x := by
  rw [deriv_sub_contDiff_two hf hg]
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdg : ContDiff ℝ 1 (deriv g) := hg.deriv'
  exact deriv_sub (hdf.differentiable (by decide) x) (hdg.differentiable (by decide) x)

private theorem ellipticOperator_sub {ε : ℝ} {w : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : CharacteristicEllipticRegular f) (hg : CharacteristicEllipticRegular g) (s t : ℝ) :
    characteristicEllipticOperator ε w (fun x y => f x y - g x y) s t =
      characteristicEllipticOperator ε w f s t - characteristicEllipticOperator ε w g s t := by
  unfold characteristicEllipticOperator
  rw [second_sub_contDiff_two (hf.horizontal t) (hg.horizontal t) s,
    second_sub_contDiff_two (hf.downstream s) (hg.downstream s) t,
    deriv_sub_contDiff_two (hf.downstream s) (hg.downstream s)]
  ring

private theorem ellipticOperator_add {ε : ℝ} {w : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : CharacteristicEllipticRegular f) (hg : CharacteristicEllipticRegular g) (s t : ℝ) :
    characteristicEllipticOperator ε w (fun x y => f x y + g x y) s t =
      characteristicEllipticOperator ε w f s t + characteristicEllipticOperator ε w g s t := by
  have deriv_add' (f₁ f₂ : ℝ → ℝ) (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) :
      deriv (fun z => f₁ z + f₂ z) = fun z => deriv f₁ z + deriv f₂ z := by
    funext z
    exact deriv_add (h₁.differentiable (by decide) z) (h₂.differentiable (by decide) z)
  have deriv₂_add' (f₁ f₂ : ℝ → ℝ) (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (z : ℝ) :
      deriv (deriv (fun p => f₁ p + f₂ p)) z = deriv (deriv f₁) z + deriv (deriv f₂) z := by
    rw [deriv_add' f₁ f₂ h₁ h₂]
    have hd₁ : ContDiff ℝ 1 (deriv f₁) := h₁.deriv'
    have hd₂ : ContDiff ℝ 1 (deriv f₂) := h₂.deriv'
    exact deriv_add (hd₁.differentiable (by decide) z) (hd₂.differentiable (by decide) z)
  unfold characteristicEllipticOperator
  rw [deriv₂_add' _ _ (hf.horizontal t) (hg.horizontal t) s,
    deriv₂_add' _ _ (hf.downstream s) (hg.downstream s) t,
    deriv_add' _ _ (hf.downstream s) (hg.downstream s)]
  ring

private def layerExp (p q c s t : ℝ) : ℝ := Real.exp (p * s + q * t + c)

private theorem layerExp_regular (p q c : ℝ) : CharacteristicEllipticRegular (layerExp p q c) := by
  constructor
  · unfold layerExp Function.uncurry
    fun_prop
  · intro t
    unfold layerExp
    fun_prop
  · intro s
    unfold layerExp
    fun_prop

private theorem deriv_exp_affine (p q x : ℝ) :
    deriv (fun z => Real.exp (p * z + q)) x = p * Real.exp (p * x + q) := by
  have h := (((hasDerivAt_id x).const_mul p).add_const q).exp
  simpa only [id_eq, mul_one, mul_comm] using h.deriv

private theorem layerExp_horizontal (p q c s t : ℝ) :
    deriv (fun z => layerExp p q c z t) s = p * layerExp p q c s t := by
  simp only [layerExp, add_assoc, deriv_exp_affine]

private theorem layerExp_downstream (p q c s t : ℝ) :
    deriv (layerExp p q c s) t = q * layerExp p q c s t := by
  have h : layerExp p q c s = fun z => Real.exp (q * z + (p * s + c)) := by
    funext z
    unfold layerExp
    congr 1
    ring
  rw [h, deriv_exp_affine]

private theorem layerExp_operator (ε : ℝ) (w : ℝ → ℝ) (p q c s t : ℝ) :
    characteristicEllipticOperator ε w (layerExp p q c) s t =
      (-ε * (p ^ 2 + q ^ 2) + w s * q) * layerExp p q c s t := by
  have hx : deriv (fun z => layerExp p q c z t) = fun z => p * layerExp p q c z t :=
    funext fun z => layerExp_horizontal p q c z t
  have hy : deriv (layerExp p q c s) = fun z => q * layerExp p q c s z :=
    funext fun z => layerExp_downstream p q c s z
  rw [characteristicEllipticOperator, hx, hy, deriv_const_mul, deriv_const_mul,
    layerExp_horizontal, layerExp_downstream]
  · ring
  · exact ((layerExp_regular p q c).downstream s).differentiable (by decide) t
  · exact ((layerExp_regular p q c).horizontal t).differentiable (by decide) s

private theorem affineTime_regular (c : ℝ) :
    CharacteristicEllipticRegular (fun _ t => c * t) := by
  constructor
  · unfold Function.uncurry
    fun_prop
  · intro t
    fun_prop
  · intro s
    fun_prop

private theorem affineTime_deriv (c : ℝ) : deriv (fun t : ℝ => c * t) = fun _ => c := by
  funext t
  simp

private theorem affineTime_operator (ε : ℝ) (w : ℝ → ℝ) (c s t : ℝ) :
    characteristicEllipticOperator ε w (fun _ z => c * z) s t = w s * c := by
  have hz : deriv (fun _ : ℝ => c * t) = fun _ => 0 := by
    funext x
    simp
  simp [characteristicEllipticOperator, hz]

private theorem zeroLayer_regular : CharacteristicEllipticRegular (fun _ _ => 0) := by
  constructor
  · unfold Function.uncurry
    fun_prop
  · intro t
    fun_prop
  · intro s
    fun_prop

/-- A classical elliptic defect with nonnegative wall and inlet values stays
nonnegative under positive vertical wind and homogeneous Neumann outflow. -/
theorem characteristicElliptic_nonneg_of_data {ε : ℝ} (hε : 0 < ε)
    (w : ℝ → ℝ) (hw : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < w s)
    (v : ℝ → ℝ → ℝ) (hv : CharacteristicEllipticRegular v)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ v 0 t) (hright : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ v 2 t)
    (hbottom : ∀ s ∈ Icc (0 : ℝ) 2, 0 ≤ v s 0)
    (htop : ∀ s ∈ Ioo (0 : ℝ) 2, deriv (v s) 2 = 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ t ∈ Ioo (0 : ℝ) 2,
      characteristicEllipticOperator ε w v s t = 0) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ v s t := by
  intro s hs t ht
  by_contra! hbad
  let c := -v s t / (2 * (t + 1))
  have ht₀ : 0 ≤ t := ht.1
  have hc : 0 < c := div_pos (neg_pos.mpr hbad) (by positivity)
  let g x y := (0 - v x y) - c * y
  have hg := (zeroLayer_regular.sub hv).sub (affineTime_regular c)
  have h0 (x : ℝ) : DifferentiableAt ℝ (g x) 2 := (hg.downstream x).differentiable (by decide) 2
  have hD (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 2) : deriv (g x) 2 < 0 := by
    change deriv (fun y => (0 - v x y) - c * y) 2 < 0
    rw [deriv_sub_contDiff_two ((zeroLayer_regular.sub hv).downstream x)
      ((affineTime_regular c).downstream x), deriv_sub_contDiff_two
      (zeroLayer_regular.downstream x) (hv.downstream x), affineTime_deriv]
    change deriv (fun _ : ℝ => (0 : ℝ)) 2 - deriv (v x) 2 - c < 0
    simp [htop x hx, hc]
  have hP (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 2) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 2) :
      characteristicEllipticOperator ε w g x y < 0 := by
    rw [ellipticOperator_sub (zeroLayer_regular.sub hv) (affineTime_regular c),
      ellipticOperator_sub zeroLayer_regular hv, affineTime_operator, heq x hx y hy]
    have hz : characteristicEllipticOperator ε w (fun _ _ => 0) x y = 0 := by
      simp [characteristicEllipticOperator, show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 by
        funext a; simp]
    rw [hz, sub_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos (hw x hx) hc)
  have h := characteristicElliptic_nonpos hε (show (0 : ℝ) < 2 by norm_num) w g hg.continuous
    (fun x _ => h0 x)
    (fun y hy => by dsimp [g]; linarith [hleft y hy, mul_nonneg hc.le hy.1])
    (fun y hy => by dsimp [g]; linarith [hright y hy, mul_nonneg hc.le hy.1])
    (fun x hx => by dsimp [g]; linarith [hbottom x hx])
    (fun x hx _ => hD x hx) (fun x hx y hy _ => hP x hx y hy)
    s hs t ht
  have hct : c * (2 * (t + 1)) = -v s t := by
    dsimp [c]
    exact div_mul_cancel₀ _ (by positivity)
  change 0 - v s t - c * t ≤ 0 at h
  nlinarith only [hct, h, hc, ht.1, mul_nonneg hc.le ht.1]

private theorem scale_root_sq {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε * (a / Real.sqrt ε) ^ 2 = a ^ 2 := by
  rw [div_pow, Real.sq_sqrt hε.le]
  field_simp

private def upperLeftExp (ε : ℝ) := layerExp (-1 / Real.sqrt ε) 2 0

private def upperRightExp (ε : ℝ) :=
  layerExp (1 / Real.sqrt ε) 2 (-2 / Real.sqrt ε)

/-- Upper barrier for the physical wall defect, decaying over distance $sqrt{epsilon}$
away from either wall. It has a strictly positive downstream derivative at the outlet. -/
def characteristicEllipticUpper (ε s t : ℝ) : ℝ :=
  upperLeftExp ε s t + upperRightExp ε s t

private theorem characteristicUpper_regular (ε : ℝ) :
    CharacteristicEllipticRegular (characteristicEllipticUpper ε) :=
  (layerExp_regular _ _ _).add (layerExp_regular _ _ _)

private theorem characteristicUpper_dt (ε s t : ℝ) :
    deriv (characteristicEllipticUpper ε s) t = 2 * characteristicEllipticUpper ε s t := by
  change deriv (upperLeftExp ε s + upperRightExp ε s) t = _
  have hL : CharacteristicEllipticRegular (upperLeftExp ε) := layerExp_regular _ _ _
  have hR : CharacteristicEllipticRegular (upperRightExp ε) := layerExp_regular _ _ _
  rw [deriv_add ((hL.downstream s).differentiable (by decide) t)
    ((hR.downstream s).differentiable (by decide) t)]
  simp only [upperLeftExp, upperRightExp, layerExp_downstream, characteristicEllipticUpper]
  ring

private theorem characteristicUpper_operator_pos {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 8)
    {w : ℝ → ℝ} {s : ℝ} (hw : 1 ≤ w s) (t : ℝ) :
    0 < characteristicEllipticOperator ε w (characteristicEllipticUpper ε) s t := by
  change 0 < characteristicEllipticOperator ε w
    (fun x y => upperLeftExp ε x y + upperRightExp ε x y) s t
  have hL : CharacteristicEllipticRegular (upperLeftExp ε) := layerExp_regular _ _ _
  have hR : CharacteristicEllipticRegular (upperRightExp ε) := layerExp_regular _ _ _
  rw [ellipticOperator_add hL hR]
  simp only [upperLeftExp, upperRightExp, layerExp_operator]
  have h₁ := scale_root_sq hε (-1)
  have h₂ := scale_root_sq hε 1
  have hleft : 0 < -ε * ((-1 / Real.sqrt ε) ^ 2 + 2 ^ 2) + w s * 2 := by nlinarith
  have hright : 0 < -ε * ((1 / Real.sqrt ε) ^ 2 + 2 ^ 2) + w s * 2 := by nlinarith
  exact add_pos (mul_pos hleft (Real.exp_pos _)) (mul_pos hright (Real.exp_pos _))

/-- The full classical solution with the stated wall, inflow and outflow data is
bounded above by the characteristic wall barrier, throughout the entire box. -/
theorem characteristicElliptic_defect_le_upper {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 8)
    (w : ℝ → ℝ) (hw : ∀ s ∈ Ioo (0 : ℝ) 2, 1 ≤ w s)
    (v : ℝ → ℝ → ℝ) (hv : CharacteristicEllipticRegular v)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 2, v 0 t ≤ 1) (hright : ∀ t ∈ Icc (0 : ℝ) 2, v 2 t ≤ 1)
    (hbottom : ∀ s ∈ Icc (0 : ℝ) 2, v s 0 ≤ 0)
    (htop : ∀ s ∈ Ioo (0 : ℝ) 2, deriv (v s) 2 = 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ t ∈ Ioo (0 : ℝ) 2,
      characteristicEllipticOperator ε w v s t = 0) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2,
      v s t ≤ characteristicEllipticUpper ε s t := by
  let f s t := v s t - characteristicEllipticUpper ε s t
  have hg := characteristicUpper_regular ε
  have h := hv.sub hg
  have hpos (s t : ℝ) : 0 < characteristicEllipticUpper ε s t :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 1 ≤ characteristicEllipticUpper ε 0 t := by
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    simpa [layerExp, upperLeftExp] using
      (Real.exp_le_exp.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1) :
        Real.exp 0 ≤ Real.exp (2 * t))
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 1 ≤ characteristicEllipticUpper ε 2 t := by
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    have he : (1 / Real.sqrt ε) * 2 + 2 * t + -2 / Real.sqrt ε = 2 * t := by ring
    simp only [upperRightExp, layerExp, he]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by norm_num) ht.1)
  intro s hs t ht
  have hsign := characteristicElliptic_nonpos hε (show (0 : ℝ) < 2 by norm_num) w f h.continuous
    (fun x _ => (h.downstream x).differentiable (by decide) 2)
    (fun y hy => sub_nonpos.mpr ((hleft y hy).trans (hL y hy)))
    (fun y hy => sub_nonpos.mpr ((hright y hy).trans (hR y hy)))
    (fun x hx => sub_nonpos.mpr ((hbottom x hx).trans (hpos x 0).le))
    (fun x hx _ => ?_) (fun x hx y hy _ => ?_) s hs t ht
  · exact sub_nonpos.mp hsign
  · change deriv (fun t => v x t - characteristicEllipticUpper ε x t) 2 < 0
    rw [deriv_sub_contDiff_two (hv.downstream x) (hg.downstream x)]
    change deriv (v x) 2 - deriv (characteristicEllipticUpper ε x) 2 < 0
    rw [htop x hx, characteristicUpper_dt, zero_sub]
    exact neg_neg_of_pos (mul_pos (by norm_num) (hpos x 2))
  · change characteristicEllipticOperator ε w
      (fun x y => v x y - characteristicEllipticUpper ε x y) x y < 0
    rw [ellipticOperator_sub hv hg, heq x hx y hy, zero_sub]
    exact neg_neg_of_pos (characteristicUpper_operator_pos hε hes (hw x hx) y)

private def lowerProfile (p c : ℝ) := layerExp p 0 (c + Real.log (1 / 4 : ℝ))
private def lowerStart := layerExp 0 (-4) (2 + Real.log (1 / 4 : ℝ))
private def lowerEnd := layerExp 0 4 (-6 + Real.log (1 / 4 : ℝ))

private def lowerWallBarrier (p c s t : ℝ) : ℝ :=
  lowerProfile p c s t - lowerStart s t - lowerEnd s t

private theorem lowerProfile_eq (p c s t : ℝ) :
    lowerProfile p c s t = Real.exp (p * s + c) / 4 := by
  unfold lowerProfile layerExp
  rw [zero_mul, add_zero, ← add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
  ring

private theorem lowerStart_eq (s t : ℝ) :
    lowerStart s t = Real.exp (2 - 4 * t) / 4 := by
  unfold lowerStart layerExp
  rw [zero_mul, zero_add, ← add_assoc, show -4 * t + 2 = 2 - 4 * t by ring,
    Real.exp_add, Real.exp_log (by norm_num)]
  ring

private theorem lowerEnd_eq (s t : ℝ) :
    lowerEnd s t = Real.exp (4 * t - 6) / 4 := by
  unfold lowerEnd layerExp
  rw [zero_mul, zero_add, ← add_assoc, show 4 * t + -6 = 4 * t - 6 by ring,
    Real.exp_add, Real.exp_log (by norm_num)]
  ring

private theorem lowerWallBarrier_regular (p c : ℝ) :
    CharacteristicEllipticRegular (lowerWallBarrier p c) :=
  ((layerExp_regular _ _ _).sub (layerExp_regular _ _ _)).sub (layerExp_regular _ _ _)

set_option maxHeartbeats 1500000 in
-- The adverse time derivatives are dominated by transverse diffusion where the barrier is positive.
private theorem lowerWallBarrier_operator_neg {ε p c : ℝ} (hε : ε ≤ 1 / 8)
    (hp : ε * p ^ 2 = 36) {w : ℝ → ℝ} {s t : ℝ} (hw : w s ∈ Icc (1 : ℝ) 2)
    (hv : 0 < lowerWallBarrier p c s t) :
    characteristicEllipticOperator ε w (lowerWallBarrier p c) s t < 0 := by
  let A := lowerProfile p c s t
  let B := lowerStart s t
  let C := lowerEnd s t
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hs₁ : (ε * 16 + 4 * w s) * B ≤ 10 * B :=
    mul_le_mul_of_nonneg_right (by linarith [hw.2]) hB
  have hs₂ : (ε * 16 - 4 * w s) * C ≤ 10 * C :=
    mul_le_mul_of_nonneg_right (by linarith [hw.1]) hC
  have hP : CharacteristicEllipticRegular (lowerProfile p c) := layerExp_regular _ _ _
  have hS : CharacteristicEllipticRegular lowerStart := layerExp_regular _ _ _
  have hE : CharacteristicEllipticRegular lowerEnd := layerExp_regular _ _ _
  unfold lowerWallBarrier
  rw [ellipticOperator_sub (hP.sub hS) hE, ellipticOperator_sub hP hS]
  simp only [lowerProfile, lowerStart, lowerEnd, layerExp_operator]
  change (-ε * (p ^ 2 + 0 ^ 2) + w s * 0) * A -
    (-ε * (0 ^ 2 + (-4) ^ 2) + w s * (-4)) * B -
    (-ε * (0 ^ 2 + 4 ^ 2) + w s * 4) * C < 0
  change 0 < A - B - C at hv
  have hcoef : -ε * (p ^ 2 + 0 ^ 2) + w s * 0 = -36 := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero, neg_mul, neg_inj]
      using hp
  rw [hcoef]
  nlinarith only [hA, hv, hs₁, hs₂]

set_option maxHeartbeats 1200000 in
-- Compare on a downstream strip with nonnegative defect at the two transverse ends.
private theorem lowerWallBarrier_le_defect {ε p c : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 8)
    (hp : ε * p ^ 2 = 36) (hdec : ∀ s ∈ Icc (0 : ℝ) 2, p * s + c ≤ 0)
    (w : ℝ → ℝ) (hw : ∀ s ∈ Ioo (0 : ℝ) 2, w s ∈ Icc (1 : ℝ) 2)
    (v : ℝ → ℝ → ℝ) (hv : CharacteristicEllipticRegular v)
    (hv₀ : ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ v s t)
    (hleft : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), 1 / 4 ≤ v 0 t)
    (hright : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), 1 / 4 ≤ v 2 t)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ t ∈ Ioo (0 : ℝ) 2,
      characteristicEllipticOperator ε w v s t = 0) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), lowerWallBarrier p c s t ≤ v s t := by
  let f s t := lowerWallBarrier p c s t - v s t
  have hB := lowerWallBarrier_regular p c
  have hf := hB.sub hv
  have hA (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (t : ℝ) : lowerProfile p c s t ≤ 1 / 4 := by
    rw [lowerProfile_eq]
    have h := Real.exp_le_exp.mpr (hdec s hs)
    rw [Real.exp_zero] at h
    linarith
  have hside (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (t : ℝ) : lowerWallBarrier p c s t ≤ 1 / 4 := by
    unfold lowerWallBarrier
    have h₁ : 0 ≤ lowerStart s t := (Real.exp_pos _).le
    have h₂ : 0 ≤ lowerEnd s t := (Real.exp_pos _).le
    linarith [hA s hs t]
  have hbot (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : f s (1 / 2) ≤ 0 := by
    have h₁ : 0 ≤ lowerEnd s (1 / 2) := (Real.exp_pos _).le
    have h₂ : lowerStart s (1 / 2) = 1 / 4 := by rw [lowerStart_eq]; norm_num
    have hv' := hv₀ s hs (1 / 2) (by constructor <;> norm_num)
    dsimp [f, lowerWallBarrier]
    linarith [hA s hs (1 / 2)]
  have htop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : f s (3 / 2) ≤ 0 := by
    have h₁ : 0 ≤ lowerStart s (3 / 2) := (Real.exp_pos _).le
    have h₂ : lowerEnd s (3 / 2) = 1 / 4 := by rw [lowerEnd_eq]; norm_num
    have hv' := hv₀ s hs (3 / 2) (by constructor <;> norm_num)
    dsimp [f, lowerWallBarrier]
    linarith [hA s hs (3 / 2)]
  intro s hs t ht
  apply sub_nonpos.mp
  change f s t ≤ 0
  apply characteristicElliptic_nonpos hε (show (1 / 2 : ℝ) < 3 / 2 by norm_num)
    w f hf.continuous (fun x _ => (hf.downstream x).differentiable (by decide) _) ?_ ?_ hbot ?_ ?_
    s hs t ht
  · intro y hy
    exact sub_nonpos.mpr ((hside 0 (by constructor <;> norm_num) y).trans (hleft y hy))
  · intro y hy
    exact sub_nonpos.mpr ((hside 2 (by constructor <;> norm_num) y).trans (hright y hy))
  · intro x hx hp
    exact (hp.not_ge (htop x ⟨hx.1.le, hx.2.le⟩)).elim
  · intro x hx y hy hpos
    have hy' : y ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hv' := hv₀ x ⟨hx.1.le, hx.2.le⟩ y ⟨hy'.1.le, hy'.2.le⟩
    have hbar : 0 < lowerWallBarrier p c x y := hv'.trans_lt (sub_pos.mp hpos)
    rw [ellipticOperator_sub hB hv, heq x hx y hy', sub_zero]
    exact lowerWallBarrier_operator_neg hes hp (hw x hx) hbar

private theorem exp_neg_nat_bound (n : ℕ) : Real.exp (-(n : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [Real.exp_neg, ← show (n : ℝ) * 1 = (n : ℝ) by ring, Real.exp_natCast_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he n)

private theorem upper_lt_level {ε s t : ℝ} (hε : 0 < ε)
    (ht : t ≤ 2) (hl : 10 * Real.sqrt ε ≤ s) (hr : 10 * Real.sqrt ε ≤ 2 - s) :
    characteristicEllipticUpper ε s t < 1 / 16 := by
  have hd := Real.sqrt_pos.mpr hε
  have hl' : 10 ≤ s / Real.sqrt ε := (le_div_iff₀ hd).mpr hl
  have hr' : 10 ≤ (2 - s) / Real.sqrt ε := (le_div_iff₀ hd).mpr hr
  have hle₁ : (-1 / Real.sqrt ε) * s + 2 * t + 0 ≤ -6 := by
    rw [show (-1 / Real.sqrt ε) * s = -(s / Real.sqrt ε) by ring]
    linarith
  have hle₂ : (1 / Real.sqrt ε) * s + 2 * t + -2 / Real.sqrt ε ≤ -6 := by
    rw [show (1 / Real.sqrt ε) * s + 2 * t + -2 / Real.sqrt ε =
      -((2 - s) / Real.sqrt ε) + 2 * t by ring]
    linarith
  have h₁ := Real.exp_le_exp.mpr hle₁
  have h₂ := Real.exp_le_exp.mpr hle₂
  have h₀ : Real.exp (-6) ≤ 1 / 64 := by
    have he := exp_neg_nat_bound 6
    norm_num [one_div] at he ⊢
    exact he
  unfold characteristicEllipticUpper upperLeftExp upperRightExp layerExp
  linarith only [h₁, h₂, h₀]

private theorem lower_ge_level {p c s : ℝ} (h : -(3 / 16 : ℝ) ≤ p * s + c) :
    1 / 16 ≤ lowerWallBarrier p c s 1 := by
  unfold lowerWallBarrier
  rw [lowerProfile_eq, lowerStart_eq, lowerEnd_eq]
  norm_num
  have h₀ : Real.exp (-2) ≤ 1 / 4 := by
    have he := exp_neg_nat_bound 2
    norm_num [one_div] at he ⊢
    exact he
  have h₁ := Real.add_one_le_exp (p * s + c)
  linarith

private theorem wallDefect_bounds (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    0 ≤ 1 - (1 - t / 2) ^ k ∧ 1 - (1 - t / 2) ^ k ≤ 1 := by
  have hbase : 0 ≤ 1 - t / 2 := by linarith [ht.2]
  have hbase' : 1 - t / 2 ≤ 1 := by linarith [ht.1]
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hbase hbase'), sub_le_self _ (pow_nonneg hbase _)⟩

private theorem wallDefect_cubic_lower (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    1 / 4 ≤ 1 - (1 - t / 2) ^ 3 := by
  have h₀ : 0 ≤ 1 - t / 2 := by linarith [ht.2]
  have h₁ : 1 - t / 2 ≤ 3 / 4 := by linarith [ht.1]
  have hp := pow_le_pow_left₀ h₀ h₁ 3
  norm_num at hp
  linarith

private theorem wallDefect_quadratic_lower (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    1 / 4 ≤ 1 - (1 - t / 2) ^ 2 := by
  have h₀ : 0 ≤ 1 - t / 2 := by linarith [ht.2]
  have h₁ : 1 - t / 2 ≤ 3 / 4 := by linarith [ht.1]
  have hp := pow_le_pow_left₀ h₀ h₁ 2
  norm_num at hp
  linarith

/-- The vertical wind of Example 6.1.2 in distance coordinates $s=x+1$. -/
def example612VerticalSpeed (s : ℝ) : ℝ := 1 + s ^ 2 / 4

/-- Translation of the prescribed square wind into wall and inflow distances. -/
theorem example612_ifiss_wind_distance_coordinates (s t : ℝ) :
    example_6_1_2_ifiss.wind (WithLp.toLp 2 ![s - 1, t - 1]) =
      WithLp.toLp 2 ![0, example612VerticalSpeed s] := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> norm_num [example_6_1_2_ifiss, example_6_1_2, example612VerticalSpeed]

private theorem example612VerticalSpeed_bounds {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 2) :
    example612VerticalSpeed s ∈ Icc (1 : ℝ) 2 := by
  have hs₂ := pow_le_pow_left₀ hs.1.le hs.2.le 2
  unfold example612VerticalSpeed
  exact ⟨by nlinarith [sq_nonneg s], by nlinarith⟩

set_option maxHeartbeats 2200000 in
-- Apply the wall and outflow conditions to the defect in the textbook distance coordinates.
/-- **Example 6.1.2** of [elman2014finite], with the IFISS cubic and quadratic
walls. At downstream distance one the defect at level $1/16$ contains the
two wall strips of width $sqrt{epsilon}/32$ and lies in the two wall strips
of width $10sqrt{epsilon}$. The estimate uses the full elliptic operator,
with the homogeneous top Neumann condition, on any classical solution
having the stated coordinate regularity. -/
theorem characteristicEllipticLayer_example_6_1_2 {ε : ℝ}
    (hε : 0 < ε) (hes : ε ≤ 1 / 8) (u : ℝ → ℝ → ℝ)
    (hu : CharacteristicEllipticRegular u)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 2, u 0 t = (1 - t / 2) ^ 3)
    (hright : ∀ t ∈ Icc (0 : ℝ) 2, u 2 t = (1 - t / 2) ^ 2)
    (hin : ∀ s ∈ Icc (0 : ℝ) 2, u s 0 = 1)
    (hout : ∀ s ∈ Ioo (0 : ℝ) 2, deriv (u s) 2 = 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 2, ∀ t ∈ Ioo (0 : ℝ) 2,
      characteristicEllipticOperator ε example612VerticalSpeed u s t = 0) :
    ∀ s ∈ Icc (0 : ℝ) 2,
      (s ≤ Real.sqrt ε / 32 ∨ 2 - s ≤ Real.sqrt ε / 32 → 1 / 16 ≤ 1 - u s 1) ∧
      (1 / 16 ≤ 1 - u s 1 → s < 10 * Real.sqrt ε ∨ 2 - s < 10 * Real.sqrt ε) := by
  let w := example612VerticalSpeed
  let v s t := 1 - u s t
  have hOne : CharacteristicEllipticRegular (fun _ _ => 1) :=
    ⟨continuous_const, fun _ => contDiff_const, fun _ => contDiff_const⟩
  have hv : CharacteristicEllipticRegular v := hOne.sub hu
  have hW (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 2) : w s ∈ Icc (1 : ℝ) 2 :=
    example612VerticalSpeed_bounds hs
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 0 ≤ v 0 t ∧ v 0 t ≤ 1 := by
    dsimp [v]
    rw [hleft t ht]
    exact wallDefect_bounds 3 t ht
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 0 ≤ v 2 t ∧ v 2 t ≤ 1 := by
    dsimp [v]
    rw [hright t ht]
    exact wallDefect_bounds 2 t ht
  have hIn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : v s 0 = 0 := by simp [v, hin s hs]
  have hOut (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 2) : deriv (v s) 2 = 0 := by
    change deriv (fun t => 1 - u s t) 2 = 0
    rw [deriv_sub_contDiff_two (hOne.downstream s) (hu.downstream s)]
    change deriv (fun _ : ℝ => (1 : ℝ)) 2 - deriv (u s) 2 = 0
    simp [hout s hs]
  have hV (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 2) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) :
      characteristicEllipticOperator ε w v s t = 0 := by
    have hconstant : characteristicEllipticOperator ε w (fun _ _ => 1) s t = 0 := by
      simp [characteristicEllipticOperator, show deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 by
        funext x; simp]
    rw [ellipticOperator_sub hOne hu, hconstant, heq s hs t ht, sub_zero]
  have hv₀ := characteristicElliptic_nonneg_of_data hε w (fun x hx => zero_lt_one.trans_le
      (hW x hx).1) v hv (fun t ht => (hL t ht).1) (fun t ht => (hR t ht).1)
    (fun s hs => (hIn s hs).ge) hOut hV
  have hv₁ := characteristicElliptic_defect_le_upper hε hes w (fun x hx => (hW x hx).1) v hv
    (fun t ht => (hL t ht).2) (fun t ht => (hR t ht).2)
    (fun s hs => (hIn s hs).le) hOut hV
  have hL₀ (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) : 1 / 4 ≤ v 0 t := by
    have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp [v]
    rw [hleft t ht']
    exact wallDefect_cubic_lower t ht
  have hR₀ (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) : 1 / 4 ≤ v 2 t := by
    have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp [v]
    rw [hright t ht']
    exact wallDefect_quadratic_lower t ht
  intro s hs
  have hst : (1 : ℝ) ∈ Icc (1 / 2) (3 / 2) := by constructor <;> norm_num
  have hrt := Real.sqrt_pos.mpr hε
  refine ⟨?_, ?_⟩
  · intro hNear
    change 1 / 16 ≤ v s 1
    rcases hNear with hl | hr
    · let p := -6 / Real.sqrt ε
      have hp : ε * p ^ 2 = 36 := by
        have he := scale_root_sq hε (-6)
        norm_num at he
        exact he
      have hdec (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : p * x + 0 ≤ 0 := by
        rw [show p * x + 0 = -6 * (x / Real.sqrt ε) by dsimp [p]; ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg hx.1 hrt.le)
      have hl' : s / Real.sqrt ε ≤ 1 / 32 := by
        apply (div_le_iff₀ hrt).2
        simpa only [div_eq_mul_inv, mul_comm, one_mul] using hl
      have harg : -(3 / 16 : ℝ) ≤ p * s + 0 := by
        rw [show p * s + 0 = -6 * (s / Real.sqrt ε) by dsimp [p]; ring]
        linarith
      exact (lower_ge_level harg).trans
        (lowerWallBarrier_le_defect hε hes hp hdec w hW v hv hv₀ hL₀ hR₀ hV s hs 1 hst)
    · let p := 6 / Real.sqrt ε
      let c := -12 / Real.sqrt ε
      have hp : ε * p ^ 2 = 36 := by
        have he := scale_root_sq hε 6
        norm_num at he
        exact he
      have hdist (x : ℝ) : p * x + c = -6 * ((2 - x) / Real.sqrt ε) := by dsimp [p, c]; ring
      have hdec (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : p * x + c ≤ 0 := by
        rw [hdist]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (div_nonneg (sub_nonneg.mpr hx.2) hrt.le)
      have hr' : (2 - s) / Real.sqrt ε ≤ 1 / 32 := by
        apply (div_le_iff₀ hrt).2
        simpa only [div_eq_mul_inv, mul_comm, one_mul] using hr
      have harg : -(3 / 16 : ℝ) ≤ p * s + c := by rw [hdist]; linarith
      exact (lower_ge_level harg).trans
        (lowerWallBarrier_le_defect hε hes hp hdec w hW v hv hv₀ hL₀ hR₀ hV s hs 1 hst)
  · intro h
    by_contra! hFar
    have hUpper := hv₁ s hs 1 (by constructor <;> norm_num)
    have hSmall := upper_lt_level hε (show (1 : ℝ) ≤ 2 by norm_num) hFar.1 hFar.2
    exact (not_le_of_gt hSmall) (h.trans hUpper)

section WeakBarriers

open Chapter01 Chapter03 EuclideanSpace MeasureTheory SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μ" => volume.restrict (S : Set V)
local notation "ΓD" => example612Essential
local notation "ΓN" => frontier (S : Set V) \ example612Essential
local notation "e₀" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
local notation "e₁" => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private def fromDistances (F : ℝ → ℝ → ℝ) (x : V) : ℝ := F (x 0 + 1) (x 1 + 1)

private theorem atDistancePoint (x : V) : planeVector (x 0 + 1 - 1) (x 1 + 1 - 1) = x := by
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_distanceAcross (s t : ℝ) :
    HasDerivAt (fun r => planeVector (r - 1) (t - 1)) e₀ s := by
  have h := (((hasDerivAt_id s).sub_const (1 : ℝ)).smul_const e₀).add
    (hasDerivAt_const s ((t - 1) • e₁))
  change HasDerivAt (fun r => planeVector (r - 1) (t - 1)) (1 • e₀ + 0) s at h
  simpa only [one_smul, add_zero] using h

private theorem hasDerivAt_distanceDownstream (s t : ℝ) :
    HasDerivAt (fun r => planeVector (s - 1) (r - 1)) e₁ t := by
  have h := (hasDerivAt_const t ((s - 1) • e₀)).add
    (((hasDerivAt_id t).sub_const (1 : ℝ)).smul_const e₁)
  change HasDerivAt (fun r => planeVector (s - 1) (r - 1)) (0 + 1 • e₁) t at h
  simpa only [one_smul, zero_add] using h

private theorem fromDistances_dt (F : ℝ → ℝ → ℝ)
    (h : Differentiable ℝ (fromDistances F)) (x : V) :
    fderiv ℝ (fromDistances F) x e₁ = deriv (F (x 0 + 1)) (x 1 + 1) := by
  have hd := HasFDerivAt.comp_hasDerivAt_of_eq (x 1 + 1) (h x).hasFDerivAt
    (hasDerivAt_distanceDownstream (x 0 + 1) (x 1 + 1)) (atDistancePoint x).symm
  have he : fromDistances F ∘ (fun r => planeVector (x 0 + 1 - 1) (r - 1)) =
      F (x 0 + 1) := by
    funext r
    simp [fromDistances]
  exact (he ▸ hd).deriv.symm

private theorem fromDistances_ds (F : ℝ → ℝ → ℝ)
    (h : Differentiable ℝ (fromDistances F)) (x : V) :
    fderiv ℝ (fromDistances F) x e₀ = deriv (fun s => F s (x 1 + 1)) (x 0 + 1) := by
  have hd := HasFDerivAt.comp_hasDerivAt_of_eq (x 0 + 1) (h x).hasFDerivAt
    (hasDerivAt_distanceAcross (x 0 + 1) (x 1 + 1)) (atDistancePoint x).symm
  have he : fromDistances F ∘ (fun r => planeVector (r - 1) (x 1 + 1 - 1)) =
      fun r => F r (x 1 + 1) := by
    funext r
    simp [fromDistances]
  exact (he ▸ hd).deriv.symm

private theorem fromDistances_operator (ε : ℝ) (F : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ 2 (fromDistances F)) {x : V} (hx : x ∈ (S : Set V)) :
    -ε * Δ (fromDistances F) x +
        ⟪example_6_1_2_ifiss.wind x, gradient (fromDistances F) x⟫_ℝ =
      characteristicEllipticOperator ε example612VerticalSpeed F (x 0 + 1) (x 1 + 1) := by
  have h₁ := h.differentiable (by decide)
  have h₂ := (h.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have ha : (fun y => fderiv ℝ (fromDistances F) y e₀) =
      fromDistances (fun s t => deriv (fun r => F r t) s) := funext (fromDistances_ds F h₁)
  have hb : (fun y => fderiv ℝ (fromDistances F) y e₁) =
      fromDistances (fun s => deriv (F s)) := funext (fromDistances_dt F h₁)
  have hda : Differentiable ℝ (fromDistances (fun s t => deriv (fun r => F r t) s)) := by
    rw [← ha]
    exact h₂.clm_apply (differentiable_const _)
  have hdb : Differentiable ℝ (fromDistances (fun s => deriv (F s))) := by
    rw [← hb]
    exact h₂.clm_apply (differentiable_const _)
  have hw : example_6_1_2_ifiss.wind x = example612VerticalSpeed (x 0 + 1) • e₁ := by
    ext i
    fin_cases i <;>
      simp [example_6_1_2_ifiss, example_6_1_2, example612VerticalSpeed]
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv S h.contDiffOn hx, Fin.sum_univ_two,
    ha, hb, fromDistances_ds _ hda, fromDistances_dt _ hdb, hw, real_inner_smul_left,
    inner_gradient_right, conj_trivial, fromDistances_dt _ h₁]
  rfl

private theorem example612Essential_measurable_for_comparison : MeasurableSet ΓD :=
  (measurableSet_eq_fun (EuclideanSpace.proj 1).continuous.measurable measurable_const).compl

private theorem normal_on_top {x : V} (hx : x ∈ ΓN) : (B).ν x = e₁ := by
  have h : x 1 = 1 := not_not.mp hx.2
  simp [squareStokesBoundaryData, squareStokesNormal, h]

private theorem distance_mem {x : V} (hx : x ∈ (S : Set V)) :
    x 0 + 1 ∈ Ioo (0 : ℝ) 2 ∧ x 1 + 1 ∈ Ioo (0 : ℝ) 2 := by
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

private theorem weakSmooth_barrier (ε : ℝ) {f : V → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ U : H, fn U =ᵐ[μ] f ∧
      (T).traceL 2 ENNReal.ofNat_ne_top U =ᵐ[(B).σ] f ∧
      ∀ v : H, poissonBoundaryTrace T ΓD v = 0 →
        convectionDiffusionForm S ε example612WindLp U v =
          (∫ x, (-ε * Δ f x + ⟪example_6_1_2_ifiss.wind x, gradient f x⟫_ℝ) * fn v x ∂μ) +
            ε * ∫ x in ΓN, fderiv ℝ f x ((B).ν x) * (T).traceL 2 ENNReal.ofNat_ne_top v x
              ∂(B).σ := by
  let W := example_6_1_2_ifiss.wind
  have hw : Continuous W := by
    change Continuous (fun x : V => (WithLp.toLp 2 ![0, 1 + (x 0 + 1) ^ 2 / 4] : V))
    fun_prop
  have hg := continuous_gradient (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2))
  have hdiff := hf.fderiv_right (m := 1) (by decide)
  have hdiff₂ := hdiff.fderiv_right (m := 0) (by decide)
  have hΔ : Continuous (fun x => Δ f x) := by
    simp only [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single]
    exact continuous_finsetSum _ fun i _ =>
      (hdiff₂.continuous.clm_apply continuous_const).clm_apply continuous_const
  let r (x : V) := -ε * Δ f x + ⟪W x, gradient f x⟫_ℝ
  let q (x : V) := fderiv ℝ f x ((B).ν x)
  have hr : Continuous r := (hΔ.const_mul _).add (hw.inner hg)
  have hrMem : MemLp r 2 μ := hr.memLp_restrict_of_isBounded (B).isBounded 2
  have hqMem : MemLp q 2 ((B).σ.restrict ΓN) := by
    let : IsFiniteMeasure (B).σ := (B).isFiniteMeasure
    have hp : MemLp (fun x => ⟪gradient f x, (B).ν x⟫_ℝ) 2 (B).σ :=
      MemLp.mono_exponent (memLp_normalWind B hg.continuousOn) le_top
    exact MemLp.restrict ΓN ((memLp_congr_ae (.of_forall fun _ => inner_gradient_left)).mp hp)
  have hgMem : MemLp f 2 ((B).σ.restrict ΓD) :=
    ((B).memLp_of_continuous hf.continuous 2).restrict ΓD
  have hW₀ : ContinuousOn W (closure (S : Set V)) := hw.continuousOn
  have hWlp : closureWindLp B hW₀ = example612WindLp := by
    exact Lp.ext ((coeFn_closureWindLp B hW₀).trans example612WindLp_ae_eq.symm)
  obtain ⟨U, hU, hweak⟩ := weakConvectionDiffusionOfClassical T
    example612Essential_measurable_for_comparison ε hW₀ hf.continuous.continuousOn
    (hf.contDiffOn.contDiffOnClosure (S).isOpen) hdiff.continuous.continuousOn
    (fun _ _ => rfl) hgMem.coeFn_toLp hqMem.coeFn_toLp hrMem.coeFn_toLp
  refine ⟨U, hU, (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top U f hU hf.continuous.continuousOn,
    fun v hv => ?_⟩
  have he := hweak.2 v hv
  change convectionDiffusionForm S ε (closureWindLp B hW₀) U v =
    convectionDiffusionLoad S ε (poissonBoundaryTrace T ΓN)
      (hrMem.toLp r) (hqMem.toLp q) v at he
  rw [hWlp, convectionDiffusionLoad_apply, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul] at he
  rw [he]
  congr 1
  · exact integral_congr_ae (hrMem.coeFn_toLp.mul (.of_forall fun _ => rfl))
  · congr 1
    exact integral_congr_ae (hqMem.coeFn_toLp.mul (poissonBoundaryTrace_ae_eq T ΓN v))

local notation "a[" ε "]" => convectionDiffusionForm S ε example612WindLp

set_option maxHeartbeats 1600000 in
-- Positive-part testing localizes the source sign to the set where comparison is needed.
private theorem weakBarrier_le {ε : ℝ} (hε : 0 < ε)
    (u : H) (hu : ∀ v : H, poissonBoundaryTrace T ΓD v = 0 → a[ε] u v = 0)
    (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (fromDistances F))
    (hD : ∀ᵐ x ∂(B).σ.restrict ΓD,
      fromDistances F x ≤ (T).traceL 2 ENNReal.ofNat_ne_top u x)
    (hN : ∀ s : ℝ, deriv (F s) 2 ≤ 0)
    (hV : ∀ᵐ x ∂μ, fn u x < fromDistances F x →
      characteristicEllipticOperator ε example612VerticalSpeed F (x 0 + 1) (x 1 + 1) ≤ 0) :
    ∀ᵐ x ∂μ, fromDistances F x ≤ fn u x := by
  obtain ⟨b, hb, hB, hform⟩ := weakSmooth_barrier ε hF
  let z := b - u
  let γ := (T).traceL 2 ENNReal.ofNat_ne_top
  have hz : (γ z : V → ℝ) =ᵐ[(B).σ] fun x => γ b x - γ u x := by
    change (γ (b - u) : V → ℝ) =ᵐ[(B).σ] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hf : fn z =ᵐ[μ] fun x => fromDistances F x - fn u x := by
    filter_upwards [fn_add b (-u), fn_neg u, hb] with x hac hn hx
    change fn (b - u) x = _
    rw [sub_eq_add_neg b u, hac, Pi.add_apply, hn, Pi.neg_apply, hx, sub_eq_add_neg]
  have hzD : ∀ᵐ x ∂(B).σ.restrict ΓD, γ z x ≤ 0 := by
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_of_ae hB, hD] with x h1 h2 hx
    rw [h1, h2]
    exact sub_nonpos.mpr hx
  obtain ⟨c, hc, hC⟩ := example612_convectionDiffusion_coercive hε
  have hS := (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
    ENNReal.ofNat_ne_top
  have hzP : ∀ᵐ x ∂μ, fn z x ≤ 0 := by
    apply convectionDiffusion_nonpos_of_weak_subsolution T hS ε example612WindLp hc hC z hzD
    intro v hv hp
    change a[ε] (b - u) v ≤ 0
    rw [map_sub, sub_apply, hu v hv, sub_zero, hform v hv]
    apply add_nonpos
    · apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (S).isOpen.measurableSet, hp, hf, hV] with x hx hpx hfx hVx
      rw [fromDistances_operator ε F hF hx]
      rcases lt_or_ge (fn u x) (fromDistances F x) with hlt | hge
      · exact mul_nonpos_of_nonpos_of_nonneg (hVx hlt) hpx.1
      · rw [hpx.2 (by rw [hfx]; exact sub_nonpos.mpr hge), mul_zero, Pi.zero_apply]
    · apply mul_nonpos_of_nonneg_of_nonpos hε.le
      apply integral_nonpos_of_ae
      have hM : MeasurableSet ΓN :=
        isClosed_frontier.measurableSet.diff example612Essential_measurable_for_comparison
      have hpΓ := convectionDiffusion_trace_nonneg T hS v (hp.mono fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem hM, ae_restrict_of_ae hpΓ] with x hx hnonneg
      rw [normal_on_top hx, fromDistances_dt F (hF.differentiable (by decide))]
      have htop : x 1 = 1 := not_not.mp hx.2
      rw [htop, show (1 : ℝ) + 1 = 2 by norm_num]
      exact mul_nonpos_of_nonpos_of_nonneg (hN (x 0 + 1)) hnonneg
  filter_upwards [hzP, hf] with x hzx hfx
  exact sub_nonpos.mp (hfx ▸ hzx)

private theorem essential_defect_cases {x : V}
    (hx : x ∈ frontier (S : Set V)) (hxD : x ∈ ΓD) :
    let s := x 0 + 1
    let t := x 1 + 1
    s ∈ Icc (0 : ℝ) 2 ∧ t ∈ Icc (0 : ℝ) 2 ∧
      ((s = 0 ∧ 1 - example612Lift x = 1 - (1 - t / 2) ^ 3) ∨
       (s = 2 ∧ 1 - example612Lift x = 1 - (1 - t / 2) ^ 2) ∨
       (t = 0 ∧ 1 - example612Lift x = 0)) := by
  rw [(S).isOpen.frontier_eq] at hx
  obtain ⟨h₀, h₁⟩ := (mem_closure_squareDomain_iff x).mp hx.1
  have htop : x 1 ≠ 1 := hxD
  have he : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 := by
    by_contra! h
    exact hx.2 ⟨⟨lt_of_le_of_ne h₀.1 h.1.symm, lt_of_le_of_ne h₀.2 h.2.1⟩,
      ⟨lt_of_le_of_ne h₁.1 h.2.2.symm, lt_of_le_of_ne h₁.2 htop⟩⟩
  dsimp
  refine ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ?_⟩
  have hbase : (1 - x 1) / 2 = 1 - (x 1 + 1) / 2 := by ring
  rcases he with hl | hr | hb
  · left
    rw [example612Lift, hbase, hl]
    norm_num
  · right
    left
    rw [example612Lift, hbase, hr]
    norm_num
  · right
    right
    simp [example612Lift, hb]
    ring

private theorem essential_defect_ge (F : ℝ → ℝ → ℝ)
    (hl : ∀ t ∈ Icc (0 : ℝ) 2, F 0 t ≤ 1 - (1 - t / 2) ^ 3)
    (hr : ∀ t ∈ Icc (0 : ℝ) 2, F 2 t ≤ 1 - (1 - t / 2) ^ 2)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, F s 0 ≤ 0) :
    ∀ᵐ x ∂(B).σ.restrict ΓD, fromDistances F x ≤ 1 - example612Lift x := by
  filter_upwards [ae_restrict_of_ae (B).ae_mem_frontier,
    ae_restrict_mem example612Essential_measurable_for_comparison] with x hx hxD
  obtain ⟨hs, ht, he⟩ := essential_defect_cases hx hxD
  change F (x 0 + 1) (x 1 + 1) ≤ 1 - example612Lift x
  rcases he with ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩
  · rw [he, hd]
    exact hl _ ht
  · rw [he, hd]
    exact hr _ ht
  · rw [he, hd]
    exact hb _ hs

private theorem weakWallDefect (ε : ℝ) {gD : Lp ℝ 2 ((B).σ.restrict ΓD)}
    (hgD : (gD : V → ℝ) =ᵐ[(B).σ.restrict ΓD] example612Lift)
    {u : H} (hu : IsWeakConvectionDiffusionSolution S T ΓD ε example612WindLp gD 0 0 u) :
    ∃ v : H, (fn v =ᵐ[μ] fun x => 1 - fn u x) ∧
      ((T).traceL 2 ENNReal.ofNat_ne_top v =ᵐ[(B).σ.restrict ΓD]
        fun x => 1 - example612Lift x) ∧
      ∀ w : H, poissonBoundaryTrace T ΓD w = 0 → a[ε] v w = 0 := by
  obtain ⟨c, hc, hcT, hcA⟩ := weakSmooth_barrier ε
    (show ContDiff ℝ 2 (fun _ : V => (1 : ℝ)) from contDiff_const)
  let v := c - u
  let γ := (T).traceL 2 ENNReal.ofNat_ne_top
  refine ⟨v, ?_, ?_, ?_⟩
  · filter_upwards [fn_add c (-u), fn_neg u, hc] with x hac hn hx
    change fn (c - u) x = _
    rw [sub_eq_add_neg c u, hac, Pi.add_apply, hn, Pi.neg_apply, hx, sub_eq_add_neg]
  · change (γ (c - u) : V → ℝ) =ᵐ[(B).σ.restrict ΓD] _
    rw [map_sub]
    have htu : (γ u : V → ℝ) =ᵐ[(B).σ.restrict ΓD] example612Lift := by
      have he : poissonBoundaryTrace T ΓD u = gD := hu.1
      exact (poissonBoundaryTrace_ae_eq T ΓD u).symm.trans (he ▸ hgD)
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (γ c) (γ u)),
      ae_restrict_of_ae hcT, htu] with x hsub hconst hux
    rw [hsub, Pi.sub_apply, hconst, hux]
  · intro w hw
    have h₁ : a[ε] c w = 0 := by simpa [gradient_fun_const] using hcA w hw
    have h₂ : a[ε] u w = convectionDiffusionLoad S ε (poissonBoundaryTrace T ΓN) 0 0 w :=
      hu.2 w hw
    have h₂' : a[ε] u w = 0 := by simpa using h₂
    change a[ε] (c - u) w = 0
    rw [map_sub, sub_apply, h₁, h₂', sub_self]

private theorem weakWallDefect_nonneg {ε : ℝ} (hε : 0 < ε) (v : H)
    (hvD : (T).traceL 2 ENNReal.ofNat_ne_top v =ᵐ[(B).σ.restrict ΓD]
      fun x => 1 - example612Lift x)
    (hvA : ∀ w : H, poissonBoundaryTrace T ΓD w = 0 → a[ε] v w = 0) :
    ∀ᵐ x ∂μ, 0 ≤ fn v x := by
  have hDir := essential_defect_ge (fun _ _ => 0)
    (fun _ ht => (wallDefect_bounds 3 _ ht).1)
    (fun _ ht => (wallDefect_bounds 2 _ ht).1) (fun _ _ => le_rfl)
  refine weakBarrier_le hε v hvA (fun _ _ => 0) contDiff_const ?_ (by simp) ?_
  · filter_upwards [hDir, hvD] with x hx he
    exact hx.trans_eq he.symm
  · apply Eventually.of_forall
    intro x _
    simp [characteristicEllipticOperator, show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 by
      funext y
      simp]

private theorem weakWallDefect_le_upper {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 8) (v : H)
    (hvD : (T).traceL 2 ENNReal.ofNat_ne_top v =ᵐ[(B).σ.restrict ΓD]
      fun x => 1 - example612Lift x)
    (hvA : ∀ w : H, poissonBoundaryTrace T ΓD w = 0 → a[ε] v w = 0) :
    ∀ᵐ x ∂μ, fn v x ≤ fromDistances (characteristicEllipticUpper ε) x := by
  let U := characteristicEllipticUpper ε
  have hA : ∀ w : H, poissonBoundaryTrace T ΓD w = 0 → a[ε] (-v) w = 0 := by
    intro w hw
    rw [map_neg, neg_apply, hvA w hw, neg_zero]
  have hU (s t : ℝ) : 0 < U s t := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 1 ≤ U 0 t := by
    have h := Real.exp_le_exp.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1)
    rw [Real.exp_zero] at h
    exact (by simpa [upperLeftExp, layerExp] using h :
      1 ≤ upperLeftExp ε 0 t).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 1 ≤ U 2 t := by
    have h := Real.exp_le_exp.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1)
    rw [Real.exp_zero] at h
    have hh : (1 / Real.sqrt ε) * 2 + 2 * t + -2 / Real.sqrt ε = 2 * t := by ring
    have h' : 1 ≤ upperRightExp ε 2 t := by
      simp only [upperRightExp, layerExp, hh]
      exact h
    exact h'.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hDir : ∀ᵐ x ∂(B).σ.restrict ΓD, fromDistances (fun s t => -U s t) x ≤
      (T).traceL 2 ENNReal.ofNat_ne_top (-v) x := by
    let γ := (T).traceL 2 ENNReal.ofNat_ne_top
    have hneg : (γ (-v) : V → ℝ) =ᵐ[(B).σ] fun x => -γ v x := by
      rw [map_neg]
      exact Lp.coeFn_neg _
    filter_upwards [ae_restrict_of_ae hneg, hvD, ae_restrict_of_ae (B).ae_mem_frontier,
      ae_restrict_mem example612Essential_measurable_for_comparison] with x hn htr hx hxD
    change -U (x 0 + 1) (x 1 + 1) ≤ γ (-v) x
    rw [hn, htr, neg_le_neg_iff]
    obtain ⟨_, ht, hedge⟩ := essential_defect_cases hx hxD
    rcases hedge with ⟨he, hz⟩ | ⟨he, hz⟩ | ⟨he, hz⟩
    · rw [he, hz]
      exact (wallDefect_bounds 3 _ ht).2.trans (hl _ ht)
    · rw [he, hz]
      exact (wallDefect_bounds 2 _ ht).2.trans (hr _ ht)
    · rw [he, hz]
      exact (hU _ _).le
  have hc : ContDiff ℝ 2 (fromDistances (fun s t => -U s t)) := by
    unfold U fromDistances characteristicEllipticUpper upperLeftExp upperRightExp layerExp
    fun_prop
  have heq := weakBarrier_le hε (-v) hA (fun s t => -U s t) hc hDir
    (fun s => by
      change deriv (-characteristicEllipticUpper ε s) 2 ≤ 0
      rw [deriv.neg, characteristicUpper_dt]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (hU _ _).le)) ?_
  · filter_upwards [heq, fn_neg v] with x hx hn
    rw [hn, Pi.neg_apply] at hx
    exact neg_le_neg_iff.mp hx
  · filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx _
    have hw := (example612VerticalSpeed_bounds (distance_mem hx).1).1
    have hOp := characteristicUpper_operator_pos hε he hw (x 1 + 1)
    have hZero : characteristicEllipticOperator ε example612VerticalSpeed
        (fun _ _ => 0) (x 0 + 1) (x 1 + 1) = 0 := by
      simp [characteristicEllipticOperator, show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 by
        funext y
        simp]
    have hSub := ellipticOperator_sub (ε := ε) (w := example612VerticalSpeed)
      zeroLayer_regular (characteristicUpper_regular ε) (x 0 + 1) (x 1 + 1)
    rw [hZero] at hSub
    simp only [zero_sub] at hSub
    exact hSub.le.trans (neg_nonpos.mpr hOp.le)

private theorem lowerWallBarrier_dt_top_le (p c s : ℝ) :
    deriv (lowerWallBarrier p c s) 2 ≤ 0 := by
  have hP : CharacteristicEllipticRegular (lowerProfile p c) := layerExp_regular _ _ _
  have hS : CharacteristicEllipticRegular lowerStart := layerExp_regular _ _ _
  have hE : CharacteristicEllipticRegular lowerEnd := layerExp_regular _ _ _
  change deriv (fun t => lowerProfile p c s t - lowerStart s t - lowerEnd s t) 2 ≤ 0
  rw [deriv_sub_contDiff_two ((hP.sub hS).downstream s) (hE.downstream s),
    deriv_sub_contDiff_two (hP.downstream s) (hS.downstream s)]
  simp only [lowerProfile, lowerStart, lowerEnd, layerExp_downstream, zero_mul, zero_sub]
  rw [neg_mul, neg_neg]
  change 4 * lowerStart s 2 - 4 * lowerEnd s 2 ≤ 0
  rw [lowerStart_eq, lowerEnd_eq]
  have h : Real.exp (2 - 4 * 2) ≤ Real.exp (4 * 2 - 6) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [show 4 * (Real.exp (2 - 4 * 2) / 4) - 4 * (Real.exp (4 * 2 - 6) / 4) =
    Real.exp (2 - 4 * 2) - Real.exp (4 * 2 - 6) by ring]
  exact sub_nonpos.mpr h

private theorem weakLowerWallBarrier {ε p c : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 8)
    (hp : ε * p ^ 2 = 36) (hdec : ∀ s ∈ Icc (0 : ℝ) 2, p * s + c ≤ 0) (v : H)
    (hvD : (T).traceL 2 ENNReal.ofNat_ne_top v =ᵐ[(B).σ.restrict ΓD]
      fun x => 1 - example612Lift x)
    (hvA : ∀ w : H, poissonBoundaryTrace T ΓD w = 0 → a[ε] v w = 0)
    (hv₀ : ∀ᵐ x ∂μ, 0 ≤ fn v x) :
    ∀ᵐ x ∂μ, fromDistances (lowerWallBarrier p c) x ≤ fn v x := by
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (t : ℝ) : lowerProfile p c s t ≤ 1 / 4 := by
    rw [lowerProfile_eq]
    have h := Real.exp_le_exp.mpr (hdec s hs)
    rw [Real.exp_zero] at h
    linarith
  have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (t : ℝ) :
      lowerWallBarrier p c s t ≤ 1 / 4 := by
    unfold lowerWallBarrier
    have hS : 0 ≤ lowerStart s t := (Real.exp_pos _).le
    have hE : 0 ≤ lowerEnd s t := (Real.exp_pos _).le
    exact (sub_le_self _ hE).trans ((sub_le_self _ hS).trans (hP s hs t))
  have hoff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (t : ℝ)
      (ht : t ≤ 1 / 2 ∨ 3 / 2 ≤ t) : lowerWallBarrier p c s t ≤ 0 := by
    unfold lowerWallBarrier
    rcases ht with h | h
    · have hc : 1 ≤ Real.exp (2 - 4 * t) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hS : 1 / 4 ≤ lowerStart s t := by rw [lowerStart_eq]; linarith
      have hE : 0 ≤ lowerEnd s t := (Real.exp_pos _).le
      exact (sub_le_self _ hE).trans (sub_nonpos.mpr ((hP s hs t).trans hS))
    · have hc : 1 ≤ Real.exp (4 * t - 6) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hE : 1 / 4 ≤ lowerEnd s t := by rw [lowerEnd_eq]; linarith
      have hS : 0 ≤ lowerStart s t := (Real.exp_pos _).le
      exact sub_nonpos.mpr ((sub_le_self _ hS).trans ((hP s hs t).trans hE))
  have hwall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2)
      (k : ℕ) (hk : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), 1 / 4 ≤ 1 - (1 - t / 2) ^ k) :
      lowerWallBarrier p c s t ≤ 1 - (1 - t / 2) ^ k := by
    by_cases h : t ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · exact (hsmall s hs t).trans (hk t h)
    · have h' : t ≤ 1 / 2 ∨ 3 / 2 ≤ t := by
        by_contra! h'
        exact h ⟨h'.1.le, h'.2.le⟩
      exact (hoff s hs t h').trans (wallDefect_bounds k t ht).1
  have hDir := essential_defect_ge (lowerWallBarrier p c)
    (fun t ht => hwall t ht 0 (by constructor <;> norm_num) 3 wallDefect_cubic_lower)
    (fun t ht => hwall t ht 2 (by constructor <;> norm_num) 2 wallDefect_quadratic_lower)
    (fun s hs => hoff s hs 0 (Or.inl (by norm_num)))
  have hF : ContDiff ℝ 2 (fromDistances (lowerWallBarrier p c)) := by
    unfold fromDistances lowerWallBarrier lowerProfile lowerStart lowerEnd layerExp
    fun_prop
  refine weakBarrier_le hε v hvA (lowerWallBarrier p c) hF ?_ (lowerWallBarrier_dt_top_le p c) ?_
  · filter_upwards [hDir, hvD] with x hx he
    exact hx.trans_eq he.symm
  · filter_upwards [ae_restrict_mem (S).isOpen.measurableSet, hv₀] with x hx hn hp'
    exact (lowerWallBarrier_operator_neg he hp
      (example612VerticalSpeed_bounds (distance_mem hx).1) (hn.trans_lt hp')).le

private theorem lowerBarrier_ge_level_in_band {p c s t : ℝ}
    (ht : t ∈ Icc (15 / 16 : ℝ) (17 / 16)) (hs : -(3 / 16 : ℝ) ≤ p * s + c) :
    1 / 16 ≤ lowerWallBarrier p c s t := by
  have hQuarter : Real.exp (-(7 / 4 : ℝ)) ≤ 1 / 4 := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (7 / 4 : ℝ) by norm_num)
    have h4 : (4 : ℝ) ≤ Real.exp (7 / 4) := by linarith
    rw [Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
  have hB := (Real.exp_le_exp.mpr (show 2 - 4 * t ≤ -(7 / 4 : ℝ) by linarith [ht.1])).trans
    hQuarter
  have hC := (Real.exp_le_exp.mpr (show 4 * t - 6 ≤ -(7 / 4 : ℝ) by linarith [ht.2])).trans
    hQuarter
  have hA := Real.add_one_le_exp (p * s + c)
  rw [lowerWallBarrier, lowerProfile_eq, lowerStart_eq, lowerEnd_eq]
  linarith only [hA, hB, hC, hs]

set_option maxHeartbeats 1500000 in
-- Translate the physical strips to the two exponential decay coordinates.
/-- **Example 6.1.2** of [elman2014finite]. For the physical weak solution,
the wall defect at level $1/16$ lies within distance $10\sqrt{\epsilon}$ of
the walls. Throughout a fixed interior downstream band it includes both
wall strips of width $\sqrt{\epsilon}/32$, almost everywhere. -/
theorem example612_weak_characteristicLayer_bounds {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 8)
    {gD : Lp ℝ 2 ((B).σ.restrict ΓD)}
    (hgD : (gD : V → ℝ) =ᵐ[(B).σ.restrict ΓD] example612Lift)
    {u : H} (hu : IsWeakConvectionDiffusionSolution S T ΓD ε example612WindLp gD 0 0 u) :
    ∀ᵐ x ∂μ,
      (x 1 + 1 ∈ Icc (15 / 16 : ℝ) (17 / 16) →
        (x 0 + 1 ≤ Real.sqrt ε / 32 ∨ 1 - x 0 ≤ Real.sqrt ε / 32) → 1 / 16 ≤ 1 - fn u x) ∧
      (1 / 16 ≤ 1 - fn u x → x 0 + 1 < 10 * Real.sqrt ε ∨ 1 - x 0 < 10 * Real.sqrt ε) := by
  obtain ⟨v, hv, hvD, hvA⟩ := weakWallDefect ε hgD hu
  have hv₀ := weakWallDefect_nonneg hε v hvD hvA
  have hvU := weakWallDefect_le_upper hε he v hvD hvA
  let pL := -6 / Real.sqrt ε
  let pR := 6 / Real.sqrt ε
  let cR := -12 / Real.sqrt ε
  have hεL : ε * pL ^ 2 = 36 := by
    have h := scale_root_sq hε (-6)
    norm_num at h
    exact h
  have hεR : ε * pR ^ 2 = 36 := by
    have h := scale_root_sq hε 6
    norm_num at h
    exact h
  have hL (s : ℝ) : pL * s + 0 = -6 * (s / Real.sqrt ε) := by dsimp [pL]; ring
  have hR (s : ℝ) : pR * s + cR = -6 * ((2 - s) / Real.sqrt ε) := by dsimp [pR, cR]; ring
  have hScale (d : ℝ) (hd : 0 ≤ d) : -6 * (d / Real.sqrt ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg hd (Real.sqrt_nonneg _))
  have hbL := weakLowerWallBarrier hε he hεL
    (fun s hs => (hL s).trans_le (hScale _ hs.1)) v hvD hvA hv₀
  have hbR := weakLowerWallBarrier hε he hεR
    (fun s hs => (hR s).trans_le (hScale _ (sub_nonneg.mpr hs.2))) v hvD hvA hv₀
  have harg (d : ℝ) (hd : d ≤ Real.sqrt ε / 32) :
      -(3 / 16 : ℝ) ≤ -6 * (d / Real.sqrt ε) := by
    have hdiv : d / Real.sqrt ε ≤ 1 / 32 := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hε)).2
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using hd
    linarith
  filter_upwards [hv, hvU, hbL, hbR, ae_restrict_mem (S).isOpen.measurableSet]
    with x hval hU hBL hBR hx
  rw [← hval]
  refine ⟨?_, ?_⟩
  · intro ht hNear
    rcases hNear with hl | hr
    · exact (lowerBarrier_ge_level_in_band ht ((harg _ hl).trans_eq (hL _).symm)).trans hBL
    · have hdist : 2 - (x 0 + 1) = 1 - x 0 := by ring
      rw [← hdist] at hr
      exact (lowerBarrier_ge_level_in_band ht ((harg _ hr).trans_eq (hR _).symm)).trans hBR
  · intro hl
    by_contra! hFar
    have hdist : 2 - (x 0 + 1) = 1 - x 0 := by ring
    have h := upper_lt_level hε (distance_mem hx).2.2.le hFar.1 (hdist.symm ▸ hFar.2)
    exact h.not_ge (hl.trans hU)

end WeakBarriers

end

end ElmanSilvesterWathen.Chapter06
