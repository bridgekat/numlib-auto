/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import NumlibSurface.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility

/-! # Classical barriers for the characteristic layers of Example 6.1.2

The coordinate $s$ is distance from the left wall, and $t$ is distance from
the inflow. Both range from zero to two. The defect $1-u$ obeys the same
full elliptic equation and has zero inflow and homogeneous outflow derivative.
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
  rw [Real.exp_neg, ← show (n : ℝ) * 1 = (n : ℝ) by ring, Real.exp_nat_mul]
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

end

end ElmanSilvesterWathen.Chapter06
