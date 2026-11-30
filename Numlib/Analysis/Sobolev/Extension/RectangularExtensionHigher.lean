/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Affine
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension
import Numlib.Analysis.Sobolev.Extension.ExtensionHigher

/-!
# Second-order Sobolev extension on planar rectangular patches

A two-scale reflection gives a bounded second-order operator across a coordinate face.
Successive reflections extend a rectangle to a larger rectangle, where a smooth cutoff
provides extension to the whole plane. For a reentrant patch, the two halfbox extensions
are combined by inclusion-exclusion, using a reflected overlap correction.
-/

open Filter MeasureTheory Set TopologicalSpace EuclideanSpace SobolevMultiIndex
open scoped ContDiff ENNReal

noncomputable section

namespace SobolevEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "H[" D "]" => SobolevEuclidean 2 2 2 D
local notation "H₁[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => Measure.restrict (volume : Measure V) ((D : Opens V) : Set V)

private theorem exists_compAffineH2 (T : V ≃L[ℝ] V) (c : V) (D : Opens V) :
    ∃ A : H[D] →L[ℝ] H[affinePreimage T c D],
      ∀ u, fn (A u) =ᵐ[μ[affinePreimage T c D]] fun x ↦ fn u (T x + c) := by
  let h := isDiffeoOnWithBoundedJacobian_affine T c D
  let A₁ : H₁[D] →L[ℝ] H₁[affinePreimage T c D] := SobolevMultiIndex.compDiffeoL ℝ B 2 volume h
  have hfn (u : H[D]) :
      fn (A₁ (toLowerOrderL ℝ B 2 D volume (by decide : 1 ≤ 2) u))
        =ᵐ[μ[affinePreimage T c D]] fun x ↦ fn u (T x + c) :=
    SobolevMultiIndex.fn_compDiffeoL h _
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) A₁
    (fun u ↦ ((memSobolev_comp_affine T c
      (memSobolevMultiIndex u).memSobolev).memSobolevMultiIndex).congr_ae (hfn u).symm)
  exact ⟨A, fun u ↦ (hA u).trans (hfn u)⟩

private theorem exists_compAffineH2_of_eq (T : V ≃L[ℝ] V) (c : V) {D E : Opens V}
    (h : affinePreimage T c D = E) :
    ∃ A : H[D] →L[ℝ] H[E], ∀ u, fn (A u) =ᵐ[μ[E]] fun x ↦ fn u (T x + c) := by
  subst E
  exact exists_compAffineH2 T c D

private theorem exists_cylinderReflectionH2 {a l : Fin 2 → ℝ}
    (hl : ∀ j, l j < 0) (hl' : ∀ j, -1 ≤ l j)
    (ha : ∀ n < 2, ∑ j, a j * l j ^ n = 1) :
    ∃ R : H[posHalf (single (Fin.last 1) 1) (cylinder 1 1)] →L[ℝ] H[cylinder 1 1],
      ∀ u, fn (R u) =ᵐ[μ[cylinder 1 1]] _root_.higherReflection a l (fn u) := by
  let C := cylinder 1 1
  let P := posHalf (single (Fin.last 1) 1) C
  have hsum : ∑ j, a j = 1 := by simpa using ha 0 (by decide)
  let R₁ : H₁[P] →L[ℝ] H₁[C] := higherReflectionL ℝ B 2 hsum hl hl'
  have hfn (u : H[P]) :
      fn (R₁ (toLowerOrderL ℝ B 2 P volume (by decide : 1 ≤ 2) u))
        =ᵐ[μ[C]] _root_.higherReflection a l (fn u) :=
    fn_higherReflectionL hsum hl hl' _
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) R₁
    (fun u ↦ ((memSobolevMultiIndex u).higherReflection_of_order hl hl' 2 a ha).congr_ae
      (hfn u).symm)
  exact ⟨R, fun u ↦ (hR u).trans (hfn u)⟩


private theorem ae_comp_affine {D E : Opens V} (T : V ≃L[ℝ] V) (c : V)
    (h : MapsTo (fun x ↦ T x + c) (D : Set V) E) {P : V → Prop}
    (hP : ∀ᵐ x ∂μ[E], P x) : ∀ᵐ x ∂μ[D], P (T x + c) :=
  ae_mono (Measure.restrict_mono h le_rfl)
    (IsDiffeoOnWithBoundedJacobian.ae_comp_restrict (Ω' := affinePreimage T c E)
      (isDiffeoOnWithBoundedJacobian_affine T c E) hP)

private def reflectedWeights : Fin 2 → ℝ := ![-3, 4]

private def reflectedScales : Fin 2 → ℝ := ![-1, -(1 / 2)]

private theorem reflectedScales_neg (j : Fin 2) : reflectedScales j < 0 := by
  fin_cases j <;> norm_num [reflectedScales]

private theorem reflectedScales_ge (j : Fin 2) : -1 ≤ reflectedScales j := by
  fin_cases j <;> norm_num [reflectedScales]

private theorem reflected_vandermonde (n : ℕ) (hn : n < 2) :
    ∑ j, reflectedWeights j * reflectedScales j ^ n = 1 := by
  interval_cases n <;> norm_num [Fin.sum_univ_two, reflectedWeights, reflectedScales]

private theorem exists_transportedReflectionH2 (T : V ≃L[ℝ] V) (c : V) {D E : Opens V}
    (hD : affinePreimage T c D = posHalf (single (Fin.last 1) 1) (cylinder 1 1))
    (hE : affinePreimage T c E = cylinder 1 1) :
    ∃ R : H[D] →L[ℝ] H[E], ∀ u,
      fn (R u) =ᵐ[μ[E]] fun x ↦
        _root_.higherReflection reflectedWeights reflectedScales (fun y ↦ fn u (T y + c))
          (T.symm (x - c)) := by
  let C := cylinder 1 1
  let c' := -T.symm c
  have hE' : affinePreimage T.symm c' C = E := by
    change affinePreimage T.symm (-T.symm c) (cylinder 1 1) = E
    rw [← hE, affinePreimage_symm]
  obtain ⟨A, hA⟩ := exists_compAffineH2_of_eq T c hD
  obtain ⟨A', hA'⟩ := exists_compAffineH2_of_eq T.symm c' hE'
  obtain ⟨S, hS⟩ := exists_cylinderReflectionH2 reflectedScales_neg reflectedScales_ge
    reflected_vandermonde
  refine ⟨A'.comp (S.comp A), fun u ↦ (hA' (S (A u))).trans ?_⟩
  have hd : MapsTo (fun x ↦ T.symm x + c') (E : Set V) C := fun x hx ↦
    show x ∈ affinePreimage T.symm c' C from hE' ▸ hx
  have hs := IsReflectionSet.higherReflection_congr_ae
    (isReflectionSet_cylinder reflectedScales_neg reflectedScales_ge (d := 1) 1)
    reflectedWeights (hA u)
  have h := ae_comp_affine T.symm c' hd ((hS (A u)).trans hs)
  filter_upwards [h] with x hx
  have heq : T.symm (x - c) = T.symm x + c' := by simp [c', sub_eq_add_neg]
  simpa only [heq] using hx

private theorem norm_init_plane (x : V) : ‖init x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, EuclideanSpace.init_apply,
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  rfl

private theorem mem_cylinder_plane (x : V) :
    x ∈ cylinder 1 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
  rw [mem_cylinder, norm_init_plane]
  rfl

private def planeDiagonal (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) : V ≃L[ℝ] V :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  (e.trans ((LinearEquiv.piCongrRight
    (fun i ↦ LinearEquiv.smulOfNeZero ℝ ℝ (s i) (hs i))).trans
      e.symm)).toContinuousLinearEquiv

private theorem planeDiagonal_apply (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) (x : V) (i : Fin 2) :
    planeDiagonal s hs x i = s i * x i := rfl

private def planeSwap (i : Fin 2) : V ≃L[ℝ] V :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  (e.trans ((LinearEquiv.piCongrLeft' ℝ (fun _ : Fin 2 ↦ ℝ)
    (Equiv.swap i 1)).trans e.symm)).toContinuousLinearEquiv

private theorem planeSwap_apply (i j : Fin 2) (x : V) :
    planeSwap i x j = x (Equiv.swap i 1 j) := by
  change x ((Equiv.swap i 1).symm j) = _
  rw [Equiv.symm_swap]

private def normalScale (i : Fin 2) (m l : ℝ) (x : V) : V :=
  WithLp.toLp 2 (fun j ↦ if j = i then m + l * (x i - m) else x j)

private theorem normalScale_affine (i : Fin 2) (m l : ℝ) (hl : l ≠ 0) :
    normalScale i m l = fun x ↦
      planeDiagonal (fun j ↦ if j = i then l else 1)
        (fun j ↦ by by_cases hj : j = i <;> simp [hj, hl]) x +
          EuclideanSpace.single i (m - l * m) := by
  funext x
  ext j
  by_cases h : j = i
  · subst j
    simp [normalScale, planeDiagonal_apply]
    ring
  · simp [normalScale, planeDiagonal_apply, h]

private theorem ae_comp_normalScale {D E : Opens V} (i : Fin 2) (m l : ℝ) (hl : l ≠ 0)
    (h : MapsTo (normalScale i m l) (D : Set V) E) {P : V → Prop}
    (hP : ∀ᵐ x ∂μ[E], P x) : ∀ᵐ x ∂μ[D], P (normalScale i m l x) := by
  simp only [normalScale_affine i m l hl] at h ⊢
  exact ae_comp_affine _ _ h hP


private def otherAxis (i : Fin 2) : Fin 2 := Equiv.swap i 1 0

private theorem swap_normal (i : Fin 2) : Equiv.swap i 1 i = (1 : Fin 2) := by simp

private theorem otherAxis_ne (i : Fin 2) : otherAxis i ≠ i := by
  fin_cases i <;> decide

private theorem swap_otherAxis (i : Fin 2) : Equiv.swap i 1 (otherAxis i) = (0 : Fin 2) := by
  simp [otherAxis]

private theorem normalScale_apply_self (i : Fin 2) (m l : ℝ) (x : V) :
    normalScale i m l x i = m + l * (x i - m) := by simp [normalScale]

private theorem normalScale_apply_of_ne {i j : Fin 2} (h : j ≠ i) (m l : ℝ) (x : V) :
    normalScale i m l x j = x j := by simp [normalScale, h]

private def reflectAxisFun (i : Fin 2) (m δ : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  if 0 ≤ δ * (x i - m) then u x
  else ∑ j, reflectedWeights j * u (normalScale i m (reflectedScales j) x)

private theorem exists_reflectAxisH2 (i : Fin 2) (m s r t δ : ℝ)
    (hr : 0 < r) (ht : 0 < t) (hδ : |δ| = 1) {D E : Opens V}
    (hE : ∀ x : V, x ∈ E ↔ |x i - m| < r ∧ |x (otherAxis i) - s| < t)
    (hD : ∀ x : V, x ∈ D ↔ x ∈ E ∧ 0 < δ * (x i - m)) :
    ∃ R : H[D] →L[ℝ] H[E], ∀ u, fn (R u) =ᵐ[μ[E]] reflectAxisFun i m δ (fn u) := by
  have hδ₀ : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have hδ₂ : δ ^ 2 = 1 := by rw [← sq_abs, hδ, one_pow]
  let scales (j : Fin 2) : ℝ := if j = i then δ * r else t
  have hs (j : Fin 2) : scales j ≠ 0 := by
    by_cases hj : j = i
    · simpa only [scales, ite_eq_left hj] using mul_ne_zero hδ₀ hr.ne'
    · simpa only [scales, ite_eq_right hj] using ht.ne'
  let T := (planeSwap i).trans (planeDiagonal scales hs)
  let c : V := WithLp.toLp 2 (fun j ↦ if j = i then m else s)
  have hcoord (y : V) (j : Fin 2) :
      (T y + c) j = if j = i then δ * r * y 1 + m else t * y (Equiv.swap i 1 j) + s := by
    by_cases hj : j = i
    · simp [T, c, scales, planeDiagonal_apply, planeSwap_apply, hj]
    · simp [T, c, scales, planeDiagonal_apply, planeSwap_apply, hj]
  have hn (y : V) : (T y + c) i - m = δ * r * y 1 := by
    rw [hcoord, ite_eq_left rfl, add_sub_cancel_right]
  have hsign (y : V) : δ * ((T y + c) i - m) = r * y 1 := by
    rw [hn]
    calc
      δ * (δ * r * y 1) = δ ^ 2 * (r * y 1) := by ring
      _ = _ := by rw [hδ₂, one_mul]
  have htang (y : V) : (T y + c) (otherAxis i) - s = t * y 0 := by
    rw [hcoord, ite_eq_right (otherAxis_ne i), swap_otherAxis, add_sub_cancel_right]
  have hF (y : V) : T y + c ∈ E ↔ y ∈ cylinder 1 1 := by
    rw [hE, hn, htang, mem_cylinder_plane, abs_mul, abs_mul, abs_mul, hδ, one_mul,
      abs_of_pos hr, abs_of_pos ht, mul_lt_iff_lt_one_right hr,
      mul_lt_iff_lt_one_right ht, and_comm]
  have hF' (y : V) :
      T y + c ∈ D ↔ y ∈ posHalf (single (Fin.last 1) 1) (cylinder 1 1) := by
    rw [hD, hF, hsign, mul_pos_iff_of_pos_left hr]
    exact (show y ∈ (posHalf (single (Fin.last 1) 1) (cylinder 1 1) : Set V) ↔
      y ∈ (cylinder 1 1 : Set V) ∧ 0 < y 1 from mem_posHalf_last_iff).symm
  have heq (l : ℝ) (y : V) :
      normalScale i m l (T y + c) = T (scaleLast (d := 1) l y) + c := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [normalScale_apply_self, hn, hcoord, ite_eq_left rfl,
        show (1 : Fin 2) = Fin.last 1 by decide, scaleLast_apply_last]
      ring
    · have hlast : Equiv.swap i 1 j ≠ Fin.last 1 := by
        intro h
        exact hj ((Equiv.swap i 1).injective (h.trans (swap_normal i).symm))
      rw [normalScale_apply_of_ne hj, hcoord, hcoord, ite_eq_right hj, ite_eq_right hj,
        scaleLast_apply, ite_eq_right hlast]
  obtain ⟨R, hR⟩ := exists_transportedReflectionH2 T c
    (show affinePreimage T c D = _ by ext x; exact hF' x)
    (show affinePreimage T c E = _ by ext x; exact hF x)
  refine ⟨R, fun u ↦ ?_⟩
  filter_upwards [hR u] with x hx
  let y := T.symm (x - c)
  have hy : T y + c = x := by simp [y]
  have hxsign : δ * (x i - m) = r * y 1 := by rw [← hy, hsign]
  rw [hx]
  change _root_.higherReflection reflectedWeights reflectedScales (fun z ↦ fn u (T z + c)) y
    = reflectAxisFun i m δ (fn u) x
  by_cases h : 0 ≤ y 1
  · rw [higherReflection_of_nonneg _ _ (show 0 ≤ y (Fin.last 1) from h), reflectAxisFun,
      ite_eq_left (hxsign ▸ mul_nonneg hr.le h), hy]
  · rw [higherReflection_of_neg _ _ (show y (Fin.last 1) < 0 from lt_of_not_ge h), reflectAxisFun,
      ite_eq_right (hxsign ▸ not_le.mpr (mul_neg_of_pos_of_neg hr (lt_of_not_ge h)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, ← heq, hy]


private def rect (a b c d : ℝ) : Opens V := axisBox ![a, c] ![b, d]

private theorem mem_rect {a b c d : ℝ} {x : V} :
    x ∈ rect a b c d ↔ (a < x 0 ∧ x 0 < b) ∧ (c < x 1 ∧ x 1 < d) := by
  simp [rect, Fin.forall_fin_two]

/-- The open square $(-1,1)^2$ with its closed lower-left quadrant removed. The positive
horizontal and vertical axes in the square are part of the patch. -/
def reentrantUnitBox : Opens V := rect 0 1 (-1) 1 ⊔ rect (-1) 1 0 1

/-- A point belongs to the reentrant box exactly when it lies in the open square and at
least one coordinate is strictly positive. -/
theorem mem_reentrantUnitBox {x : V} :
    x ∈ reentrantUnitBox ↔ (|x 0| < 1 ∧ |x 1| < 1) ∧ (0 < x 0 ∨ 0 < x 1) := by
  change (x ∈ rect 0 1 (-1) 1 ∨ x ∈ rect (-1) 1 0 1) ↔ _
  rw [mem_rect, mem_rect, abs_lt, abs_lt]
  constructor
  · rintro (⟨⟨hx, hx'⟩, hy⟩ | ⟨hx, hy, hy'⟩)
    · exact ⟨⟨⟨by linarith, hx'⟩, hy⟩, Or.inl hx⟩
    · exact ⟨⟨hx, ⟨by linarith, hy'⟩⟩, Or.inr hy⟩
  · rintro ⟨⟨hx, hy⟩, h | h⟩
    · exact Or.inl ⟨⟨h, hx.2⟩, hy⟩
    · exact Or.inr ⟨hx, h, hy.2⟩

private abbrev unitSquare : Opens V := rect (-1) 1 (-1) 1

private abbrev rightHalf : Opens V := rect 0 1 (-1) 1

private abbrev upperHalf : Opens V := rect (-1) 1 0 1

private theorem right_half_mem {x : V} : x ∈ rightHalf ↔ x ∈ unitSquare ∧ 0 < x 0 := by
  simp only [mem_rect]
  constructor
  · rintro ⟨⟨hx, hx'⟩, hy⟩
    exact ⟨⟨⟨by linarith only [hx], hx'⟩, hy⟩, hx⟩
  · rintro ⟨⟨hx, hy⟩, hx'⟩
    exact ⟨⟨hx', hx.2⟩, hy⟩

private theorem upper_half_mem {x : V} : x ∈ upperHalf ↔ x ∈ unitSquare ∧ 0 < x 1 := by
  simp only [mem_rect]
  constructor
  · rintro ⟨hx, hy, hy'⟩
    exact ⟨⟨hx, ⟨by linarith only [hy], hy'⟩⟩, hy⟩
  · rintro ⟨⟨hx, hy⟩, hy'⟩
    exact ⟨hx, hy', hy.2⟩

private theorem right_le_square : rightHalf ≤ unitSquare :=
  fun _ hx ↦ (right_half_mem.1 hx).1

private theorem upper_le_square : upperHalf ≤ unitSquare :=
  fun _ hx ↦ (upper_half_mem.1 hx).1

private theorem ae_on_smaller {D E : Opens V} (h : D ≤ E) {f g : V → ℝ}
    (heq : f =ᵐ[μ[E]] g) : f =ᵐ[μ[D]] g :=
  ae_restrict_of_ae_restrict_of_subset h heq

private theorem reflection_agrees {D E : Opens V} (i : Fin 2) (m δ : ℝ)
    (hD : ∀ x : V, x ∈ D → x ∈ E ∧ 0 < δ * (x i - m))
    (R : H[D] →L[ℝ] H[E])
    (hR : ∀ u, fn (R u) =ᵐ[μ[E]] reflectAxisFun i m δ (fn u)) (u : H[D]) :
    fn (R u) =ᵐ[μ[D]] fn u := by
  have hsub : D ≤ E := fun x hx ↦ (hD x hx).1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hR u),
    ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
  rw [hx, reflectAxisFun, ite_eq_left (hD x hxD).2.le]

private theorem reflect_y_congr_right {f g : V → ℝ}
    (hfg : f =ᵐ[μ[rightHalf ⊓ upperHalf]] g) :
    reflectAxisFun 1 0 1 f =ᵐ[μ[rightHalf]] reflectAxisFun 1 0 1 g := by
  let Neg : Opens V := rightHalf ⊓
    ⟨{x : V | x 1 < 0}, isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const⟩
  have hmaps (j : Fin 2) :
      MapsTo (normalScale 1 0 (reflectedScales j)) (Neg : Set V)
        ((rightHalf ⊓ upperHalf : Opens V) : Set V) := by
    intro x hx
    have hxR : x ∈ rightHalf := hx.1
    have hxneg : x 1 < 0 := hx.2
    have hxcoord := mem_rect.1 hxR
    have hp : 0 < reflectedScales j * x 1 := mul_pos_of_neg_of_neg (reflectedScales_neg j) hxneg
    have hlt : reflectedScales j * x 1 < 1 := by
      calc
        reflectedScales j * x 1 = (-reflectedScales j) * (-x 1) := by ring
        _ ≤ 1 * (-x 1) := mul_le_mul_of_nonneg_right (by linarith [reflectedScales_ge j])
          (neg_nonneg.mpr hxneg.le)
        _ < 1 := by linarith only [hxcoord.2.1]
    change normalScale 1 0 (reflectedScales j) x ∈ rightHalf ∧
      normalScale 1 0 (reflectedScales j) x ∈ upperHalf
    simp only [mem_rect, normalScale_apply_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      normalScale_apply_self, sub_zero, zero_add]
    exact ⟨⟨hxcoord.1, by linarith, hlt⟩, ⟨⟨by linarith, hxcoord.1.2⟩, hp, hlt⟩⟩
  have hnegative (j : Fin 2) := (ae_restrict_iff' Neg.isOpen.measurableSet).1
    (ae_comp_normalScale 1 0 (reflectedScales j) (reflectedScales_neg j).ne (hmaps j) hfg)
  have hpositive := (ae_restrict_iff'
    (rightHalf ⊓ upperHalf : Opens V).isOpen.measurableSet).1 hfg
  filter_upwards [ae_restrict_mem rightHalf.isOpen.measurableSet,
    ae_restrict_of_ae (ae_apply_last_ne_zero (d := 1)), ae_restrict_of_ae (ae_all_iff.2 hnegative),
    ae_restrict_of_ae hpositive] with x hx hx₁ hn hp
  rcases lt_or_gt_of_ne hx₁ with h | h
  · have h' : ¬ 0 ≤ (1 : ℝ) * (x 1 - 0) := by simpa using not_le.mpr h
    rw [reflectAxisFun, reflectAxisFun, ite_eq_right h', ite_eq_right h']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hn j ⟨hx, h⟩]
  · have h' : 0 ≤ (1 : ℝ) * (x 1 - 0) := by simpa using h.le
    rw [reflectAxisFun, reflectAxisFun, ite_eq_left h', ite_eq_left h']
    exact hp ⟨hx, upper_half_mem.2 ⟨right_le_square hx, h⟩⟩

/-- The canonical reentrant patch has a bounded linear second-order Sobolev extension to its
containing square. Reflect the right and upper halfboxes and subtract the upper reflection of
the restriction of the first extension. This correction equals the first extension on the upper
halfbox and the second extension on the right halfbox. -/
theorem exists_reentrantUnitBoxExtensionH2 :
    ∃ E : H[reentrantUnitBox] →L[ℝ] H[axisBox (fun _ ↦ -1) (fun _ ↦ 1)], ∀ u,
      fn (E u) =ᵐ[μ[reentrantUnitBox]] fn u := by
  have hbox : (axisBox (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1)) = unitSquare := by
    ext x
    simp [Fin.forall_fin_two, mem_rect]
  rw [hbox]
  have hright (x : V) : x ∈ rightHalf ↔ x ∈ unitSquare ∧ 0 < (1 : ℝ) * (x 0 - 0) := by
    simpa only [sub_zero, one_mul] using (right_half_mem (x := x))
  have hupper (x : V) : x ∈ upperHalf ↔ x ∈ unitSquare ∧ 0 < (1 : ℝ) * (x 1 - 0) := by
    simpa only [sub_zero, one_mul] using (upper_half_mem (x := x))
  obtain ⟨X, hX⟩ := exists_reflectAxisH2 0 0 0 1 1 1 zero_lt_one zero_lt_one (by norm_num)
    (fun x ↦ by
      have h : otherAxis 0 = 1 := by decide
      simp only [h, sub_zero, abs_lt, mem_rect]) hright
  obtain ⟨Y, hY⟩ := exists_reflectAxisH2 1 0 0 1 1 1 zero_lt_one zero_lt_one (by norm_num)
    (fun x ↦ by
      have h : otherAxis 1 = 0 := by decide
      simp only [h, sub_zero, abs_lt, mem_rect, and_comm]) hupper
  let X' := X.comp (restrictL ℝ B 2 2 volume (le_sup_left : rightHalf ≤ reentrantUnitBox))
  let Y' := Y.comp (restrictL ℝ B 2 2 volume (le_sup_right : upperHalf ≤ reentrantUnitBox))
  let ρ := restrictL ℝ B 2 2 volume (upper_le_square)
  let C := Y.comp (ρ.comp X')
  refine ⟨X' + Y' - C, fun u ↦ ?_⟩
  have hx : fn (X' u) =ᵐ[μ[rightHalf]] fn u :=
    (reflection_agrees 0 0 1 (fun x hx ↦ (hright x).1 hx) X hX _).trans (fn_restrictL _ u)
  have hy : fn (Y' u) =ᵐ[μ[upperHalf]] fn u :=
    (reflection_agrees 1 0 1 (fun x hx ↦ (hupper x).1 hx) Y hY _).trans (fn_restrictL _ u)
  have hcu : fn (C u) =ᵐ[μ[upperHalf]] fn (X' u) :=
    (reflection_agrees 1 0 1 (fun x hx ↦ (hupper x).1 hx) Y hY _).trans
      (fn_restrictL _ (X' u))
  have hinput : fn (ρ (X' u)) =ᵐ[μ[rightHalf ⊓ upperHalf]]
      fn (restrictL ℝ B 2 2 volume (le_sup_right : upperHalf ≤ reentrantUnitBox) u) :=
    ((ae_on_smaller inf_le_right (fn_restrictL _ (X' u))).trans
      (ae_on_smaller inf_le_left hx)).trans (ae_on_smaller inf_le_right (fn_restrictL _ u)).symm
  have hcr : fn (C u) =ᵐ[μ[rightHalf]] fn (Y' u) :=
    (ae_on_smaller right_le_square (hY (ρ (X' u)))).trans
      ((reflect_y_congr_right hinput).trans
        (ae_on_smaller right_le_square
          (hY (restrictL ℝ B 2 2 volume (le_sup_right : upperHalf ≤ reentrantUnitBox) u))).symm)
  have hsum : fn ((X' + Y' - C) u) =ᵐ[μ[unitSquare]]
      fun x ↦ fn (X' u) x + fn (Y' u) x - fn (C u) x := by
    change fn (X' u + Y' u - C u) =ᵐ[μ[unitSquare]] _
    exact (fn_sub _ _).trans ((fn_add _ _).sub (EventuallyEq.rfl))
  change ∀ᵐ x ∂(volume : Measure V).restrict ((rightHalf : Set V) ∪ upperHalf),
    fn ((X' + Y' - C) u) x = fn u x
  rw [ae_restrict_union_iff]
  constructor
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset right_le_square hsum, hx, hcr]
      with x hs hx hc
    rw [hs, hc, add_sub_cancel_right]
    exact hx
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset upper_le_square hsum, hy, hcu]
      with x hs hy hc
    rw [hs, hc, add_sub_cancel_left]
    exact hy


/-- A bounded linear second-order Sobolev extension between two specified open sets. -/
private def HasH2ExtensionTo (D E : Opens V) : Prop :=
  ∃ R : H[D] →L[ℝ] H[E], ∀ u, fn (R u) =ᵐ[μ[D]] fn u

private theorem HasH2ExtensionTo.trans {D E G : Opens V} (hDE : D ≤ E)
    (h : HasH2ExtensionTo D E) (h' : HasH2ExtensionTo E G) : HasH2ExtensionTo D G := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := h'
  exact ⟨S.comp R, fun u ↦ (ae_on_smaller hDE (hS (R u))).trans (hR u)⟩

private theorem hasH2ExtensionTo_of_closure_subset {D E : Opens V}
    (hK : IsCompact (closure (D : Set V))) (hDE : closure (D : Set V) ⊆ (E : Set V))
    (h : HasH2ExtensionTo D E) : IsSobolevExtensionDomainOfOrder 2 2 2 D := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨χ, hχ, hχ₁, hχc, hχE⟩ :=
    hK.exists_contDiff_eqOn_one_hasCompactSupport E.isOpen hDE
  have hcut : ∀ v : H[E], MemSobolevMultiIndex B
      ((E : Set V).indicator (fun x ↦ χ x • fn v x)) 2 2 (⊤ : Opens V) volume :=
    fun v ↦ MemSobolevMultiIndex.indicator_smul_of_tsupport_subset (by norm_num) le_top
      hχ hχc (fun _ hx ↦ hχE hx.1) (memSobolevMultiIndex v)
  let hχ₁' : IsSobolevCutoff E χ :=
    IsSobolevCutoff.of_hasCompactSupport (hχ.of_le (by simp)) hχc hχE
  let S₁ : H₁[E] →L[ℝ] H₁[⊤] := extendZeroMulL ℝ B 2 volume hχ₁'
  have hS₁ (v : H[E]) :
      fn (S₁ (toLowerOrderL ℝ B 2 E volume (by decide : 1 ≤ 2) v))
        =ᵐ[μ[⊤]] (E : Set V).indicator (fun x ↦ χ x • fn v x) := by
    exact ae_restrict_of_ae (fn_extendZeroMulL hχ₁' _)
  obtain ⟨S, hS⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) S₁
    (fun v ↦ (hcut v).congr_ae (hS₁ v).symm)
  refine ⟨S.comp R, fun u ↦ ?_⟩
  have hle : D ≤ E := fun _ hx ↦ hDE (subset_closure hx)
  filter_upwards [ae_on_smaller le_top ((hS (R u)).trans (hS₁ (R u))),
    ae_restrict_mem D.isOpen.measurableSet, hR u] with x hx hxD hxe
  change fn (S (R u)) x = fn u x
  rw [hx, indicator_of_mem (hle hxD), hχ₁ (subset_closure hxD), Pi.one_apply, one_smul, hxe]

private theorem mem_axisBox_ordered (i : Fin 2) (a b : Fin 2 → ℝ) (x : V) :
    x ∈ axisBox a b ↔ (a i < x i ∧ x i < b i) ∧
      (a (otherAxis i) < x (otherAxis i) ∧ x (otherAxis i) < b (otherAxis i)) := by
  have h0 : otherAxis 0 = 1 := by decide
  have h1 : otherAxis 1 = 0 := by decide
  fin_cases i <;> simp [Fin.forall_fin_two, h0, h1, and_comm]

private def expandLower (a b : Fin 2 → ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  Function.update a i (2 * a i - b i)

private def expandUpper (a b : Fin 2 → ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  Function.update b i (2 * b i - a i)

private theorem expandLower_le (a b : Fin 2 → ℝ) (hab : ∀ i, a i < b i) (i : Fin 2) :
    ∀ j, expandLower a b i j ≤ a j := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [expandLower, Function.update_self]
    linarith only [hab i]
  · simp [expandLower, Function.update_of_ne h]

private theorem le_expandUpper (a b : Fin 2 → ℝ) (hab : ∀ i, a i < b i) (i : Fin 2) :
    ∀ j, b j ≤ expandUpper a b i j := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [expandUpper, Function.update_self]
    linarith only [hab i]
  · simp [expandUpper, Function.update_of_ne h]

private theorem axisBox_mono {a b c d : Fin 2 → ℝ}
    (ha : ∀ j, c j ≤ a j) (hb : ∀ j, b j ≤ d j) : axisBox a b ≤ axisBox c d := by
  intro x hx
  exact mem_axisBox.2 fun j ↦
    ⟨lt_of_le_of_lt (ha j) ((mem_axisBox.1 hx) j).1,
      lt_of_lt_of_le ((mem_axisBox.1 hx) j).2 (hb j)⟩

private theorem HasH2ExtensionTo.of_expandLower (a b : Fin 2 → ℝ)
    (hab : ∀ i, a i < b i) (i : Fin 2) :
    HasH2ExtensionTo (axisBox a b) (axisBox (expandLower a b i) b) := by
  let j := otherAxis i
  let m := a i
  let r := b i - a i
  let s := (a j + b j) / 2
  let t := (b j - a j) / 2
  have hr : 0 < r := sub_pos.mpr (hab i)
  have ht : 0 < t := half_pos (sub_pos.mpr (hab j))
  have hE (x : V) : x ∈ axisBox (expandLower a b i) b ↔
      |x i - m| < r ∧ |x (otherAxis i) - s| < t := by
    simp only [mem_axisBox_ordered i, expandLower, Function.update_self,
      Function.update_of_ne (otherAxis_ne i), abs_lt, m, r, s, t, j]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
      exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
        by linarith only [h₃], by linarith only [h₄]⟩
  have hD (x : V) : x ∈ axisBox a b ↔
      x ∈ axisBox (expandLower a b i) b ∧ 0 < (1 : ℝ) * (x i - m) := by
    simp only [mem_axisBox_ordered i, expandLower, Function.update_self,
      Function.update_of_ne (otherAxis_ne i), one_mul, m, sub_pos]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hj⟩
      exact ⟨⟨⟨by linarith only [hab i, hlo], hhi⟩, hj⟩, hlo⟩
    · rintro ⟨⟨⟨_, hhi⟩, hj⟩, hlo⟩
      exact ⟨⟨hlo, hhi⟩, hj⟩
  obtain ⟨R, hR⟩ := exists_reflectAxisH2 i m s r t 1 hr ht (by norm_num) hE hD
  exact ⟨R, reflection_agrees i m 1 (fun x ↦ (hD x).1) R hR⟩

private theorem HasH2ExtensionTo.of_expandUpper (a b : Fin 2 → ℝ)
    (hab : ∀ i, a i < b i) (i : Fin 2) :
    HasH2ExtensionTo (axisBox a b) (axisBox a (expandUpper a b i)) := by
  let j := otherAxis i
  let m := b i
  let r := b i - a i
  let s := (a j + b j) / 2
  let t := (b j - a j) / 2
  have hr : 0 < r := sub_pos.mpr (hab i)
  have ht : 0 < t := half_pos (sub_pos.mpr (hab j))
  have hE (x : V) : x ∈ axisBox a (expandUpper a b i) ↔
      |x i - m| < r ∧ |x (otherAxis i) - s| < t := by
    simp only [mem_axisBox_ordered i, expandUpper, Function.update_self,
      Function.update_of_ne (otherAxis_ne i), abs_lt, m, r, s, t, j]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
      exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
        by linarith only [h₃], by linarith only [h₄]⟩
  have hD (x : V) : x ∈ axisBox a b ↔
      x ∈ axisBox a (expandUpper a b i) ∧ 0 < (-1 : ℝ) * (x i - m) := by
    simp only [mem_axisBox_ordered i, expandUpper, Function.update_self,
      Function.update_of_ne (otherAxis_ne i), neg_one_mul, m, neg_pos, sub_neg]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hj⟩
      exact ⟨⟨⟨hlo, by linarith only [hab i, hhi]⟩, hj⟩, hhi⟩
    · rintro ⟨⟨⟨hlo, _⟩, hj⟩, hhi⟩
      exact ⟨⟨hlo, hhi⟩, hj⟩
  obtain ⟨R, hR⟩ := exists_reflectAxisH2 i m s r t (-1) hr ht (by norm_num) hE hD
  exact ⟨R, reflection_agrees i m (-1) (fun x ↦ (hD x).1) R hR⟩

/-- Every nondegenerate planar coordinate box admits bounded linear $H^2$ extension to the
plane. Extend by reflection at both ends of each coordinate interval, then use a smooth cutoff
which is one on the original closed box. -/
theorem isSobolevExtensionDomainOfOrder_axisBoxH2 (a b : Fin 2 → ℝ)
    (hab : ∀ i, a i < b i) : IsSobolevExtensionDomainOfOrder 2 2 2 (axisBox a b) := by
  let a₀ := expandLower a b 0
  have h₀ : ∀ j, a₀ j ≤ a j := expandLower_le a b hab 0
  have hab₀ (j : Fin 2) : a₀ j < b j := (h₀ j).trans_lt (hab j)
  let b₀ := expandUpper a₀ b 0
  have h₁ : ∀ j, b j ≤ b₀ j := le_expandUpper a₀ b hab₀ 0
  have hab₁ (j : Fin 2) : a₀ j < b₀ j := (hab₀ j).trans_le (h₁ j)
  let a₁ := expandLower a₀ b₀ 1
  have h₂ : ∀ j, a₁ j ≤ a₀ j := expandLower_le a₀ b₀ hab₁ 1
  have hab₂ (j : Fin 2) : a₁ j < b₀ j := (h₂ j).trans_lt (hab₁ j)
  let b₁ := expandUpper a₁ b₀ 1
  have h : HasH2ExtensionTo (axisBox a b) (axisBox a₁ b₁) :=
    (HasH2ExtensionTo.of_expandLower a b hab 0).trans (axisBox_mono h₀ fun _ ↦ le_rfl)
      ((HasH2ExtensionTo.of_expandUpper a₀ b hab₀ 0).trans (axisBox_mono (fun _ ↦ le_rfl) h₁)
        ((HasH2ExtensionTo.of_expandLower a₀ b₀ hab₁ 1).trans
          (axisBox_mono h₂ fun _ ↦ le_rfl) (HasH2ExtensionTo.of_expandUpper a₁ b₀ hab₂ 1)))
  refine hasH2ExtensionTo_of_closure_subset (axisBox_isBounded a b).isCompact_closure ?_ h
  have hlow (j : Fin 2) : a₁ j < a j := by
    fin_cases j <;> simp [a₁, b₀, a₀, expandLower, expandUpper] <;>
      linarith only [hab 0, hab 1]
  have hhigh (j : Fin 2) : b j < b₁ j := by
    fin_cases j <;> simp [a₁, b₁, b₀, a₀, expandLower, expandUpper] <;>
      linarith only [hab 0, hab 1]
  intro x hx
  exact mem_axisBox.2 fun j ↦
    ⟨(hlow j).trans_le (closure_axisBox_subset a b hx j).1,
      (closure_axisBox_subset a b hx j).2.trans_lt (hhigh j)⟩

/-- The canonical reentrant rectangular patch is an $H^2$ extension domain. -/
theorem isSobolevExtensionDomainOfOrder_reentrantUnitBox :
    IsSobolevExtensionDomainOfOrder 2 2 2 reentrantUnitBox := by
  let S := axisBox (fun _ : Fin 2 ↦ -1) (fun _ ↦ 1)
  have hsub : reentrantUnitBox ≤ S := by
    intro x hx
    have h := (mem_reentrantUnitBox.1 hx).1
    rw [abs_lt, abs_lt] at h
    exact mem_axisBox.2 (Fin.forall_fin_two.2 h)
  exact HasH2ExtensionTo.trans hsub exists_reentrantUnitBoxExtensionH2
    (isSobolevExtensionDomainOfOrder_axisBoxH2 _ _ (fun _ ↦ by norm_num))


/-- Bounded linear $H^2$ extension in the plane is preserved under invertible affine changes
of variables. -/
theorem isSobolevExtensionDomainOfOrder_affinePreimageH2 {D : Opens V}
    (hD : IsSobolevExtensionDomainOfOrder 2 2 2 D) (T : V ≃L[ℝ] V) (c : V) :
    IsSobolevExtensionDomainOfOrder 2 2 2 (affinePreimage T c D) := by
  let D' := affinePreimage T c D
  let c' := -T.symm c
  obtain ⟨P, hP⟩ := hD
  obtain ⟨A, hA⟩ := exists_compAffineH2_of_eq T.symm c' (affinePreimage_symm T c D)
  obtain ⟨S, hS⟩ := exists_compAffineH2_of_eq T c
    (show affinePreimage T c (⊤ : Opens V) = ⊤ by ext x; simp)
  refine ⟨S.comp (P.comp A), fun u ↦ ?_⟩
  have hmaps : MapsTo (fun x ↦ T x + c) (D' : Set V) D := fun _ hx ↦ hx
  have hp := ae_comp_affine T c hmaps (hP (A u))
  have ha := ae_comp_affine T c hmaps (hA u)
  have h : fn (S (P (A u))) =ᵐ[μ[D']] fun x ↦ fn (P (A u)) (T x + c) :=
    ae_on_smaller le_top (hS (P (A u)))
  filter_upwards [h, hp, ha] with x hx hx' hx''
  change fn (S (P (A u))) x = fn u x
  rw [hx, hx', hx'']
  simp [c']

/-- A translated rectangular patch with precisely three occupied quadrants, of arbitrary
positive horizontal and vertical radii, admits a bounded linear $H^2$ extension to the plane.
The signs identify the two inward halfboxes whose union is the patch. -/
theorem isSobolevExtensionDomainOfOrder_reentrantAxisBoxH2 {D : Opens V}
    (z : V) (r s : Fin 2 → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, |s i| = 1)
    (hD : ∀ x : V, x ∈ D ↔ (∀ i : Fin 2, |x i - z i| < r i) ∧
      (0 < s 0 * (x 0 - z 0) ∨ 0 < s 1 * (x 1 - z 1))) :
    IsSobolevExtensionDomainOfOrder 2 2 2 D := by
  have hs₀ (i : Fin 2) : s i ≠ 0 := by
    intro h
    simpa [h] using hs i
  let T := planeDiagonal (fun i ↦ s i * r i) (fun i ↦ mul_ne_zero (hs₀ i) (hr i).ne')
  have hcoord (x : V) (i : Fin 2) : (T x + z) i - z i = s i * r i * x i := by
    simp [T, planeDiagonal_apply]
  have hbound (x : V) (i : Fin 2) : |s i * r i * x i| < r i ↔ |x i| < 1 := by
    rw [abs_mul, abs_mul, hs i, one_mul, abs_of_pos (hr i), mul_lt_iff_lt_one_right (hr i)]
  have hpos (x : V) (i : Fin 2) : 0 < s i * (s i * r i * x i) ↔ 0 < x i := by
    have hsq : s i ^ 2 = 1 := by rw [← sq_abs, hs i, one_pow]
    rw [show s i * (s i * r i * x i) = s i ^ 2 * (r i * x i) by ring, hsq, one_mul,
      mul_pos_iff_of_pos_left (hr i)]
  have hpre : affinePreimage T z D = reentrantUnitBox := by
    ext x
    change T x + z ∈ D ↔ x ∈ reentrantUnitBox
    rw [hD, mem_reentrantUnitBox]
    simp only [hcoord, hbound, hpos, Fin.forall_fin_two]
  have h := isSobolevExtensionDomainOfOrder_affinePreimageH2
    isSobolevExtensionDomainOfOrder_reentrantUnitBox T.symm (-T.symm z)
  rwa [← hpre, affinePreimage_symm] at h

end SobolevEuclidean
