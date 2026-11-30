/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticBranch

/-!
# Simple quadratic folds and conforming Galerkin approximation

For a mixed equation linear in its parameter and quadratic in its state,
the state equation, null equation, and scalar normalization form one
quadratic equation on a product space.
-/

open Filter
open scoped Topology

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] Dual[X]

/-- A parameter, state, and normalized null-vector candidate. -/
abbrev FoldState (X : Type*) := ℝ × X × X

local notation "T" => FoldState X
local notation "FoldForm" => T →L[ℝ] Dual[T]

private abbrev coordR : T →L[ℝ] ℝ := fst ℝ ℝ (X × X)
private abbrev coordX : T →L[ℝ] X := (fst ℝ X X).comp (snd ℝ ℝ (X × X))
private abbrev coordK : T →L[ℝ] X := (snd ℝ X X).comp (snd ℝ ℝ (X × X))

/-- The linear state derivative at parameter ν and state x. -/
def foldStateJacobian (A D : Form) (B : X →L[ℝ] Form) (ν : ℝ) (x : X) : Form :=
  A + ν • D + (B x + B.flip x)

/-- The kernel is spanned by the normalized null vector. The parameter
direction spans a complement to the range, and the state curvature has
a nonzero component in this complement. -/
structure IsSimpleQuadraticFold (J : Form) (param curve : Dual[X])
    (normalization : Dual[X]) (k : X) : Prop where
  null : J k = 0
  normalized : normalization k = 1
  kernel : ∀ v, J v = 0 → v = normalization v • k
  transverse : param ∉ LinearMap.range J.toLinearMap
  curvature : curve ∉ LinearMap.range J.toLinearMap
  range_add_parameter : ∀ g, ∃ (t : ℝ) (v : X), J v + t • param = g

private def liftThree (B : X →L[ℝ] Form) (p q r : T →L[ℝ] X) :
    T →L[ℝ] FoldForm :=
  let post := compL ℝ X Dual[X] Dual[T] ((compL ℝ T X ℝ).flip r)
  let pre := (compL ℝ T X Dual[T]).flip q
  (pre.comp (post.comp B)).comp p

private theorem liftThree_apply (B : X →L[ℝ] Form) (p q r : T →L[ℝ] X) (x y w : T) :
    liftThree B p q r x y w = B (p x) (q y) (r w) := rfl

private def weightForm (D : FoldForm) : T →L[ℝ] FoldForm :=
  ((lsmul ℝ ℝ : ℝ →L[ℝ] FoldForm →L[ℝ] FoldForm).flip D).comp coordR

private theorem weightForm_apply (D : FoldForm) (x y w : T) :
    weightForm D x y w = x.1 * D y w := rfl

/-- The linear terms of the state, null-vector, and normalization rows. -/
def foldLinear (A : Form) (normalization : Dual[X]) : FoldForm :=
  A.bilinearComp coordX coordX + A.bilinearComp coordK coordK +
    (normalization.comp (coordK (X := X))).smulRight (coordR (X := X))

/-- The quadratic terms of the state and null-vector rows. -/
def foldQuadratic (D : Form) (B : X →L[ℝ] Form) : T →L[ℝ] FoldForm :=
  weightForm (D.bilinearComp coordX coordX) + liftThree B coordX coordX coordX +
    weightForm (D.bilinearComp coordK coordK) + liftThree B coordX coordK coordK +
    liftThree B coordK coordX coordK

/-- Package the scalar, state, and null-vector row loads as one functional. -/
def foldLoad (s : ℝ) (f g : Dual[X]) : Dual[T] :=
  s • coordR + f.comp coordX + g.comp coordK

/-- Evaluating the assembled load adds its scalar, state, and null-vector pairings. -/
theorem foldLoad_apply (s : ℝ) (f g : Dual[X]) (w : T) :
    foldLoad s f g w = s * w.1 + f w.2.1 + g w.2.2 := rfl

private theorem foldLoad_injective {s t : ℝ} {f g f' g' : Dual[X]}
    (h : foldLoad s f g = foldLoad t f' g') : s = t ∧ f = f' ∧ g = g' := by
  refine ⟨?_, ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · simpa only [foldLoad_apply, mul_one, map_zero, add_zero]
      using DFunLike.congr_fun h (1, 0, 0)
  · simpa only [foldLoad_apply, mul_zero, map_zero, zero_add, add_zero]
      using DFunLike.congr_fun h (0, v, 0)
  · simpa only [foldLoad_apply, mul_zero, map_zero, zero_add]
      using DFunLike.congr_fun h (0, 0, w)

private theorem foldLoad_decomp (F : Dual[T]) :
    foldLoad (F (1, 0, 0))
      (F.comp ((inr ℝ ℝ (X × X)).comp (inl ℝ X X)))
      (F.comp ((inr ℝ ℝ (X × X)).comp (inr ℝ X X))) = F := by
  apply ContinuousLinearMap.ext
  rintro ⟨s, v, w⟩
  have h : (s, v, w) = s • ((1, 0, 0) : T) + (0, v, 0) + (0, 0, w) := by
    simp
  rw [foldLoad_apply]
  change F (1, 0, 0) * s + F (0, v, 0) + F (0, 0, w) = _
  calc
    _ = F (s • (1, 0, 0) + (0, v, 0) + (0, 0, w)) := by
      rw [map_add, map_add, map_smul, smul_eq_mul, mul_comm s]
    _ = F (s, v, w) := congrArg F h.symm

/-- The normalized fold rows are exactly the quadratic Galerkin residual. -/
theorem foldEquation_rows (A D : Form) (B : X →L[ℝ] Form) (l : Dual[X]) (z : T) :
    foldLinear A l z + foldQuadratic D B z z =
      foldLoad (l z.2.2) (A z.2.1 + z.1 • D z.2.1 + B z.2.1 z.2.1)
        (foldStateJacobian A D B z.1 z.2.1 z.2.2) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [foldLinear, foldQuadratic, foldLoad_apply, foldStateJacobian,
    liftThree_apply, weightForm_apply, bilinearComp_apply, smulRight_apply,
    comp_apply, coordR, coe_fst', coe_snd', flip_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of the augmented quadratic equation. -/
def foldJacobian (A D : Form) (B : X →L[ℝ] Form) (l : Dual[X]) (z : T) : FoldForm :=
  foldLinear A l + (foldQuadratic D B z + (foldQuadratic D B).flip z)

/-- The three rows of the augmented derivative, with the two repeated
diagonal blocks equal to the state derivative. -/
theorem foldJacobian_rows (A D : Form) (B : X →L[ℝ] Form) (l : Dual[X]) (z d : T) :
    let J := foldStateJacobian A D B z.1 z.2.1
    foldJacobian A D B l z d =
      foldLoad (l d.2.2) (J d.2.1 + d.1 • D z.2.1)
        (J d.2.2 + (B d.2.1 z.2.2 + B z.2.2 d.2.1) + d.1 • D z.2.2) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [foldJacobian, foldLinear, foldQuadratic, foldLoad_apply, foldStateJacobian,
    liftThree_apply, weightForm_apply, bilinearComp_apply, smulRight_apply,
    comp_apply, coordR, coe_fst', coe_snd', flip_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_quadratic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (x : X) :
    HasFDerivAt (fun y => B y y) (B x + B.flip x) x := by
  have hb : B.precompR X x (ContinuousLinearMap.id ℝ X) +
      B.precompL X (ContinuousLinearMap.id ℝ X) x = B x + B.flip x := by
    ext y
    rfl
  simpa only [id_eq, hb] using
    B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)

/-- The null equation uses the derivative in the physical state at fixed parameter. -/
theorem hasFDerivAt_foldStateJacobian (A D : Form) (B : X →L[ℝ] Form)
    (ν : ℝ) (x : X) (f : Dual[X]) :
    HasFDerivAt (fun y => A y + ν • D y + B y y - f) (foldStateJacobian A D B ν x) x :=
  ((A.hasFDerivAt.add (D.hasFDerivAt.const_smul ν)).add
    (hasFDerivAt_quadratic B x)).sub_const f

/-- The bordered operator is the derivative of the full augmented residual. -/
theorem hasFDerivAt_foldJacobian (A D : Form) (B : X →L[ℝ] Form)
    (l f : Dual[X]) (z : T) :
    HasFDerivAt (fun w => foldLinear A l w + foldQuadratic D B w w - foldLoad 1 f 0)
      (foldJacobian A D B l z) z :=
  ((foldLinear A l).hasFDerivAt.add (hasFDerivAt_quadratic (foldQuadratic D B) z)).sub_const _

private theorem smul_mem_range_iff (J : Form) {t : ℝ} (ht : t ≠ 0) (a : Dual[X]) :
    t • a ∈ LinearMap.range J.toLinearMap ↔ a ∈ LinearMap.range J.toLinearMap := by
  constructor
  · intro h
    have := (LinearMap.range J.toLinearMap).smul_mem t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
  · exact (LinearMap.range J.toLinearMap).smul_mem t

private theorem firstRow_zero {J : Form} {a : Dual[X]}
    (ha : a ∉ LinearMap.range J.toLinearMap) {t : ℝ} {v : X} (h : J v + t • a = 0) :
    t = 0 ∧ J v = 0 := by
  have ht : t = 0 := by
    by_contra ht
    apply ha
    apply (smul_mem_range_iff J ht a).mp
    refine ⟨-v, ?_⟩
    change J (-v) = t • a
    rw [map_neg, ← eq_neg_of_add_eq_zero_right h]
  exact ⟨ht, by simpa only [ht, zero_smul, add_zero] using h⟩

private theorem bordered_bijective {J K : Form} {a b l : Dual[X]} {k : X}
    (h : IsSimpleQuadraticFold J a (K k) l k) (F : FoldForm)
    (hF : ∀ d : T, F d = foldLoad (l d.2.2) (J d.2.1 + d.1 • a)
      (J d.2.2 + K d.2.1 + d.1 • b)) : Function.Bijective F := by
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro d hd
    have he : foldLoad (l d.2.2) (J d.2.1 + d.1 • a)
        (J d.2.2 + K d.2.1 + d.1 • b) = foldLoad 0 0 0 :=
      (hF d).symm.trans (hd.trans (by simp [foldLoad]))
    obtain ⟨hl, hfirst, hsecond⟩ := foldLoad_injective he
    obtain ⟨ht, hv⟩ := firstRow_zero h.transverse hfirst
    have hv' := h.kernel d.2.1 hv
    have heq : J d.2.2 + (l d.2.1) • K k = 0 := by
      rw [← map_smul, ← hv']
      simpa only [ht, zero_smul, add_zero] using hsecond
    obtain ⟨ht', hw⟩ := firstRow_zero h.curvature heq
    have hw' := h.kernel d.2.2 hw
    have huv : d.2.1 = 0 := by rw [hv', ht', zero_smul]
    have huw : d.2.2 = 0 := by rw [hw', hl, zero_smul]
    exact Prod.ext ht (Prod.ext huv huw)
  · intro g
    let f : Dual[X] := g.comp ((inr ℝ ℝ (X × X)).comp (inl ℝ X X))
    let f' : Dual[X] := g.comp ((inr ℝ ℝ (X × X)).comp (inr ℝ X X))
    obtain ⟨t, v, hv⟩ := h.range_add_parameter f
    obtain ⟨r, w, hw⟩ := h.range_add_parameter (f' - K v - t • b)
    obtain ⟨δ, k', hk'⟩ := h.range_add_parameter (K k)
    have hδ : δ ≠ 0 := by
      intro he
      apply h.curvature
      refine ⟨k', ?_⟩
      change J k' = K k
      simpa only [he, zero_smul, add_zero] using hk'
    let c := r / δ
    have hc : c * δ = r := div_mul_cancel₀ r hδ
    let w' := w - c • k'
    let s := g (1, 0, 0)
    refine ⟨(t, v + c • k, w' + (s - l w') • k), ?_⟩
    have hn : l (w' + (s - l w') • k) = s := by
      rw [map_add, map_smul, h.normalized, smul_eq_mul, mul_one, add_sub_cancel]
    have h₁ : J (v + c • k) + t • a = f := by
      simpa only [map_add, map_smul, h.null, smul_zero, add_zero] using hv
    have h₂ : J (w' + (s - l w') • k) + K (v + c • k) + t • b = f' := by
      simp only [w', map_add, map_sub, map_smul, h.null, smul_zero, add_zero]
      rw [← hk', smul_add, smul_smul, hc]
      calc
        _ = (J w + r • a) + K v + t • b := by abel
        _ = f' := by rw [hw]; abel
    rw [hF, hn, h₁, h₂]
    exact foldLoad_decomp g

/-- The standard geometric fold conditions make the normalized augmented
derivative continuously invertible. -/
theorem foldJacobian_isInvertible [CompleteSpace X]
    (A D : Form) (B : X →L[ℝ] Form) (l : Dual[X]) (z : T)
    (h : IsSimpleQuadraticFold (foldStateJacobian A D B z.1 z.2.1)
      (D z.2.1) (B z.2.2 z.2.2 + B z.2.2 z.2.2) l z.2.2) :
    (foldJacobian A D B l z).IsInvertible := by
  let K : Form := B.flip z.2.2 + B z.2.2
  have hb : Function.Bijective (foldJacobian A D B l z) :=
    bordered_bijective (K := K) (b := D z.2.2) h _ (foldJacobian_rows A D B l z)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩

end
end NonlinearGalerkin
