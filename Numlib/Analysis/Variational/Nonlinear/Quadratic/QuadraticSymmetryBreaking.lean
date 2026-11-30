/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticBranch

/-!
# The normalized quadratic symmetry-breaking system

On the even and odd subspaces the bordered derivative is invertible when the even
derivative is invertible and variation along the even branch crosses the range of
the odd derivative transversally. The same bordered system, with an additional
even quadratic term, gives a desingularized equation for asymmetric solutions.
-/

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Dual[" Y "]" => Y →L[ℝ] ℝ
local notation "Form[" Y "]" => Y →L[ℝ] Dual[Y]

/-- A parameter, even state, and normalized odd vector. -/
abbrev SymmetryState (U W : Type*) := ℝ × U × W

local notation "T" => SymmetryState U W

private abbrev parameter : T →L[ℝ] ℝ := fst ℝ ℝ (U × W)
private abbrev evenCoord : T →L[ℝ] U := (fst ℝ U W).comp (snd ℝ ℝ (U × W))
private abbrev oddCoord : T →L[ℝ] W := (snd ℝ U W).comp (snd ℝ ℝ (U × W))

/-- Combine the normalization, even residual, and odd residual as a continuous functional. -/
def symmetryLoad (s : ℝ) (f : Dual[U]) (g : Dual[W]) : Dual[T] :=
  s • parameter + f.comp evenCoord + g.comp oddCoord

/-- Evaluating the symmetry load functional returns the scalar normalization term plus the even and
odd residual pairings. -/
theorem symmetryLoad_apply (s : ℝ) (f : Dual[U]) (g : Dual[W]) (z : T) :
    symmetryLoad s f g z = s * z.1 + f z.2.1 + g z.2.2 := rfl

private theorem symmetryLoad_injective {s t : ℝ} {f f' : Dual[U]} {g g' : Dual[W]}
    (h : symmetryLoad s f g = symmetryLoad t f' g') : s = t ∧ f = f' ∧ g = g' := by
  refine ⟨?_, ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · simpa only [symmetryLoad_apply, mul_one, map_zero, add_zero]
      using DFunLike.congr_fun h (1, 0, 0)
  · simpa only [symmetryLoad_apply, mul_zero, map_zero, zero_add, add_zero]
      using DFunLike.congr_fun h (0, v, 0)
  · simpa only [symmetryLoad_apply, mul_zero, map_zero, zero_add]
      using DFunLike.congr_fun h (0, 0, w)

private theorem symmetryLoad_decomp (F : Dual[T]) :
    symmetryLoad (F (1, 0, 0))
      (F.comp ((inr ℝ ℝ (U × W)).comp (inl ℝ U W)))
      (F.comp ((inr ℝ ℝ (U × W)).comp (inr ℝ U W))) = F := by
  apply ContinuousLinearMap.ext
  rintro ⟨s, v, w⟩
  have h : (s, v, w) = s • ((1, 0, 0) : T) + (0, v, 0) + (0, 0, w) := by simp
  rw [symmetryLoad_apply]
  change F (1, 0, 0) * s + F (0, v, 0) + F (0, 0, w) = _
  calc
    _ = F (s • (1, 0, 0) + (0, v, 0) + (0, 0, w)) := by
      rw [map_add, map_add, map_smul, smul_eq_mul, mul_comm s]
    _ = F (s, v, w) := congrArg F h.symm

/-- The transversality direction is the parameter variation of the odd derivative
evaluated along the symmetric branch, whose tangent is `v`. -/
structure IsSimpleQuadraticSymmetryBreaking (Jp : Form[U]) (Jm : Form[W])
    (K : U →L[ℝ] Dual[W]) (a : Dual[U]) (b l : Dual[W]) (k : W) : Prop where
  even_invertible : Jp.IsInvertible
  null : Jm k = 0
  normalized : l k = 1
  kernel : ∀ w, Jm w = 0 → w = l w • k
  crossing : ∃ v, Jp v = -a ∧ b + K v ∉ LinearMap.range Jm.toLinearMap ∧
    ∀ g, ∃ (t : ℝ) (w : W), Jm w + t • (b + K v) = g

/-- The normalized even-state/odd-null-vector augmented derivative is invertible. -/
theorem symmetryBordered_isInvertible [CompleteSpace U] [CompleteSpace W]
    {Jp : Form[U]} {Jm : Form[W]} {K : U →L[ℝ] Dual[W]} {a : Dual[U]}
    {b l : Dual[W]} {k : W} (h : IsSimpleQuadraticSymmetryBreaking Jp Jm K a b l k)
    (M : Form[T]) (hM : ∀ d : T, M d = symmetryLoad (l d.2.2)
      (Jp d.2.1 + d.1 • a) (Jm d.2.2 + K d.2.1 + d.1 • b)) : M.IsInvertible := by
  obtain ⟨v, hv, ht, hr⟩ := h.crossing
  obtain ⟨E, rfl⟩ := h.even_invertible
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro d hd
    have hzero : (0 : Dual[T]) = symmetryLoad 0 0 0 := by simp [symmetryLoad]
    obtain ⟨hl, hp, hm⟩ := symmetryLoad_injective ((hM d).symm.trans (hd.trans hzero))
    have hdp : d.2.1 = d.1 • v := by
      apply E.injective
      change E.toContinuousLinearMap d.2.1 = E.toContinuousLinearMap (d.1 • v)
      rw [map_smul, hv, smul_neg, eq_neg_of_add_eq_zero_left hp]
    have hz : Jm d.2.2 + d.1 • (b + K v) = 0 := by
      rw [hdp, map_smul] at hm
      rw [smul_add]
      calc
        _ = Jm d.2.2 + d.1 • K v + d.1 • b := by abel
        _ = 0 := hm
    have hdν : d.1 = 0 := by
      by_contra hn
      apply ht
      refine ⟨-(d.1⁻¹ • d.2.2), ?_⟩
      change Jm (-(d.1⁻¹ • d.2.2)) = b + K v
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hz, smul_neg,
        neg_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have hdw : d.2.2 = 0 := by
      rw [h.kernel d.2.2 (by simpa only [hdν, zero_smul, add_zero] using hz), hl, zero_smul]
    exact Prod.ext hdν (Prod.ext (by change d.2.1 = 0; rw [hdp, hdν, zero_smul]) hdw)
  have hsurj : Function.Surjective M := by
    intro g
    let f := g.comp ((inr ℝ ℝ (U × W)).comp (inl ℝ U W))
    let g' := g.comp ((inr ℝ ℝ (U × W)).comp (inr ℝ U W))
    let u := E.symm f
    have hu : E.toContinuousLinearMap u = f := E.apply_symm_apply f
    obtain ⟨t, w, hw⟩ := hr (g' - K u)
    let s := g (1, 0, 0)
    let w' := w + (s - l w) • k
    have hn : l w' = s := by
      change l (w + (s - l w) • k) = s
      rw [map_add, map_smul, h.normalized, smul_eq_mul, mul_one, add_sub_cancel]
    have hp : E.toContinuousLinearMap (u + t • v) + t • a = f := by
      rw [map_add, map_smul, hu, hv, smul_neg]
      abel
    have hm : Jm w' + K (u + t • v) + t • b = g' := by
      change Jm (w + (s - l w) • k) + K (u + t • v) + t • b = g'
      simp only [map_add, map_smul, h.null, smul_zero, add_zero]
      calc
        _ = (Jm w + t • (b + K v)) + K u := by rw [smul_add]; abel
        _ = g' := by rw [hw]; abel
    refine ⟨(t, u + t • v, w'), ?_⟩
    rw [hM, hn, hp, hm]
    exact symmetryLoad_decomp g
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩


/-- A regular normalized augmented zero with invertible even derivative
has a one-dimensional odd kernel and the transverse range complement. -/
theorem isSimpleQuadraticSymmetryBreaking_of_bordered
    {Jp : Form[U]} {Jm : Form[W]} {K : U →L[ℝ] Dual[W]} {a : Dual[U]}
    {b l : Dual[W]} {k : W} (hp : Jp.IsInvertible) (hk : Jm k = 0) (hl : l k = 1)
    (M : Form[T]) (hM : ∀ d : T, M d = symmetryLoad (l d.2.2)
      (Jp d.2.1 + d.1 • a) (Jm d.2.2 + K d.2.1 + d.1 • b))
    (hi : M.IsInvertible) : IsSimpleQuadraticSymmetryBreaking Jp Jm K a b l k := by
  obtain ⟨E, hE⟩ := hp
  obtain ⟨F, hF⟩ := hi
  have hzero : symmetryLoad (U := U) (W := W) 0 0 0 = 0 := by simp [symmetryLoad]
  have hinj (d : T) (hd : M d = 0) : d = 0 := F.injective (by
    change F.toContinuousLinearMap d = F.toContinuousLinearMap 0
    rw [hF, hd, map_zero])
  let v := E.symm (-a)
  have hv : Jp v = -a := by rw [← hE]; exact E.apply_symm_apply (-a)
  refine ⟨⟨E, hE⟩, hk, hl, ?_, ⟨v, hv, ?_, ?_⟩⟩
  · intro w hw
    let w' := w - l w • k
    have hn : l w' = 0 := by
      change l (w - l w • k) = 0
      rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self]
    have hw' : Jm w' = 0 := by
      change Jm (w - l w • k) = 0
      rw [map_sub, map_smul, hw, hk, smul_zero, sub_self]
    have hd : M (0, 0, w') = 0 := by
      rw [hM]
      change symmetryLoad (l w') (Jp 0 + 0 • a) (Jm w' + K 0 + 0 • b) = 0
      simp only [hn, hw', map_zero, zero_smul, add_zero, hzero]
    exact sub_eq_zero.mp (congrArg (fun d : T => d.2.2) (hinj _ hd))
  · rintro ⟨w, hw⟩
    change Jm w = b + K v at hw
    let w' := l w • k - w
    have hn : l w' = 0 := by
      change l (l w • k - w) = 0
      rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self]
    have hw' : Jm w' = -(b + K v) := by
      change Jm (l w • k - w) = _
      rw [map_sub, map_smul, hk, smul_zero, zero_sub, hw]
    have hd : M (1, v, w') = 0 := by
      rw [hM]
      change symmetryLoad (l w') (Jp v + (1 : ℝ) • a) (Jm w' + K v + (1 : ℝ) • b) = 0
      rw [hn, hv, hw', one_smul, one_smul, neg_add_cancel]
      have hh : -(b + K v) + K v + b = 0 := by abel
      rw [hh, hzero]
    exact one_ne_zero (congrArg (fun d : T => d.1) (hinj _ hd))
  · intro g
    let d := F.symm (symmetryLoad (U := U) 0 0 g)
    have hd : M d = symmetryLoad (U := U) 0 0 g := by
      rw [← hF]
      exact F.apply_symm_apply _
    obtain ⟨_, he, ho⟩ := symmetryLoad_injective ((hM d).symm.trans hd)
    have hdp : d.2.1 = d.1 • v := by
      apply E.injective
      change E.toContinuousLinearMap d.2.1 = E.toContinuousLinearMap (d.1 • v)
      rw [hE, map_smul, hv, smul_neg, eq_neg_of_add_eq_zero_left he]
    refine ⟨d.1, d.2.2, ?_⟩
    rw [hdp, map_smul] at ho
    calc
      _ = Jm d.2.2 + d.1 • K v + d.1 • b := by rw [smul_add]; abel
      _ = g := ho

private def liftThree {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : P →L[ℝ] Q →L[ℝ] Dual[R]) (p : T →L[ℝ] P) (q : T →L[ℝ] Q) (r : T →L[ℝ] R) :
    T →L[ℝ] Form[T] :=
  let post := compL ℝ Q Dual[R] Dual[T] ((compL ℝ T R ℝ).flip r)
  let pre := (compL ℝ T Q Dual[T]).flip q
  (pre.comp (post.comp B)).comp p

private theorem liftThree_apply {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : P →L[ℝ] Q →L[ℝ] Dual[R]) (p : T →L[ℝ] P) (q : T →L[ℝ] Q) (r : T →L[ℝ] R)
    (x y v : T) : liftThree B p q r x y v = B (p x) (q y) (r v) := rfl

private def weightForm (D : Form[T]) : T →L[ℝ] Form[T] :=
  ((lsmul ℝ ℝ : ℝ →L[ℝ] Form[T] →L[ℝ] Form[T]).flip D).comp parameter

private theorem weightForm_apply (D : Form[T]) (x y v : T) :
    weightForm D x y v = x.1 * D y v := rfl

/-- The restricted forms of a quadratic equation under a linear involution. -/
structure SymmetryQuadraticData where
  evenLinear : Form[U]
  oddLinear : Form[W]
  evenParameter : Form[U]
  oddParameter : Form[W]
  evenQuadratic : U →L[ℝ] Form[U]
  cross : U →L[ℝ] Form[W]
  oddQuadratic : W →L[ℝ] W →L[ℝ] Dual[U]

namespace SymmetryQuadraticData

variable (d : SymmetryQuadraticData (U := U) (W := W))

/-- The even state derivative at the given symmetric state. -/
def evenJacobian (ν : ℝ) (x : U) : Form[U] :=
  d.evenLinear + ν • d.evenParameter + (d.evenQuadratic x + d.evenQuadratic.flip x)

/-- The odd state derivative at the given symmetric state. -/
def oddJacobian (ν : ℝ) (x : U) : Form[W] :=
  d.oddLinear + ν • d.oddParameter + d.cross x

/-- The even equation on the symmetric branch, before subtracting the load. -/
def evenEquation (ν : ℝ) (x : U) : Dual[U] :=
  d.evenLinear x + ν • d.evenParameter x + d.evenQuadratic x x

/-- The linear part of the normalized augmented equation. -/
def linear (l : Dual[W]) : Form[T] :=
  d.evenLinear.bilinearComp evenCoord evenCoord + d.oddLinear.bilinearComp oddCoord oddCoord +
    (l.comp (oddCoord (U := U))).smulRight (parameter (U := U) (W := W))

/-- The quadratic part of the normalized augmented equation. -/
def quadratic : T →L[ℝ] Form[T] :=
  weightForm (d.evenParameter.bilinearComp evenCoord evenCoord) +
    liftThree d.evenQuadratic evenCoord evenCoord evenCoord +
    weightForm (d.oddParameter.bilinearComp oddCoord oddCoord) +
    liftThree d.cross evenCoord oddCoord oddCoord

/-- The even correction from the odd component of the state. -/
def correction : T →L[ℝ] Form[T] :=
  liftThree d.oddQuadratic oddCoord oddCoord evenCoord

/-- Desingularized equations with odd amplitude (s). -/
def residual (l : Dual[W]) (f : Dual[U]) (s : ℝ) (z : T) : Dual[T] :=
  d.linear l z + (d.quadratic + s ^ 2 • d.correction) z z - symmetryLoad 1 f 0

/-- The three rows of the desingularized quadratic equation. -/
theorem equation_rows (l : Dual[W]) (s : ℝ) (z : T) :
    d.linear l z + (d.quadratic + s ^ 2 • d.correction) z z =
      symmetryLoad (l z.2.2)
        (d.evenEquation z.1 z.2.1 + s ^ 2 • d.oddQuadratic z.2.2 z.2.2)
        (d.oddJacobian z.1 z.2.1 z.2.2) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [linear, quadratic, correction, symmetryLoad_apply, evenEquation, oddJacobian,
    liftThree_apply, weightForm_apply, bilinearComp_apply, smulRight_apply, comp_apply,
    parameter, evenCoord, oddCoord, coe_fst', coe_snd', add_apply, smul_apply, smul_eq_mul]
  ring

/-- The odd row has been divided by amplitude algebraically, so all three rows
remain defined at zero amplitude. -/
theorem residual_eq_zero_iff (l : Dual[W]) (f : Dual[U]) (s : ℝ) (z : T) :
    d.residual l f s z = 0 ↔
      l z.2.2 = 1 ∧
        d.evenEquation z.1 z.2.1 + s ^ 2 • d.oddQuadratic z.2.2 z.2.2 = f ∧
        d.oddJacobian z.1 z.2.1 z.2.2 = 0 := by
  rw [residual, sub_eq_zero, d.equation_rows]
  constructor
  · exact symmetryLoad_injective
  · rintro ⟨hl, he, ho⟩
    rw [hl, he, ho]

/-- The derivative in the augmented unknown at zero amplitude. -/
def jacobian (l : Dual[W]) (z : T) : Form[T] :=
  d.linear l + (d.quadratic z + d.quadratic.flip z)

/-- Evaluate the normalization, even derivative, and odd derivative rows. -/
theorem jacobian_rows (l : Dual[W]) (z v : T) :
    d.jacobian l z v = symmetryLoad (l v.2.2)
      (d.evenJacobian z.1 z.2.1 v.2.1 + v.1 • d.evenParameter z.2.1)
      (d.oddJacobian z.1 z.2.1 v.2.2 + d.cross.flip z.2.2 v.2.1 +
        v.1 • d.oddParameter z.2.2) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [jacobian, linear, quadratic, symmetryLoad_apply, evenJacobian, oddJacobian,
    liftThree_apply, weightForm_apply, bilinearComp_apply, smulRight_apply, comp_apply,
    parameter, evenCoord, oddCoord, coe_fst', coe_snd', flip_apply, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- Simple odd crossing at a symmetric point of the quadratic equation. -/
def IsSimpleAt (l : Dual[W]) (z : T) : Prop :=
  IsSimpleQuadraticSymmetryBreaking (d.evenJacobian z.1 z.2.1) (d.oddJacobian z.1 z.2.1)
    (d.cross.flip z.2.2) (d.evenParameter z.2.1) (d.oddParameter z.2.2) l z.2.2

/-- The simple crossing conditions make the augmented derivative continuously invertible. -/
theorem jacobian_isInvertible [CompleteSpace U] [CompleteSpace W]
    (l : Dual[W]) (z : T) (h : d.IsSimpleAt l z) : (d.jacobian l z).IsInvertible :=
  symmetryBordered_isInvertible h _ (d.jacobian_rows l z)

end SymmetryQuadraticData

end
end NonlinearGalerkin
