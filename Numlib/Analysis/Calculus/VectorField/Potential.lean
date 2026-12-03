/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservative vector fields

A vector field on an open convex set in a real Hilbert space has a potential if and only if
its integrals along piecewise continuously differentiable paths are path independent. For
a continuously differentiable field the equivalent local condition is that the derivative
is symmetric. The potential can be obtained by integrating along segments from a base point.
-/

open MeasureTheory Set
open scoped Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- A continuously differentiable arc in a set, parametrized by $[0,1]$ and with specified
endpoints. The ambient curve supplies the derivatives within the parameter interval. -/
structure SmoothArcIn (s : Set E) (a b : E) where
  toFun : ℝ → E
  contDiffOn : ContDiffOn ℝ 1 toFun (Icc 0 1)
  source : toFun 0 = a
  target : toFun 1 = b
  mapsTo : MapsTo toFun (Icc 0 1) s

namespace SmoothArcIn

/-- The straight segment between two points of a convex set is a smooth arc inside the set. -/
def segment (hs : Convex ℝ s) {a b : E} (ha : a ∈ s) (hb : b ∈ s) : SmoothArcIn s a b where
  toFun := AffineMap.lineMap a b
  contDiffOn := by
    have h : (AffineMap.lineMap a b : ℝ → E) = fun t => t • (b - a) + a :=
      funext (AffineMap.lineMap_apply_module' a b)
    rw [h]
    fun_prop
  source := by simp
  target := by simp
  mapsTo := hs.mapsTo_lineMap ha hb

/-- The integral of a continuous linear form field along a smooth arc. -/
noncomputable def integral {a b : E} (ω : E → E →L[ℝ] ℝ) (γ : SmoothArcIn s a b) : ℝ :=
  ∫ t in (0 : ℝ)..1, ω (γ.toFun t) (derivWithin γ.toFun (Icc 0 1) t)

/-- The integral along a straight arc agrees with the standard curve integral along a segment. -/
theorem integral_segment (ω : E → E →L[ℝ] ℝ) (hs : Convex ℝ s)
    {a b : E} (ha : a ∈ s) (hb : b ∈ s) :
    (segment hs ha hb).integral ω = curveIntegral ω (Path.segment a b) := by
  rw [integral, curveIntegral_segment]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hd : HasDerivWithinAt (AffineMap.lineMap a b) (b - a) (Icc 0 1) t := by
    have h : (AffineMap.lineMap a b : ℝ → E) = fun t => t • (b - a) + a :=
      funext (AffineMap.lineMap_apply_module' a b)
    rw [h]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (b - a)).add_const a).hasDerivWithinAt
        (s := Icc 0 1)
  rw [show (segment hs ha hb).toFun = AffineMap.lineMap a b from rfl,
    hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

/-- The integral of a derivative along a smooth arc is the change in its primitive. -/
theorem integral_eq_sub_of_hasFDerivAt {a b : E} (γ : SmoothArcIn s a b)
    {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω s) {f : E → ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (ω x) x) :
    γ.integral ω = f b - f a := by
  have hc : ContinuousOn f s := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdi := γ.contDiffOn.differentiableOn_one
  have hcd := γ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hint : ContinuousOn (fun t => ω (γ.toFun t)
      (derivWithin γ.toFun (Icc 0 1) t)) (Icc 0 1) :=
    (hω.comp γ.contDiffOn.continuousOn γ.mapsTo).clm_apply hcd
  rw [integral]
  trans f (γ.toFun 1) - f (γ.toFun 0)
  swap
  · rw [γ.source, γ.target]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hc.comp γ.contDiffOn.continuousOn γ.mapsTo) ?_
    (hint.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have ht' := mem_Icc_of_Ioo ht
  have hd := (hdi t ht').hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact (hf _ (γ.mapsTo ht')).comp_hasDerivAt t hd

end SmoothArcIn

/-- A piecewise smooth path in a set is a finite list of smooth arcs with consecutive endpoints
identified. A constant path has no pieces. -/
inductive PiecewiseSmoothPathIn (s : Set E) : E → E → Type _
  | nil {a : E} (ha : a ∈ s) : PiecewiseSmoothPathIn s a a
  | cons {a b c : E} : SmoothArcIn s a b → PiecewiseSmoothPathIn s b c →
      PiecewiseSmoothPathIn s a c

namespace PiecewiseSmoothPathIn

/-- The integral along a piecewise smooth path is the sum of its arc integrals. -/
noncomputable def integral (ω : E → E →L[ℝ] ℝ) {a b : E} :
    PiecewiseSmoothPathIn s a b → ℝ
  | .nil _ => 0
  | .cons γ p => γ.integral ω + p.integral ω

/-- A primitive determines the integral along any piecewise smooth path by its endpoints. -/
theorem integral_eq_sub_of_hasFDerivAt {ω : E → E →L[ℝ] ℝ} (hω : ContinuousOn ω s)
    {f : E → ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (ω x) x)
    {a b : E} (p : PiecewiseSmoothPathIn s a b) :
    p.integral ω = f b - f a := by
  induction p with
  | nil => simp [integral]
  | cons γ _ ih =>
    rw [integral, γ.integral_eq_sub_of_hasFDerivAt hω hf, ih]
    ring

end PiecewiseSmoothPathIn

/-- Path independence of a continuous linear form field on a set means equality of integrals
for any two piecewise smooth paths with the same endpoints. -/
def IsPathIndependentOn (ω : E → E →L[ℝ] ℝ) (s : Set E) : Prop :=
  ∀ ⦃a b : E⦄ (p q : PiecewiseSmoothPathIn s a b), p.integral ω = q.integral ω

/-- For a path-independent field on an open convex set, the segment integral from any base
point has derivative equal to the field. -/
theorem IsPathIndependentOn.hasFDerivAt_curveIntegral_segment {ω : E → E →L[ℝ] ℝ}
    (hi : IsPathIndependentOn ω s) (hs : Convex ℝ s) (ho : IsOpen s) (hc : ContinuousOn ω s)
    {a x : E} (ha : a ∈ s) (hx : x ∈ s) :
    HasFDerivAt (fun y => curveIntegral ω (Path.segment a y)) (ω x) x := by
  have h : HasFDerivWithinAt (fun y =>
      curveIntegral ω (Path.segment a x) + curveIntegral ω (Path.segment x y)) (ω x) s x :=
    (HasFDerivWithinAt.curveIntegral_segment_source hs hc hx).const_add _
  apply HasFDerivWithinAt.hasFDerivAt _ (ho.mem_nhds hx)
  refine h.congr' (fun y hy => ?_) ?_
  · have heq := hi
      (.cons (SmoothArcIn.segment hs ha hx) (.cons (SmoothArcIn.segment hs hx hy) (.nil hy)))
      (.cons (SmoothArcIn.segment hs ha hy) (.nil hy))
    simpa only [PiecewiseSmoothPathIn.integral, SmoothArcIn.integral_segment, add_zero]
      using heq.symm
  · exact hx

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {U : Set V} {F : V → V}

open InnerProductSpace

/-- A continuous vector field on an open convex set is a gradient field exactly when its
Riesz form is path independent. -/
theorem exists_hasGradientAt_iff_isPathIndependentOn (hU : Convex ℝ U) (ho : IsOpen U)
    (hF : ContinuousOn F U) :
    (∃ θ : V → ℝ, ∀ x ∈ U, HasGradientAt θ (F x) x) ↔
      IsPathIndependentOn (fun x => toDual ℝ V (F x)) U := by
  have hω : ContinuousOn (fun x => toDual ℝ V (F x)) U :=
    (toDual ℝ V).continuous.comp_continuousOn hF
  constructor
  · rintro ⟨θ, hθ⟩ a b p q
    have hd (x : V) (hx : x ∈ U) := (hθ x hx).hasFDerivAt
    rw [p.integral_eq_sub_of_hasFDerivAt hω hd, q.integral_eq_sub_of_hasFDerivAt hω hd]
  · intro hi
    rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · refine ⟨fun y => curveIntegral (fun z => toDual ℝ V (F z)) (Path.segment a y), fun x hx => ?_⟩
      exact hasGradientAt_iff_hasFDerivAt.2
        (hi.hasFDerivAt_curveIntegral_segment hU ho hω ha hx)

/-- A continuously differentiable vector field on an open convex set is a gradient field
exactly when its derivative is symmetric at every point of the set. -/
theorem exists_hasGradientAt_iff_fderiv_isSymmetric (hU : Convex ℝ U) (ho : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) :
    (∃ θ : V → ℝ, ∀ x ∈ U, HasGradientAt θ (F x) x) ↔
      ∀ x ∈ U, (fderiv ℝ F x : V →ₗ[ℝ] V).IsSymmetric := by
  let R : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ
  let ω (x : V) := R (F x)
  have hω : ContDiffOn ℝ 1 ω U := R.contDiff.comp_contDiffOn hF
  have hderiv (x : V) (hx : x ∈ U) :
      HasFDerivAt ω (R.comp (fderiv ℝ F x)) x :=
    R.hasFDerivAt.comp x ((hF.differentiableOn_one.differentiableAt (ho.mem_nhds hx)).hasFDerivAt)
  constructor
  · rintro ⟨θ, hθ⟩ x hx
    have heq (y : V) (hy : y ∈ U) : fderiv ℝ θ y = ω y := (hθ y hy).hasFDerivAt.fderiv
    have hθ₂ : ContDiffOn ℝ 2 θ U := by
      apply (contDiffOn_succ_iff_fderiv_of_isOpen ho (n := 1)).2
      refine ⟨fun y hy => (hθ y hy).differentiableAt.differentiableWithinAt, ?_, hω.congr heq⟩
      exact fun h => (WithTop.one_ne_top h).elim
    have hh := ((hθ₂ x hx).contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    have heq₂ : fderiv ℝ (fderiv ℝ θ) x = fderiv ℝ ω x :=
      Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (ho.mem_nhds hx) heq)
    intro u v
    have hv := hh u v
    rw [heq₂, (hderiv x hx).fderiv] at hv
    change inner ℝ (fderiv ℝ F x u) v = inner ℝ (fderiv ℝ F x v) u at hv
    rw [real_inner_comm u (fderiv ℝ F x v)] at hv
    exact hv
  · intro hs
    obtain ⟨θ, hθ⟩ := hU.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hω.differentiableOn_one
      (fun x hx u v => by
        rw [(hderiv x hx).fderiv]
        change inner ℝ (fderiv ℝ F x u) v = inner ℝ (fderiv ℝ F x v) u
        rw [real_inner_comm u (fderiv ℝ F x v)]
        exact hs x hx u v)
    exact ⟨θ, fun x hx => hasGradientAt_iff_hasFDerivAt.2 (hθ x hx)⟩

end Hilbert
