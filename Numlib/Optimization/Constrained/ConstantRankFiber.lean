/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Numlib.Analysis.Calculus.FiberCurve
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.PersistentGradientBasis

/-!
# Curves in a constant-rank constraint fiber
-/

open ContinuousLinearMap Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ

omit [Finite ι] in
private theorem constraint_block_fderiv {g : ι → E → ℝ} {J : Finset ι} {x : E}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    fderiv ℝ (fun y : E => (WithLp.toLp 2 fun i : J => g i y : EuclideanSpace ℝ J)) x =
      (supportedGradientMap g J x).adjoint := by
  classical
  let W (y : E) : EuclideanSpace ℝ J := WithLp.toLp 2 fun i : J => g i y
  let A := supportedGradientMap g J x
  have hW : ContDiffAt ℝ 1 W x :=
    (contDiffAt_piLp 2).mpr fun i => ((hg i).of_le (by decide)).contDiffAt
  refine ContinuousLinearMap.ext fun d => PiLp.ext fun j => ?_
  have h := ((EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasFDerivAt.comp x
    (hW.differentiableAt one_ne_zero).hasFDerivAt).unique
      ((hg j).differentiable (by decide) x).hasFDerivAt
  have hval : fderiv ℝ W x d j = ⟪gradient (g j) x, d⟫ := by
    rw [inner_gradient_left]
    exact congrArg (fun B : E →L[ℝ] ℝ => B d) h
  have hrow : A (EuclideanSpace.single j 1) = gradient (g j) x := by
    rw [supportedGradientMap_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [EuclideanSpace.single, PiLp.single_eq_of_ne 2 hi, zero_smul]
    · simp
  change fderiv ℝ W x d j = A.adjoint d j
  rw [hval, ← hrow, ← adjoint_inner_right, EuclideanSpace.inner_single_left]
  simp

set_option maxHeartbeats 700000 in
-- Independent rows define a regular fiber on which every dependent row is locally constant.
/-- Every common kernel direction is realized by a local C¹ curve in a
constraint fiber when the gradient rank persists in an ambient neighborhood. -/
theorem exists_constraint_fiber_curve_of_constantRank
    {g : ι → E → ℝ} {I : Set ι} {x d : E}
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hr : ∀ᶠ y in 𝓝 x,
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I => gradient (g i) y)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I => gradient (g i) x)))
    (hd : ∀ i ∈ I, fderiv ℝ (g i) x d = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ I, g i (γ t) = g i x := by
  classical
  have hgrad (i : ι) : ContinuousAt (gradient (g i)) x :=
    (toDual ℝ E).symm.continuous.continuousAt.comp
      ((hg i).contDiffAt.continuousAt_fderiv (by decide))
  obtain ⟨J, hJI, hind, hspan⟩ :=
    exists_persistentGradientBasis_of_eventually_finrank_eq le_rfl (fun i _ => hgrad i) hr
  let W (y : E) : EuclideanSpace ℝ J := WithLp.toLp 2 fun i : J => g i y
  let A := supportedGradientMap g J x
  have hW : ContDiffAt ℝ 1 W x :=
    (contDiffAt_piLp 2).mpr fun i => ((hg i).of_le (by decide)).contDiffAt
  have hA : Function.Injective A := (supportedGradientMap_injective_iff g J x).mpr hind
  have hD : Function.Surjective (fderiv ℝ W x) := by
    change Function.Surjective
      (fderiv ℝ (fun y : E => (WithLp.toLp 2 fun i : J => g i y : EuclideanSpace ℝ J)) x)
    have hcl : IsClosed (A.adjoint.range : Set (EuclideanSpace ℝ J)) :=
      A.adjoint.range.isClosed_of_finiteDimensional
    have he := A.orthogonal_ker.trans hcl.submodule_topologicalClosure_eq
    have hb : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hA
    rw [constraint_block_fderiv hg]
    change Function.Surjective A.adjoint.toLinearMap
    rw [← LinearMap.range_eq_top, ← he, hb, Submodule.bot_orthogonal_eq_top]
  have hDz : fderiv ℝ W x d = 0 := by
    refine PiLp.ext fun j => ?_
    have h := ((EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasFDerivAt.comp x
      (hW.differentiableAt one_ne_zero).hasFDerivAt).unique
        ((hg j).differentiable (by decide) x).hasFDerivAt
    exact (congrArg (fun B : E →L[ℝ] ℝ => B d) h).trans (hd j (hJI j.2))
  obtain ⟨γ, hγ₀, hγC, hγD, hlevel⟩ := hW.exists_fiber_curve_of_surjective_fderiv hD hDz
  refine ⟨γ, hγ₀, hγC, hγD, ?_⟩
  have hγT : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hγ₀] using hγC.continuousAt.tendsto
  obtain ⟨δ, hδ, hδnear⟩ := Metric.mem_nhds_iff.mp
    ((hγT.eventually hspan).and ((hγC.eventually (by decide)).and hlevel))
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  intro i hi
  have hDAt (j : ι) (s : ℝ) (hs : s ∈ ball 0 δ) :
      HasDerivAt (fun r => g j (γ r))
        (⟪gradient (g j) (γ s), deriv γ s⟫) s := by
    have h := ((hg j).differentiable (by decide) (γ s)).hasFDerivAt.comp_hasDerivAt s
      ((hδnear hs).2.1.differentiableAt one_ne_zero).hasDerivAt
    change HasDerivAt (g j ∘ γ) _ s
    simpa only [inner_gradient_left] using h
  have hzero (s : ℝ) (hs : s ∈ ball 0 δ) (j : J) :
      ⟪gradient (g j) (γ s), deriv γ s⟫ = 0 := by
    have he : (fun r => g j (γ r)) =ᶠ[𝓝 s] fun _ => g j x := by
      filter_upwards [isOpen_ball.mem_nhds hs] with r hr
      exact congrArg (fun z : EuclideanSpace ℝ J => z j) (hδnear hr).2.2
    have hz := he.deriv_eq
    simpa [(hDAt j s hs).deriv] using hz
  have hv (s : ℝ) (hs : s ∈ ball 0 δ) :
      ⟪gradient (g i) (γ s), deriv γ s⟫ = 0 := by
    let L := innerSL ℝ (deriv γ s)
    have hsub : Submodule.span ℝ (Set.range fun j : J => gradient (g j) (γ s)) ≤ L.ker :=
      Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        change ⟪deriv γ s, gradient (g j) (γ s)⟫ = 0
        rw [real_inner_comm]
        exact hzero s hs j)
    have hmem := hsub ((hδnear hs).1 i hi)
    rw [real_inner_comm]
    exact hmem
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected
    (fun s hs => (hDAt i s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hDAt i s hs).deriv.trans (hv s hs)) ht (mem_ball_self hδ)
  simpa only [hγ₀] using he

end Constrained
