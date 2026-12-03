/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricBranch

/-!
# Frozen-parameter derivatives of parametric projection charts
-/

open ContinuousLinearMap Filter Topology

namespace Constrained

variable {ι κ P : Type*} [Fintype κ] [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ

/-- The derivative of a supported parametric projection chart with the
feasible-set parameter held fixed is the primal Schur projection operator. -/
theorem hasFDerivAt_fixed_slice_of_parametricSupportedProjectionBranch
    (g : ι → E × P → ℝ) (J : Finset ι) (q : E × P)
    {s : E × EuclideanSpace ℝ J} {ψ : E × P → E × EuclideanSpace ℝ J}
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (s.1, q.2))
    (hcv : ∀ j, ConvexOn ℝ Set.univ (fun y => g j (y, q.2)))
    (hl : ∀ j, 0 ≤ s.2 j)
    (hI : LinearIndependent ℝ (fun j : J => partialGradient (g j) (s.1, q.2)))
    (hψ : ContDiffAt ℝ 1 ψ q) (hbase : ψ q = s)
    (hroot : ∀ᶠ w in 𝓝 q, parametricSupportedProjectionResidual g J (w, ψ w) = 0) :
    let g₀ (i : ι) (y : E) := g i (y, q.2)
    let G := projectionNewtonMetric g₀ J s.1 s.2
    let T := (supportedGradientMap g₀ J s.1).toLinearMap
    let hG : G.IsCoercive := ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
      hcv J s.1 (fun j => (hg j).comp s.1 (contDiffAt_id.prodMk contDiffAt_const)) s.2 hl⟩
    let hT := (supportedGradientMap_injective_iff g₀ J s.1).mpr hI
    HasFDerivAt (fun y => (ψ (y, q.2)).1) (schurProjectionOperator G hG T hT) q.1 := by
  dsimp only
  let L := EuclideanSpace ℝ J
  let g₀ (i : ι) (y : E) := g i (y, q.2)
  let G := projectionNewtonMetric g₀ J s.1 s.2
  let T := (supportedGradientMap g₀ J s.1).toLinearMap
  have hg₀ (i : ι) : ContDiffAt ℝ 2 (g₀ i) s.1 :=
    (hg i).comp s.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hG : G.IsCoercive := ⟨1, one_pos,
    projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J s.1 hg₀ s.2 hl⟩
  have hT : Function.Injective T := (supportedGradientMap_injective_iff g₀ J s.1).mpr hI
  let R := schurProjectionOperator G hG T hT
  let S := projectionSaddleOperator G T
  let freeze (z : E) : E × P := (z, q.2)
  let W (z : E) := ψ (freeze z)
  have hfreeze : ContDiffAt ℝ 1 freeze q.1 := contDiffAt_id.prodMk contDiffAt_const
  have hfreeze₀ : freeze q.1 = q := rfl
  have hW₀ : W q.1 = s := hbase
  have hW := ((hψ.comp q.1 hfreeze).differentiableAt one_ne_zero).hasFDerivAt
  have hEq : projectionKKTSystem g₀ J ∘ W =ᶠ[𝓝 q.1] (inl ℝ E L) := by
    have ht : Tendsto freeze (𝓝 q.1) (𝓝 q) := hfreeze.continuousAt
    filter_upwards [ht.eventually hroot] with z hz
    apply Prod.ext
    · change (W z).1 + supportedGradientMap g₀ J (W z).1 (W z).2 = z
      rw [supportedGradientMap_apply]
      have hz' := congrArg Prod.fst hz
      change (W z).1 - z + ∑ j : J, (W z).2 j • gradient (g₀ j) (W z).1 = 0 at hz'
      exact sub_eq_zero.mp (by convert hz' using 1; abel)
    · apply PiLp.ext
      intro j
      change -g₀ j (W z).1 = 0
      exact congrArg (fun w : E × L => w.2 j) hz
  have hS : HasFDerivAt (projectionKKTSystem g₀ J) S (W q.1) := by
    rw [hW₀]
    exact projectionKKTSystem_hasFDerivAt_of_contDiffAt J s hg₀
  have hSD : S.comp (fderiv ℝ W q.1) = inl ℝ E L :=
    (hS.comp q.1 hW).unique ((inl ℝ E L).hasFDerivAt.congr_of_eventuallyEq hEq)
  have hD : (fst ℝ E L).comp (fderiv ℝ W q.1) = R := by
    apply ContinuousLinearMap.ext
    intro d
    obtain ⟨ν, hν₁, hν₂⟩ := schurProjectionOperator_exists_multiplier G hG T hT d
    have he : S (R d, ν) = (d, 0) := by
      change (G (R d) + T ν, -(T.adjoint (R d))) = (d, 0)
      exact Prod.ext hν₁ (by rw [hν₂, neg_zero])
    have hSD' : S (fderiv ℝ W q.1 d) = (d, 0) :=
      congrArg (fun A : E →L[ℝ] E × L => A d) hSD
    exact congrArg Prod.fst (projectionSaddleOperator_injective hG hT (hSD'.trans he.symm))
  exact hW.fst.congr_fderiv hD

end Constrained
