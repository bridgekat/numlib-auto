/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.NaturalDerivative
import Numlib.Optimization.Constrained.FixedConstraintCriticalSet
import Numlib.Optimization.Constrained.LagrangianJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionMinimax
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.WeightedModelBound

/-!
# Natural residual bounds under bounded projector multipliers
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Optimization Set
open FacchineiPang.Chapter01 FacchineiPang.Chapter04
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin e → ℝ) × (Fin m → ℝ))

/-- The two implications of **Theorem 6.2.5** of [facchinei2003finite] with
corrected multiplier hypotheses for affine equalities and convex inequalities.
The bounded multiplier qualification is imposed on the projector at the
shifted input. The sufficient test uses every base multiplier. The reverse
implication assumes that their Hessians induce the same bilinear form on the
critical cone, which holds in particular for a singleton multiplier set. -/
theorem theorem_6_2_5_of_projection_sbcq
    {F : E → E} {h : Fin e → E →ᵃ[ℝ] ℝ} {g : Fin m → E → ℝ} {a : E}
    (hF : ContDiffAt ℝ 1 F a) (hgc : ∀ j, Continuous (g j))
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (ha : a ∈ solutionSet (feasible (fun i => (h i : E → ℝ)) g) F)
    (hQ : HasProjectionSBCQAt h g (a - F a)) :
    let K := feasible (fun i => (h i : E → ℝ)) g
    let C := criticalConeAt K a (-F a)
    let S : Set M := {l | IsVIKKTPoint F (fun i => (h i : E → ℝ)) g a l.1 l.2}
    let hR := ∀ l ∈ S, ∀ d, IsVariationalInequalitySolution
      (fderiv ℝ (fun y => F y + ∑ j, l.2 j • gradient (g j) y) a) 0 0 C d → d = 0
    let hB := ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      infDist x (solutionSet K F) ≤ c * ‖variationalInequalityNaturalMap K F x‖
    let hCommon := ∀ l ∈ S, ∀ k ∈ S, ∀ v ∈ C, ∀ w ∈ C,
      inner ℝ (projectionDirectionalHessian g a l.2 v) w =
        inner ℝ (projectionDirectionalHessian g a k.2 v) w
    (hR → hB) ∧
      (hCommon → (∀ᶠ x in 𝓝 a, x ∈ solutionSet K F → x = a) → hB → hR) := by
  classical
  dsimp only
  let hh (i : Fin e) := (h i : E → ℝ)
  let K := feasible hh g
  let z := a - F a
  let S : Set M := {l | IsVIKKTPoint F hh g a l.1 l.2}
  let C := criticalConeAt K a (-F a)
  let A := fderiv ℝ F a
  let G (i : S) := projectionNewtonMetric g Finset.univ a (WithLp.toLp 2 (fun j => i.val.2 j))
  have he : K = (⋂ i, {y | h i y = 0}) ∩ ⋂ j, {y | g j y ≤ 0} := by
    ext y
    simp [K, hh, feasible]
  have hi (i : Fin e) : Continuous (hh i) :=
    (h i).continuous_of_finiteDimensional
  have hcl : IsClosed K := he ▸ (isClosed_iInter fun i => isClosed_eq (hi i)
    continuous_const).inter (isClosed_iInter fun j => isClosed_le (hgc j) continuous_const)
  have hc : Convex ℝ K := he ▸ (convex_iInter fun i => by
    change Convex ℝ ((h i) ⁻¹' ({0} : Set ℝ))
    exact (convex_singleton (0 : ℝ)).affine_preimage (h i)).inter
      (convex_iInter fun j => by simpa using (hcv j).convex_le 0)
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hne : K.Nonempty := ⟨a, haK⟩
  have hp : bestApprox K z = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hc).mp ha)).symm
  have hhg (j : Fin m) : ContDiffAt ℝ 2 (g j) (bestApprox K z) := hp.symm ▸ hg j
  obtain ⟨D, hD, _, _⟩ := theorem_4_4_1 hne hcl hc hQ hhg hcv
  obtain ⟨C', hC⟩ := exists_pointedCone_eq_criticalConeAt hc haK (-F a)
  have hPC : criticalConeAt K (bestApprox K z) (z - bestApprox K z) = C := by
    rw [hp, show z - a = -F a by dsimp [z]; abel]
  have htrans (l : M) (hl : l ∈ projectionMultipliers h g z) : l ∈ S := by
    change IsVIKKTPoint (fun y => y - z) hh g (bestApprox K z) l.1 l.2 at hl
    rw [hp, isVIKKTPoint_iff] at hl
    have hz : a - z = F a := by dsimp [z]; abel
    exact isVIKKTPoint_iff.mpr (by simpa only [vectorLagrangian, hz] using hl)
  have hMetric (i : S) (w : E) :
      projectionDirectionalHessian g a i.val.2 w = G i w := by
    simp only [G, projectionDirectionalHessian, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.id_apply, projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    congr 1
    exact (Finset.sum_coe_sort Finset.univ
      (fun j => i.val.2 j • hessianOperator (g j) a w)).symm
  have hG (i : S) : (G i).IsCoercive := ⟨1, one_pos,
    projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv Finset.univ a hg
      (WithLp.toLp 2 (fun j => i.val.2 j)) (fun j => i.property.nonneg j)⟩
  have hSig (v : E) : ∃ i : S, IsVariationalInequalitySolution (G i) 0 v C (D v) := by
    obtain ⟨l, hl, hcomp, _⟩ :=
      (proposition_4_4_4_corrected hne hcl hc hQ hhg hcv).mp (hD.2 v)
    let i : S := ⟨l, htrans l hl⟩
    refine ⟨i, ?_⟩
    change Complementarity.IsSolution
      (criticalConeAt K (bestApprox K z) (z - bestApprox K z))
      (fun w => projectionDirectionalHessian g (bestApprox K z) l.2 w - v) (D v) at hcomp
    rw [hPC, hp, show C = (C' : Set E) from hC] at hcomp
    have hVI := (Complementarity.isVariationalInequalitySolution_iff
      (isCone_coe_pointedCone C') C'.zero_mem).mpr hcomp
    rw [← hC, isVariationalInequalitySolution_zero_zero_iff] at hVI
    refine ⟨hVI.1, fun w hw => ?_⟩
    have hs := hVI.2 w hw
    change 0 ≤ inner ℝ (projectionDirectionalHessian g a i.val.2 (D v) - v) (w - D v) at hs
    rw [hMetric i, inner_sub_left, sub_nonneg] at hs
    simpa only [Pi.zero_apply, add_zero, sub_zero] using hs
  have hcmp (i : S) :
      (fun v => G i v + A v - v) = (fderiv ℝ
        (fun y => F y + ∑ j, i.val.2 j • gradient (g j) y) a : E → E) := by
    have hjac := fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      (hF.differentiableAt one_ne_zero) hg i.val.2
    funext v
    have hval := LinearMap.congr_fun hjac v
    calc
      _ = A v + G i v - v := by abel
      _ = _ := hval.symm
  have hb := theorem_6_2_5_of_weighted_models hcl hc ha A G hG
    (hD.variationalInequalityNaturalMap hF) (fun d => by
      rw [sub_sub_cancel]
      exact hSig _)
  refine ⟨fun hR => hb.1 fun i d hd => hR i.val i.property d (hcmp i ▸ hd), ?_⟩
  intro hCommon hIso hBound l hl d hd
  have hAll (i : S) (v : E) :
      IsVariationalInequalitySolution (G i) 0 v C (D v) := by
    obtain ⟨k, hk⟩ := hSig v
    refine ⟨hk.1, fun w hw => ?_⟩
    have hPair (y : E) (hy : y ∈ C) :
        inner ℝ (G i (D v)) y = inner ℝ (G k (D v)) y := by
      rw [← hMetric i, ← hMetric k]
      exact hCommon i.val i.property k.val k.property (D v) hk.1 y hy
    have he := hk.2 w hw
    simp only [Pi.zero_apply, add_zero, sub_zero] at he ⊢
    simp only [inner_sub_right] at he ⊢
    rwa [hPair w hw, hPair (D v) hk.1]
  exact hb.2 hIso (fun i v => by rw [sub_sub_cancel]; exact hAll i _) hBound
    ⟨l, hl⟩ d ((hcmp ⟨l, hl⟩).symm ▸ hd)

end FacchineiPang.Chapter06
