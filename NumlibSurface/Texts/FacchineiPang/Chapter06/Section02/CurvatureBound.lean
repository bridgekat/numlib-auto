/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.NaturalDerivative
import Numlib.Optimization.Constrained.DirectionalActiveEqualities
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.WeightedModelBound

/-!
# Natural residual bounds under a curvature qualification
-/

open Constrained ConvexAnalysis Filter Metric InnerProductSpace Set
open FacchineiPang.Chapter01 FacchineiPang.Chapter05
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The two implications of **Theorem 6.2.5** of [facchinei2003finite] for
convex inequality constraints satisfying MFCQ and feasible-relative CRCQ.
Under these qualifications each extreme multiplier gives the same
directional projection model. Smoothness of the field and the constraints
is needed only at the base solution. -/
theorem theorem_6_2_5_of_mfcq_crcq
    {F : E → E} {g : Fin m → E → ℝ} {a : E}
    (hF : ContDiffAt ℝ 1 F a) (hgc : ∀ j, Continuous (g j))
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (ha : a ∈ solutionSet (inequalityFeasible g) F)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g a)
    (hCRC : IsInequalityCRCQPoint g a) :
    let K := inequalityFeasible g
    let C := criticalConeAt K a (-F a)
    let S := inequalityMultiplierSet (activeSet g a) (fun j => gradient (g j) a) (F a)
    let hR := ∀ ell ∈ S.extremePoints ℝ, ∀ d,
      IsVariationalInequalitySolution
        (fixedInequalityLagrangianJacobian F g a ell).toEuclideanLin 0 0 C d → d = 0
    let hB := ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      infDist x (solutionSet K F) ≤ c * ‖variationalInequalityNaturalMap K F x‖
    (hR → hB) ∧ ((∀ᶠ x in 𝓝 a, x ∈ solutionSet K F → x = a) → hB → hR) := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let z := a - F a
  let S := inequalityMultiplierSet (activeSet g a) (fun j => gradient (g j) a) (F a)
  let C := criticalConeAt K a (-F a)
  let A := fderiv ℝ F a
  let P := bouligandDerivative (bestApprox K) z
  let G (i : S.extremePoints ℝ) :=
    projectionNewtonMetric g Finset.univ a (WithLp.toLp 2 (fun j => i.val j))
  have he : K = ⋂ j, {y | g j y ≤ 0} := by ext y; simp [K, inequalityFeasible]
  have hcl : IsClosed K := he ▸ isClosed_iInter fun j => isClosed_le (hgc j) continuous_const
  have hc : Convex ℝ K := he ▸ convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hVI : IsVariationalInequalitySolution F 0 0 K a := ha
  have hna := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).1
  have hp : bestApprox K z = a :=
    (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
      ⟨a, hna⟩ hcl hc).mp hVI)).symm
  have hpD := (hasBouligandDerivativeAt_bestApprox_and_weighted_vi_of_local_c2 hgc hcv
    (fun j => hp.symm ▸ hg j) (by
      rw [hp]
      have hz : (fun (i : Fin 0) (_ : E) => i.elim0) = fun _ _ => (0 : ℝ) :=
        funext fun i => i.elim0
      rwa [hz]) (hp.symm ▸ hCRC)).1
  obtain ⟨C', hC', _, _, _, hS, hG⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hVI hM hCRC
  have hactive :
      ((Finset.univ.filter (fun j => g j a = 0) : Finset (Fin m)) : Set (Fin m)) =
        activeSet g a := by ext j; simp [mem_activeSet]
  rw [hactive] at hS hG
  have hgeom (i : S.extremePoints ℝ) :
      (G i).IsCoercive ∧ (∀ v, IsVariationalInequalitySolution (G i) 0 v C (P v)) ∧
        (fixedInequalityLagrangianJacobian F g a i.val).toEuclideanLin =
          A.toLinearMap + G i - 1 := by
    change (C' : Set E) = C at hC'
    rw [← hC']
    exact hG i.val i.property.1
  obtain ⟨ell, hell⟩ := exists_extreme_inequalityMultiplier _ _ _ hS
  have hmodel (i : S.extremePoints ℝ) (d : E) :
      IsVariationalInequalitySolution (G i) 0 (d - A d) C
        (d - (d - P (d - A d))) := by
    rw [sub_sub_cancel]
    exact (hgeom i).2.1 _
  have hcmp (i : S.extremePoints ℝ) :
      (fun v => G i v + A v - v) =
        ((fixedInequalityLagrangianJacobian F g a i.val).toEuclideanLin : E → E) := by
    rw [(hgeom i).2.2]
    funext v
    change G i v + A v - v = A v + G i v - v
    abel
  have hbound := theorem_6_2_5_of_weighted_models hcl hc ha A G
    (fun i => (hgeom i).1) (hpD.variationalInequalityNaturalMap hF)
    (fun d => ⟨⟨ell, hell⟩, hmodel ⟨ell, hell⟩ d⟩)
  refine ⟨fun hR => hbound.1 fun i d hd => hR i.val i.property d (hcmp i ▸ hd), ?_⟩
  intro hi hB ell hell d hd
  exact hbound.2 hi hmodel hB ⟨ell, hell⟩ d ((hcmp ⟨ell, hell⟩).symm ▸ hd)

end FacchineiPang.Chapter06
