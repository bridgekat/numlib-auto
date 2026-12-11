/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.DirectionalStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# The shifted critical-cone test for stability under MFCQ and CRCQ
-/

open AffineVI Constrained ConvexAnalysis InnerProductSpace Set

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

private theorem inequalityFeasible_closed_convex {g : Fin m → E → ℝ}
    (hgc : ∀ j, Continuous (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)) :
    IsClosed (inequalityFeasible g) ∧ Convex ℝ (inequalityFeasible g) := by
  have hK : inequalityFeasible g = ⋂ j, {y | g j y ≤ 0} := by
    ext y
    simp [inequalityFeasible]
  rw [hK]
  exact ⟨isClosed_iInter fun j => isClosed_le (hgc j) continuous_const,
    convex_iInter fun j => by simpa using (hcv j).convex_le 0⟩

/-- The CRCQ variant following **Lemma 5.3.9** of [facchinei2003finite],
for convex inequalities with MFCQ. For each shift the multiplier can be chosen
independently. The derivative is that of the actual VI normal map. -/
theorem lemma_5_3_9_of_mfcq_crcq {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hPencil : ∀ τ ≥ (0 : ℝ),
      ∃ ell ∈ inequalityMultiplierSet (activeSet g x) (fun j => gradient (g j) x) (F x),
        IsRZero (criticalConeAt (inequalityFeasible g) x (-F x))
          ((fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin +
            τ • projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j)))) :
    let K := inequalityFeasible g
    let z := x - F x
    let N := variationalInequalityNormalMap K F
    HasBouligandDerivativeAt N (bouligandDerivative N z) z ∧
      (∀ v, bouligandDerivative N z v = 0 ↔ v = 0) ∧
      (BrouwerDegree.finiteDimensional E).index
        (fun y => bouligandDerivative N z (y - z)) z = 1 := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let D := bouligandDerivative (bestApprox K) z
  let A := (fderiv ℝ F x).toLinearMap
  let G (ell : M) := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
  obtain ⟨C, hC, hpoly, _, hN, _, hmodel⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hx hM hCRC
  obtain ⟨hcl, hconv⟩ := inequalityFeasible_closed_convex hgc hcv
  have hp : bestApprox K z = x :=
    (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
      ⟨x, hx.1⟩ hcl hconv).mp hx)).symm
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox K z) := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rwa [hp, he]
  have hD : HasBouligandDerivativeAt (bestApprox K) D z :=
    (hasBouligandDerivativeAt_bestApprox_and_weighted_vi_of_local_c2 hgc hcv
      (fun j => hp.symm ▸ hg j) hM' (hp.symm ▸ hCRC)).1
  have hD0 : D 0 = 0 := by
    simpa using hD.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨L, W, hW, hL⟩ := hD.1
  have hDc : Continuous D := (hD.lipschitzWith hW hL).continuous
  have hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ ell : M,
      IsVariationalInequalitySolution (G ell) 0 v (C : Set E) (D v) ∧
        IsRZero (C : Set E) (A + G ell - 1 + τ • G ell) := by
    intro τ hτ v
    obtain ⟨ell, hell, hr⟩ := hPencil τ hτ
    have hI : ((Finset.univ.filter fun j => g j x = 0 : Finset (Fin m)) : Set (Fin m)) =
        activeSet g x := by
      ext j
      simp [mem_activeSet]
    obtain ⟨_, hsol, hJ⟩ := hmodel ell (hI.symm ▸ hell)
    refine ⟨ell, hsol v, ?_⟩
    simpa only [G, A, hC, hJ] using hr
  have hresult := lemma_5_3_9_of_weighted_projection (A := A) (G := G)
    (BrouwerDegree.finiteDimensional E) hpoly.isClosed hD0 hDc hRep z
  have hactual := hN.bouligandDerivative_eq
  rw [hactual]
  exact ⟨hN, hresult⟩

/-- **Theorem 5.3.11(b)** of [facchinei2003finite] for smooth convex
inequalities with MFCQ. Continuity of the field on the feasible set suffices. -/
theorem theorem_5_3_11_b_of_mfcq_crcq {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hPencil : ∀ τ ≥ (0 : ℝ),
      ∃ ell ∈ inequalityMultiplierSet (activeSet g x) (fun j => gradient (g j) x) (F x),
        IsRZero (criticalConeAt (inequalityFeasible g) x (-F x))
          ((fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin +
            τ • projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j)))) :
    IsVIStableSolution (inequalityFeasible g) F x := by
  obtain ⟨hD, hk, hi⟩ := lemma_5_3_9_of_mfcq_crcq hF hgc hg hcv hx hM hCRC hPencil
  obtain ⟨hcl, hconv⟩ := inequalityFeasible_closed_convex hgc hcv
  exact hD.isVIStableSolution_of_normalMap_index_ne_zero_of_continuousOn
    (BrouwerDegree.finiteDimensional E) hcl hconv hFc hF.continuousAt hx
    (fun v => (hk v).mp) (hi.symm ▸ one_ne_zero)

end FacchineiPang.Chapter05
