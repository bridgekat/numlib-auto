/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Inverse
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Variational.Inequality.Sensitivity.PolyhedralLinearization
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.StrongBouligandStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalEquationStability

/-!
# Critical-cone strong stability for a polyhedral VI
-/

open ConvexAnalysis Metric Set Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 5.3.17** of [facchinei2003finite], clauses (a), (b), (e), and (f),
and the implication from (b) to the open-map clause (d). Strong stability
of the VI is equivalent to the global Lipschitz homeomorphism and unique
solvability criteria on the critical cone. The continuity hypothesis
matches the perturbation interface of Proposition 5.3.6. -/
theorem theorem_5_3_17_stability_and_unique
    {K : Set E} (hK : Polyhedral K) {F : E → E} {a : E}
    (hF : Continuous F) (hFD : ContDiffAt ℝ 1 F a)
    (ha : IsVariationalInequalitySolution F 0 0 K a) :
    let C := criticalConeAt K a (-F a)
    let A := fderiv ℝ F a
    let N := variationalInequalityNormalMap C A
    let p := definition_5_3_1_stronglyStable K F a
    let q := IsGloballyLipschitzHomeomorphism N
    let r := ∀ w : E, ∃! x, IsVariationalInequalitySolution
      (fun y => w + A y) 0 0 C x
    let s := definition_5_3_1_stronglyStable C A 0
    (p ↔ q) ∧ (q ↔ r) ∧ (r ↔ s) ∧ (q → IsOpenMap N) := by
  let C := criticalConeAt K a (-F a)
  let A := fderiv ℝ F a
  let z := a - F a
  let N := variationalInequalityNormalMap C A
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hne : K.Nonempty := ⟨a, haK⟩
  have hPa : bestApprox K z = a := by
    have h :=
      (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp ha
    exact (sub_eq_zero.mp h).symm
  have hCz : projectionCriticalCone K z = C := by
    dsimp only [projectionCriticalCone, C]
    rw [hPa]
    congr 1
    dsimp only [z]
    abel
  have hC : Polyhedral C := hK.criticalConeAt haK _
  obtain ⟨cone, hCcone, _⟩ := hK.exists_closed_projectionCriticalCone hne z
  have h0C : (0 : E) ∈ C := by rw [← hCz, hCcone]; exact cone.zero_mem
  have hCne : C.Nonempty := ⟨0, h0C⟩
  have hP := (lipschitzWith_bestApprox hne hK.isClosed hK.convex).continuous
  have hNc : Continuous (variationalInequalityNormalMap K F) :=
    ((hF.comp hP).add continuous_id).sub hP
  have hNz : variationalInequalityNormalMap K F z = 0 := by
    rw [variationalInequalityNormalMap, hPa]
    dsimp only [z]
    abel
  have hSB : HasStrongBouligandDerivativeAt (variationalInequalityNormalMap K F) N z := by
    have h := hK.hasStrongBouligandDerivativeAt_normalMap hne z (hPa.symm ▸ hFD)
    simpa only [hCz, hPa, N, A] using h
  have ht := theorem_5_2_14 isOpen_univ (mem_univ z) hNc.continuousOn hNz
    (show StronglyBouligandDifferentiableAt (variationalInequalityNormalMap K F) z from ⟨N, hSB⟩)
  dsimp only at ht
  rw [hSB.1.bouligandDerivative_eq] at ht
  obtain ⟨L, U, hU, hLU⟩ := hFD.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have h1 := proposition_5_3_6 hK.isClosed hK.convex hF ha hδ (hLU.mono hδU)
  have h2 : (IsGloballyLipschitzHomeomorphism N) ↔
      ∀ w : E, ∃! x, IsVariationalInequalitySolution (fun y => w + A y) 0 0 C x := by
    have hp := AffineVI.isPiecewiseAffine_normalMap A.toLinearMap hC hCne
    exact hp.isGloballyLipschitzHomeomorphism_iff_bijective.trans
      (variationalInequalityNormalMap_bijective_iff hCne hC.isClosed hC.convex)
  have haC : IsVariationalInequalitySolution A 0 0 C 0 :=
    isVariationalInequalitySolution_zero_zero_iff.mpr ⟨h0C, fun y _ => by simp⟩
  have h3 : definition_5_3_1_stronglyStable C A 0 ↔ definition_5_2_6 univ N 0 := by
    have hh := proposition_5_3_6 hC.isClosed hC.convex A.continuous haC
      zero_lt_one A.lipschitzWith.lipschitzOnWith
    simpa only [map_zero, sub_zero, N] using hh
  exact ⟨h1.trans ht.2.1.symm, h2, h2.symm.trans (ht.1.symm.trans h3.symm), fun hh => by
    obtain ⟨e, he, _, _, _, _⟩ := hh
    rw [← he]
    exact e.isOpenMap⟩

end FacchineiPang.Chapter05
