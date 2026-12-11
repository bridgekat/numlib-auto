/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.KreinMilman
import Numlib.Optimization.Constrained.KKTIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.ProjectionSBCQBound

/-!
# The singleton extreme multiplier error bound
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Set
open FacchineiPang.Chapter01 FacchineiPang.Chapter04
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin e → ℝ) × (Fin m → ℝ))

/-- The singleton extreme multiplier alternative of **Theorem 6.2.5** of
[facchinei2003finite] under MFCQ, with affine equalities and convex
inequalities. The multiplier fiber is compact under MFCQ, so its unique
extreme point is the unique multiplier. -/
theorem theorem_6_2_5_of_mfcq_singleton_extreme
    {F : E → E} {h : Fin e → E →ᵃ[ℝ] ℝ} {g : Fin m → E → ℝ} {a : E}
    (hF : ContDiffAt ℝ 1 F a) (hgc : ∀ j, Continuous (g j))
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (ha : a ∈ solutionSet (feasible (fun i => (h i : E → ℝ)) g) F)
    (hM : IsMFCQPoint (fun i => (h i : E → ℝ)) g a) :
    let K := feasible (fun i => (h i : E → ℝ)) g
    let C := criticalConeAt K a (-F a)
    let S : Set M := {l | IsVIKKTPoint F (fun i => (h i : E → ℝ)) g a l.1 l.2}
    let hR := ∀ l ∈ S.extremePoints ℝ, ∀ d, IsVariationalInequalitySolution
      (fderiv ℝ (fun y => F y + ∑ j, l.2 j • gradient (g j) y) a) 0 0 C d → d = 0
    let hB := ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      infDist x (solutionSet K F) ≤ c * ‖variationalInequalityNaturalMap K F x‖
    (S.extremePoints ℝ).Subsingleton →
      (hR → hB) ∧ ((∀ᶠ x in 𝓝 a, x ∈ solutionSet K F → x = a) → hB → hR) := by
  intro K C S hR hB hExt
  let hh (i : Fin e) := (h i : E → ℝ)
  let z := a - F a
  have hEq : K = (⋂ i, {y | h i y = 0}) ∩ ⋂ j, {y | g j y ≤ 0} := by
    ext y
    simp [K, feasible]
  have hD (i : Fin e) : ContDiffAt ℝ 1 (hh i) a := by
    have he : hh i = fun y => (h i).linear.toContinuousLinearMap y + h i 0 := by
      funext y
      change h i y = (h i).linear y + h i 0
      simpa only [vadd_eq_add, add_zero] using (h i).map_vadd (0 : E) y
    rw [he]
    exact ((h i).linear.toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt
  have hcl : IsClosed K := hEq ▸
    (isClosed_iInter fun i => isClosed_eq (h i).continuous_of_finiteDimensional
      continuous_const).inter (isClosed_iInter fun j => isClosed_le (hgc j) continuous_const)
  have hc : Convex ℝ K := hEq ▸ (convex_iInter fun i => by
    change Convex ℝ ((h i) ⁻¹' ({0} : Set ℝ))
    exact (convex_singleton (0 : ℝ)).affine_preimage (h i)).inter
      (convex_iInter fun j => by simpa using (hcv j).convex_le 0)
  have hVI : IsVariationalInequalitySolution F 0 0 K a := ha
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).1
  have hne : K.Nonempty := ⟨a, haK⟩
  have hp : bestApprox K z = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hc).mp hVI)).symm
  have hG (j : Fin m) : ContDiffAt ℝ 1 (g j) a := (hg j).of_le (by decide)
  have hQ : HasProjectionSBCQAt h g z :=
    hasProjectionSBCQAt_of_mfcq hne hcl hc (hp.symm ▸ hM) (fun i => hp.symm ▸ hD i)
      (fun j => hp.symm ▸ hG j)
  obtain ⟨hs, hb⟩ := (isMFCQPoint_iff_kktMultiplierSet_nonempty_bounded
    hVI hD hG hF.continuousAt.continuousWithinAt).mp hM
  have hS : S = multiplierSignCone g a ∩ {l | multiplierGradient hh g a l = -F a} := by
    ext l
    exact isVIKKTPoint_iff_multiplierGradient (p := l) haK
  have hSc : IsClosed S := hS ▸ (isClosed_multiplierSignCone g a).inter
    (isClosed_eq (multiplierGradient hh g a).continuous continuous_const)
  have hComp : IsCompact S := (isCompact_iff_isClosed_bounded).mpr ⟨hSc, hb⟩
  obtain ⟨l, hl⟩ := hComp.extremePoints_nonempty hs
  have hSingle : S.extremePoints ℝ = {l} := by
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hl, fun k hk => hExt hk hl⟩
  have hSe : S = S.extremePoints ℝ := by
    have he := closure_convexHull_extremePoints hComp
      (convex_viKKTMultiplierFiber (F := F) (h := hh) (g := g) (x := a))
    rw [hSingle, convexHull_singleton, closure_singleton] at he
    exact he.symm.trans hSingle.symm
  obtain ⟨hForward, hReverse⟩ := theorem_6_2_5_of_projection_sbcq hF hgc hg hcv ha hQ
  constructor
  · intro hR
    apply hForward
    intro k hk d
    exact hR k (hSe ▸ hk) d
  · intro hi hb k hk d hd
    apply hReverse _ hi hb k (extremePoints_subset hk) d hd
    intro u hu v hv w _ t _
    change u ∈ S at hu
    change v ∈ S at hv
    have he := hExt (hSe ▸ hu) (hSe ▸ hv)
    rw [he]

end FacchineiPang.Chapter06
