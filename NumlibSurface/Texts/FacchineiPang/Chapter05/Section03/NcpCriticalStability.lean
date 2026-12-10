/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.CriticalCone
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Sensitivity.PolyhedralCriticalStability
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.BasicMatrix

/-!
# The mixed critical systems for nonlinear complementarity
-/

open AffineVI Complementarity ConvexAnalysis Matrix Set
open scoped Matrix

namespace FacchineiPang.Chapter05

open FacchineiPang.Chapter03

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "J" => Matrix (Fin n) (Fin n) ℝ
local notation "K" => nonnegOrthant (Fin n)

private theorem ncpHomogeneousSystem_iff_isSolution {F : E → E} {x u : E} {B : J}
    (hx : IsNonlinearSolution F x) :
    ncpHomogeneousSystem F B x u ↔
      IsVariationalInequalitySolution B.toEuclideanLin 0 0 (criticalConeAt K x (-F x)) u := by
  rw [isVariationalInequalitySolution_criticalConeAt_nonnegOrthant_iff hx]
  rfl

private theorem ncpHomogeneousSystem_iff_kernel {F : E → E} {x : E} {B : J}
    (hx : IsNonlinearSolution F x) :
    (∀ u, ncpHomogeneousSystem F B x u → u = 0) ↔
      IsRZero (criticalConeAt K x (-F x)) B.toEuclideanLin := by
  have hxvi := (isVariationalInequalitySolution_iff_isNonlinearSolution (F := F) (x := x)).mpr hx
  have hK : Polyhedral K := polyhedral_nonnegOrthant
  obtain ⟨C, he, hc⟩ := hK.exists_closed_projectionCriticalCone ⟨x, hxvi.1⟩ (x - F x)
  rw [hK.projectionCriticalCone_eq_criticalConeAt_of_isSolution hxvi] at he
  have hh : ∀ u, ncpHomogeneousSystem F B x u ↔ u ∈ kernel (C : Set E) B.toEuclideanLin := by
    intro u
    rw [ncpHomogeneousSystem_iff_isSolution hx, he, kernel, rayDirections_coe_pointedCone C hc]
    rfl
  rw [he, IsRZero, eq_singleton_iff_unique_mem]
  exact ⟨fun h => ⟨by
    rw [← hh]
    simp [ncpHomogeneousSystem], fun u hu => h u ((hh u).mpr hu)⟩,
    fun h u hu => h.2 u ((hh u).mp hu)⟩

private theorem ncpJacobian_add_id_toEuclideanLin {F : E → E} {x : E} (τ : ℝ) :
    (ncpJacobian F x + τ • (1 : J)).toEuclideanLin =
      (fderiv ℝ F x).toLinearMap + τ • LinearMap.id := by
  rw [map_add, map_smul, ncpJacobian, LinearEquiv.apply_symm_apply]
  congr 2
  ext v i
  simp [Matrix.toEuclideanLin]

/-- **Corollary 5.3.18** of [facchinei2003finite]. Trivial kernel of the
shifted mixed system for every nonnegative shift yields stability of the NCP. -/
theorem corollary_5_3_18 (d : BrouwerDegree E) {F : E → E} {x : E}
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F x) (hx : IsNonlinearSolution F x)
    (h : ∀ τ ≥ (0 : ℝ), ∀ u, ncpHomogeneousSystem F (ncpJacobian F x + τ • (1 : J)) x u →
      u = 0) : IsVIStableSolution K F x := by
  have hxvi := (isVariationalInequalitySolution_iff_isNonlinearSolution (F := F) (x := x)).mpr hx
  refine polyhedral_nonnegOrthant.isVIStableSolution_of_isRZero_regularized d hF hxvi hFd
    (fun τ hτ => ?_)
  rw [← ncpJacobian_add_id_toEuclideanLin τ]
  exact (ncpHomogeneousSystem_iff_kernel hx).mp (h τ hτ)

private theorem mulVec_support_union_degeneration {F : E → E} {x u : E} {B : J}
    (hx : IsNonlinearSolution F x) (hzero : ∀ i, 0 < F x i → u i = 0) :
    let S := ncpSupport x ∪ ncpDegenerate F x
    (∀ i : S, (B.submatrix Subtype.val Subtype.val *ᵥ fun j : S => u j) i =
      (B *ᵥ WithLp.ofLp u) i) ∧ (u ≠ 0 → (fun i : S => u i) ≠ 0) := by
  classical
  let S := ncpSupport x ∪ ncpDegenerate F x
  have hFx (i : Fin n) (hi : i ∉ S) : 0 < F x i := by
    have hup := isNonlinearSolution_iff.mp hx i
    have hxi : x i = 0 := by
      by_contra hh
      apply hi
      exact Finset.mem_union_left _ (by simpa [ncpSupport] using lt_of_le_of_ne hup.1 (Ne.symm hh))
    by_contra! hf
    exact hi (Finset.mem_union_right _ (by simpa [ncpDegenerate, hxi] using le_antisymm hf hup.2.1))
  dsimp only
  refine ⟨fun i => ?_, fun hu hz => hu ?_⟩
  · change (∑ j : S, B i j * u j) = ∑ j : Fin n, B i j * u j
    rw [Finset.sum_coe_sort (s := S) (f := fun j => B i j * u j)]
    exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hzero j (hFx j hj),
      mul_zero])
  · ext i
    by_cases hi : i ∈ S
    · simpa only [Pi.zero_apply, PiLp.zero_apply] using congrFun hz ⟨i, hi⟩
    · simpa only [PiLp.zero_apply] using hzero i (hFx i hi)

/-- **Corollary 5.3.19** of [facchinei2003finite]. With the P₀ condition
on the principal support and degeneracy block, stability is equivalent
to the trivial homogeneous mixed kernel. -/
theorem corollary_5_3_19 (d : BrouwerDegree E) {F : E → E} {x : E}
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F x) (hx : IsNonlinearSolution F x)
    (hP : let S := ncpSupport x ∪ ncpDegenerate F x
      let A := (ncpJacobian F x).submatrix (Subtype.val : S → Fin n) Subtype.val
      A.HasNonnegPrincipalMinors) :
    IsVIStableSolution K F x ↔ ∀ u, ncpHomogeneousSystem F (ncpJacobian F x) x u → u = 0 := by
  constructor
  · intro hs
    apply (ncpHomogeneousSystem_iff_kernel hx).mpr
    rw [ncpJacobian, LinearEquiv.apply_symm_apply]
    exact polyhedral_nonnegOrthant.isRZero_of_isVISemistableSolution hF hFd hs.1
  · intro h
    apply corollary_5_3_18 d hF hFd hx
    intro τ hτ u hu
    rcases hτ.eq_or_lt with he | hp
    · exact h u (by simpa only [← he, zero_smul, add_zero] using hu)
    · by_contra hn
      let A := ncpJacobian F x
      let S := ncpSupport x ∪ ncpDegenerate F x
      have ⟨heq, hne⟩ := mulVec_support_union_degeneration (B := A) hx hu.2.2
      obtain ⟨i, hi, hprod⟩ := (hasNonnegPrincipalMinors_iff_mulVec_sign _).mp hP
        (fun i : S => u i) (hne hn)
      rw [heq i] at hprod
      have hcoord : u i * ((A + τ • (1 : J)) *ᵥ WithLp.ofLp u) i = 0 := by
        rcases Finset.mem_union.mp i.property with hg | hb
        · rw [hu.1 i (by simpa [ncpSupport] using hg), mul_zero]
        · have hb' : x i = 0 ∧ F x i = 0 := by simpa [ncpDegenerate] using hb
          have hmin := hu.2.1 i hb'.1 hb'.2
          rcases min_choice (((A + τ • (1 : J)) *ᵥ WithLp.ofLp u) i) (u i) with hA | hU
          · rw [← hA, hmin, mul_zero]
          · rw [← hU, hmin, zero_mul]
      rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add] at hcoord
      have hh : 0 < u i * (τ * u i) := by
        rw [mul_left_comm]
        exact mul_pos hp (mul_self_pos.mpr hi)
      linarith only [hprod, hcoord, hh]

end FacchineiPang.Chapter05
