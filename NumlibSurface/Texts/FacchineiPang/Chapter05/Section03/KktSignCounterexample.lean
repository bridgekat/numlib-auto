/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.ActualKktStability

/-!
# Sign in the printed homogeneous KKT condition
-/

open Complementarity Complementarity.KKT Constrained Matrix
open scoped InnerProductSpace

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "J" => Matrix (Fin 1) (Fin 1) ℝ

/-- With $F(x)=x$ and $g(x)=x$ in the scalar problem, the origin with zero
multiplier is strongly stable and the sole constraint is biactive.
The nonzero direction $(-1,1)$ satisfies the printed nonpositive test in
**Corollary 5.3.22(c)** of [facchinei2003finite]. -/
theorem counterexample_5_3_22_c_originalKKT :
    let F : E → E := id
    let h : Fin 0 → E → ℝ := fun _ _ => 0
    let g : Fin 1 → E → ℝ := fun _ x => x 0
    IsVIKKTPoint F h g 0 0 0 ∧
      IsVIStronglyStableSolution mixedComplementarityOrthant
        (mixedComplementarityField (freeField F h g) (slackField g)) (pack 0 0 0) ∧
      biactive (fun i => g i 0) 0 = Finset.univ ∧
      ∃ v : E, ∃ ell : ℝ,
        fderiv ℝ (fun y => vectorLagrangian F h g y 0 0) 0 v +
          ell • gradient (g 0) 0 = 0 ∧ ell * (fderiv ℝ (g 0) 0 v) ≤ 0 ∧
          (v ≠ 0 ∨ ell ≠ 0) := by
  dsimp only
  let F : E → E := id
  let h : Fin 0 → E → ℝ := fun _ _ => 0
  let g : Fin 1 → E → ℝ := fun _ x => x 0
  have hz : IsVIKKTPoint F h g 0 0 0 := by
    rw [isVIKKTPoint_iff, mem_feasible]
    simp [vectorLagrangian, F, h, g]
  have hgD (i : Fin 1) : ContDiffAt ℝ 2 (g i) 0 := by
    change ContDiffAt ℝ 2 (EuclideanSpace.proj (0 : Fin 1) : E →L[ℝ] ℝ) (0 : E)
    exact (EuclideanSpace.proj (0 : Fin 1) : E →L[ℝ] ℝ).contDiff.contDiffAt
  have hgDeriv (i : Fin 1) : HasFDerivAt (g i)
      (EuclideanSpace.proj (0 : Fin 1) : E →L[ℝ] ℝ) (0 : E) :=
    (EuclideanSpace.proj (0 : Fin 1) : E →L[ℝ] ℝ).hasFDerivAt
  let u : E := EuclideanSpace.single 0 1
  have hu : u 0 = 1 := by simp [u]
  have hgG : HasGradientAt (g 0) u 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have he : (InnerProductSpace.toDual ℝ E) u = EuclideanSpace.proj 0 := by
      ext v
      simp [u, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [he]
    exact hgDeriv 0
  have hL : (fun y => vectorLagrangian F h g y 0 0) = id := by
    funext y
    simp [F, vectorLagrangian]
  have hQ : Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun y => vectorLagrangian F h g y 0 0) 0).toLinearMap = (1 : J) := by
    rw [hL, fderiv_id]
    apply Matrix.toEuclideanLin.injective
    rw [LinearEquiv.apply_symm_apply]
    ext y i
    simp
  have hInd : IsLICQPoint h g 0 := by
    refine ⟨hz.mem_feasible, ?_⟩
    let i₀ : Fin 0 ⊕ activeSet g 0 := Sum.inr (⟨0, rfl⟩ : activeSet g 0)
    let : Unique (Fin 0 ⊕ activeSet g 0) := ⟨⟨i₀⟩, fun i => by
      rcases i with i | i
      · exact i.elim0
      · congr 1
        exact Subtype.ext (Subsingleton.elim _ _)⟩
    rw [linearIndependent_unique_iff]
    change gradient (g 0) 0 ≠ 0
    rw [hgG.gradient]
    intro he
    have hh := congrArg (fun v : E => v 0) he
    rw [hu, PiLp.zero_apply] at hh
    exact one_ne_zero hh
  refine ⟨hz, corollary_5_3_23_nullspace_condition_implies_stronglyStableKKT hz contDiffAt_id
    (fun i => i.elim0) hgD hInd ?_, ?_, ?_⟩
  · dsimp only
    rw [hQ]
    intro v _ hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [Matrix.one_mulVec]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  · ext i
    simp [biactive]
  · refine ⟨-u, 1, ?_, ?_, Or.inr one_ne_zero⟩
    · rw [hL, fderiv_id, hgG.gradient]
      simp
    · have he : fderiv ℝ (g 0) 0 = EuclideanSpace.proj (0 : Fin 1) :=
        (hgDeriv 0).fderiv
      rw [he, map_neg]
      change 1 * -u 0 ≤ 0
      rw [hu]
      norm_num

end FacchineiPang.Chapter05
