/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns

/-!
# Positive principal minors and unique complementarity solvability
-/

open Matrix ProductVI Set
open scoped Matrix

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

private def scalarNonnegCone : PointedCone ℝ ℝ where
  carrier := Ici 0
  zero_mem' := mem_Ici.mpr le_rfl
  add_mem' hx hy := mem_Ici.mpr (add_nonneg (mem_Ici.mp hx) (mem_Ici.mp hy))
  smul_mem' t _ hx := mem_Ici.mpr (mul_nonneg t.val_nonneg (mem_Ici.mp hx))

private theorem max_zero_sub_max_neg_zero (v : ℝ) : max v 0 - max (-v) 0 = v := by
  rcases le_total 0 v with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem max_zero_mul_max_zero_of_mul_nonpos (u v : ℝ) (h : u * v ≤ 0) :
    max u 0 * max v 0 = 0 := by
  by_cases hu : 0 < u
  · rw [max_eq_right (nonpos_of_mul_nonpos_right h hu), mul_zero]
  · rw [max_eq_right (le_of_not_gt hu), zero_mul]

/-- A matrix has strictly positive principal minors if and only if the
linear complementarity problem has a unique solution for every shift. -/
theorem hasPositivePrincipalMinors_iff_existsUnique_linear (A : Matrix ι ι ℝ) :
    (∀ S : Finset ι, 0 < (A.submatrix (Subtype.val : S → ι) Subtype.val).det) ↔
      ∀ q : ι → ℝ, ∃! x : ι → ℝ,
        ∀ i, 0 ≤ x i ∧ 0 ≤ q i + (A *ᵥ x) i ∧ x i * (q i + (A *ᵥ x) i) = 0 := by
  rw [hasPositivePrincipalMinors_iff_mulVec_sign]
  constructor
  · intro hA q
    let K : ι → PointedCone ℝ ℝ := fun _ => scalarNonnegCone
    let L := A.toEuclideanLin
    have hK : feasible (fun i => (K i : Set ℝ)) = nonnegOrthant ι := by
      ext x
      change (∀ i, 0 ≤ x i) ↔ x ∈ nonnegOrthant ι
      exact mem_nonnegOrthant_iff.symm
    have hstrict : IsStrictlySemicopositiveOn L (feasibleCone K : Set E) := by
      intro x _ hx
      have hne : WithLp.ofLp x ≠ 0 := fun h => hx (WithLp.ofLp_injective 2 h)
      obtain ⟨i, hi⟩ := hA (WithLp.ofLp x) hne
      exact ⟨i, hi⟩
    have hClosed (i : ι) : IsClosed (K i : Set ℝ) :=
      show IsClosed (Ici (0 : ℝ)) from isClosed_Ici
    obtain ⟨u, hu⟩ := (hstrict.compact_nonempty_solutions hClosed
      (WithLp.toLp 2 q) (H := 0) continuousOn_const (fun _ _ _ => by simp)).1
    have hu' : IsNonlinearSolution (fun y => WithLp.toLp 2 q + L y) u := by
      apply isVariationalInequalitySolution_iff_isNonlinearSolution.mp
      simpa only [mem_ofPred_eq, hK, Pi.zero_apply, add_zero] using hu
    let x := WithLp.ofLp u
    have hx (i : ι) : 0 ≤ x i ∧ 0 ≤ q i + (A *ᵥ x) i ∧ x i * (q i + (A *ᵥ x) i) = 0 :=
      isNonlinearSolution_iff.mp hu' i
    refine ⟨x, hx, fun y hy => ?_⟩
    by_contra hn
    obtain ⟨i, hi⟩ := hA (y - x) (sub_ne_zero.mpr hn)
    have hprod : (y i - x i) * ((A *ᵥ y) i - (A *ᵥ x) i) ≤ 0 := by
      have hxy := mul_nonneg (hy i).1 (hx i).2.1
      have hyx := mul_nonneg (hx i).1 (hy i).2.1
      nlinarith only [(hx i).2.2, (hy i).2.2, hxy, hyx]
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply] at hi
    exact hi.not_ge hprod
  · intro h v hv
    by_contra! hn
    let w := A *ᵥ v
    let xp (i : ι) := max (v i) 0
    let xm (i : ι) := max (-v i) 0
    let sp (i : ι) := max (w i) 0
    let sm (i : ι) := max (-w i) 0
    let q := sp - A *ᵥ xp
    have hx : xp - xm = v := funext fun i => max_zero_sub_max_neg_zero (v i)
    have hs : sp - sm = w := funext fun i => max_zero_sub_max_neg_zero (w i)
    have hq₁ : q + A *ᵥ xp = sp := sub_add_cancel _ _
    have hq₂ : q + A *ᵥ xm = sm := by
      dsimp only [q]
      rw [show sp - A *ᵥ xp + A *ᵥ xm = sp - (A *ᵥ xp - A *ᵥ xm) by abel,
        ← mulVec_sub, hx, show A *ᵥ v = w from rfl, ← hs, sub_sub_cancel]
    have hsp (i : ι) : xp i * sp i = 0 := max_zero_mul_max_zero_of_mul_nonpos _ _ (hn i)
    have hsm (i : ι) : xm i * sm i = 0 := max_zero_mul_max_zero_of_mul_nonpos _ _
      (by simpa only [neg_mul_neg] using hn i)
    obtain ⟨r, _, hr⟩ := h q
    have hp : xp = r := hr xp (fun i => by
      have he := congrFun hq₁ i
      change q i + (A *ᵥ xp) i = sp i at he
      rw [he]
      exact ⟨le_max_right _ _, le_max_right _ _, hsp i⟩)
    have hm : xm = r := hr xm (fun i => by
      have he := congrFun hq₂ i
      change q i + (A *ᵥ xm) i = sm i at he
      rw [he]
      exact ⟨le_max_right _ _, le_max_right _ _, hsm i⟩)
    exact hv (hx.symm.trans (sub_eq_zero.mpr (hp.trans hm.symm)))

end Complementarity
