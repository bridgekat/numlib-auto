/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Cone.InnerDual
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.PFunctions

/-!
# Strict feasibility from compact nonempty solutions

For a P₀ complementarity problem on a pointed product cone, localized
solvability under small constant field shifts yields strict feasibility.
-/

open Complementarity ConvexAnalysis Set
open scoped Pointwise

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 3.5.12(a)** of [facchinei2003finite]. A continuous P₀ field on
a closed pointed product cone with a nonempty compact complementarity
solution set has a strictly feasible point. -/
theorem theorem_3_5_12_a {K : ∀ i, PointedCone ℝ (Blocks i)} {F : Profile → Profile}
    (hcl : ∀ i, IsClosed (K i : Set (Blocks i)))
    (hK : ∀ i, (K i : ConvexCone ℝ (Blocks i)).Salient)
    (hF : ContinuousOn F (ProductVI.feasibleCone K : Set Profile))
    (hP : definition_3_5_8_a (fun i => (K i : Set (Blocks i))) F)
    (hne : {x | IsSolution (ProductVI.feasibleCone K : Set Profile) F x}.Nonempty)
    (hcomp : IsCompact {x | IsSolution (ProductVI.feasibleCone K : Set Profile) F x}) :
    ∃ u ∈ (ProductVI.feasibleCone K : Set Profile), F u ∈
      interior (PointedCone.dual (innerₗ Profile) (ProductVI.feasibleCone K : Set Profile) :
        Set Profile) := by
  let C := ProductVI.feasibleCone K
  let D := PointedCone.dual (innerₗ Profile) (C : Set Profile)
  have hCc : IsClosed (C : Set Profile) := ProductVI.isClosed_feasible hcl
  have hC : (C : ConvexCone ℝ Profile).Salient := by
    rw [C.salient_iff_inter_neg_eq_singleton]
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨C.zero_mem, by simp [Set.mem_neg, C.zero_mem]⟩, fun x hx => ?_⟩
    have hx' : -x ∈ C := Set.mem_neg.mp hx.2
    apply PiLp.ext
    intro i
    have hi : x i ∈ (K i : Set (Blocks i)) ∩ -(K i : Set (Blocks i)) :=
      ⟨hx.1 i, Set.mem_neg.mpr (hx' i)⟩
    rw [(K i).salient_iff_inter_neg_eq_singleton.mp (hK i)] at hi
    exact Set.mem_singleton_iff.mp hi
  obtain ⟨v, hv⟩ := (C.salient_iff_interior_nonempty_innerDual hCc).mp hC
  have hvi {G : Profile → Profile} {x : Profile} :
      IsVariationalInequalitySolution G 0 0 (C : Set Profile) x ↔
        IsSolution (C : Set Profile) G x :=
    isVariationalInequalitySolution_iff (isCone_coe_pointedCone C) C.zero_mem
  have hS : {x | IsVariationalInequalitySolution F 0 0 (C : Set Profile) x} =
      {x | IsSolution (C : Set Profile) F x} := Set.ext fun _ => hvi
  obtain ⟨ε, hε, hstab⟩ := ProductVI.IsPZeroOn.exists_solution_add_const_of_isCompact
    hP hF hcl (fun i => (K i : ConvexCone ℝ (Blocks i)).convex)
    (hS.symm ▸ hne) (hS.symm ▸ hcomp)
  let t := ε / (2 * (‖v‖ + 1))
  have ht : 0 < t := by unfold t; positivity
  have hscale : 0 < 2 * (‖v‖ + 1) := by positivity
  have hTv : ‖-(t • v)‖ < ε := calc
    _ = t * ‖v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    _ < t * (2 * (‖v‖ + 1)) :=
      mul_lt_mul_of_pos_left (by linarith only [norm_nonneg v]) ht
    _ = ε := div_mul_cancel₀ _ hscale.ne'
  obtain ⟨x, hx⟩ := hstab (-(t • v)) hTv
  obtain ⟨hxC, hxD, _⟩ := isSolution_iff.mp (hvi.mp hx)
  let w : Profile := F x + -(t • v)
  have hw : w ∈ D := hxD
  let O := (fun y : Profile => w + t • y) '' interior (D : Set Profile)
  have hO : IsOpen O :=
    ((isOpenMap_add_left w).comp (isOpenMap_smul₀ ht.ne')) _ isOpen_interior
  have hOD : O ⊆ (D : Set Profile) := by
    rintro _ ⟨y, hy, rfl⟩
    exact D.add_mem hw (D.smul_mem ht.le (interior_subset hy))
  have hxO : F x ∈ O := ⟨v, hv, by dsimp only [w]; abel⟩
  exact ⟨x, hxC, mem_interior.mpr ⟨O, hOD, hO, hxO⟩⟩

end FacchineiPang.Chapter03
