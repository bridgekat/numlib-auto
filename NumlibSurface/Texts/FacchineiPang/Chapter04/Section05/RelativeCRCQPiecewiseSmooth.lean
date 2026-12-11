/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.InnerProductSpace.Projection.CompactConstraints
import Numlib.Analysis.InnerProductSpace.Projection.Cone
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.PiecewiseSmooth

/-!
# Feasible-relative CRCQ does not imply a piecewise smooth projector

A cone is defined by a compact family of homogeneous halfspaces whose
boundary normals sweep an arc. An integrated violation gives a single
smooth convex defining inequality. The projector on horizontal input
directions has a component that no finite family of linear maps can match.
-/

open Constrained Filter Polynomial Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter04

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def coneVec (x y z : ℝ) : V := WithLp.toLp 2 ![x, y, z]

@[simp] private theorem coneVec_first (x y z : ℝ) : coneVec x y z 0 = x := rfl

@[simp] private theorem coneVec_second (x y z : ℝ) : coneVec x y z 1 = y := rfl

@[simp] private theorem coneVec_third (x y z : ℝ) : coneVec x y z 2 = z := rfl

private noncomputable def radius (t : ℝ) : ℝ := √(1 + t ^ 2)

private theorem radius_pos (t : ℝ) : 0 < radius t :=
  Real.sqrt_pos.mpr (by positivity)

private theorem radius_sq (t : ℝ) : radius t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private noncomputable def halfspaceContact (p : V × ℝ) : ℝ :=
  p.1 0 + p.2 * p.1 1 - radius p.2 * p.1 2

private theorem halfspaceContact_contDiff : ContDiff ℝ 2 halfspaceContact := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun p : V × ℝ ↦ p.1 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst
  have hr : ContDiff ℝ 2 radius := by
    unfold radius
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun x ↦ (by positivity : 0 < 1 + x ^ 2).ne')
  exact ((h 0).add (contDiff_snd.mul (h 1))).sub ((hr.comp contDiff_snd).mul (h 2))

private theorem halfspaceContact_convexOn (t : ℝ) :
    ConvexOn ℝ univ (fun v ↦ halfspaceContact (v, t)) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [halfspaceContact, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact le_of_eq (by ring)

private noncomputable def arcCone : PointedCone ℝ V where
  carrier := {v | ∀ t ∈ Icc (-1 : ℝ) 1, halfspaceContact (v, t) ≤ 0}
  zero_mem' := by
    intro t _
    simp [halfspaceContact]
  add_mem' := by
    intro x y hx hy t ht
    have h₁ := hx t ht
    have h₂ := hy t ht
    simp only [halfspaceContact, PiLp.add_apply] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  smul_mem' := by
    intro r x hx t ht
    have h := hx t ht
    have h' := mul_nonpos_of_nonneg_of_nonpos r.2 h
    change (r : ℝ) * (x 0 + t * x 1 - radius t * x 2) ≤ 0 at h'
    change (r : ℝ) * x 0 + t * ((r : ℝ) * x 1) - radius t * ((r : ℝ) * x 2) ≤ 0
    linarith only [h']

private theorem arcCone_feasible :
    inequalityFeasible (fun _ : Unit ↦ integratedConstraint halfspaceContact (-1) 1) =
      (arcCone : Set V) :=
  inequalityFeasible_integratedConstraint (by norm_num) halfspaceContact_contDiff.continuous

private theorem arcCone_closed : IsClosed (arcCone : Set V) := by
  rw [← arcCone_feasible]
  have hc : Continuous (integratedConstraint halfspaceContact (-1) 1) :=
    integratedConstraint_contDiff halfspaceContact_contDiff |>.continuous
  have he : inequalityFeasible (fun _ : Unit ↦ integratedConstraint halfspaceContact (-1) 1) =
      {x | integratedConstraint halfspaceContact (-1) 1 x ≤ 0} := by
    ext x
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [he]
  exact isClosed_le hc continuous_const

private theorem projection_arcCone (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    bestApprox (arcCone : Set V) (coneVec 1 t 0) = coneVec (1 / 2) (t / 2) (radius t / 2) := by
  apply (bestApprox_eq_iff ⟨0, arcCone.zero_mem⟩ arcCone_closed arcCone.convex).mpr
  constructor
  · intro u _
    have hsq : (1 + u * t) ^ 2 ≤ (radius u * radius t) ^ 2 := by
      rw [mul_pow, radius_sq, radius_sq]
      nlinarith only [sq_nonneg (u - t)]
    have h := (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq
      (abs_of_pos (mul_pos (radius_pos u) (radius_pos t))))
    simp only [halfspaceContact, coneVec_first, coneVec_second, coneVec_third]
    linarith only [h]
  · intro v hv
    have h := hv t ht
    simp only [halfspaceContact, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
      PiLp.sub_apply, coneVec_first, coneVec_second, coneVec_third] at h ⊢
    nlinarith only [h, radius_sq t]

private theorem arcCone_deriv (d : V) :
    HasRightLineDerivAt (bestApprox (arcCone : Set V)) (bestApprox (arcCone : Set V) d) 0 d := by
  have h0 : bestApprox (arcCone : Set V) 0 = 0 :=
    bestApprox_eq_self_of_mem arcCone.convex arcCone.zero_mem
  apply hasRightLineDerivAt_iff_tendsto.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  rw [rightLineSlope, zero_add, h0, sub_zero,
    bestApprox_pointedCone_nonneg_smul arcCone arcCone_closed t ht₀.le,
    inv_smul_smul₀ ht₀.ne']

private theorem coneVec_line (t : ℝ) :
    coneVec 1 t 0 = coneVec 1 0 0 + t • coneVec 0 1 0 := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

private theorem affine_intersection_finite (a b : ℝ) :
    {t : ℝ | radius t / 2 = a + t * b}.Finite := by
  let q : ℝ[X] := C 4 * (C a + X * C b) ^ 2 - (1 + X ^ 2)
  have hq (t : ℝ) : q.eval t = 4 * (a + t * b) ^ 2 - (1 + t ^ 2) := by
    simp [q, mul_comm b t]
  have hq₀ : q ≠ 0 := by
    intro hz
    have h (t : ℝ) : 4 * (a + t * b) ^ 2 - (1 + t ^ 2) = 0 := by rw [← hq t, hz, eval_zero]
    have hzero := h 0
    have hone := h 1
    have hneg := h (-1)
    have hab : a * b = 0 := by nlinarith only [hone, hneg]
    rcases mul_eq_zero.mp hab with ha | hb
    · norm_num [ha] at hzero
    · subst b
      norm_num at hzero hone
      linarith only [hzero, hone]
  refine (finite_setOfPred_isRoot hq₀).subset fun t ht ↦ ?_
  have hr := radius_sq t
  change radius t / 2 = a + t * b at ht
  change q.eval t = 0
  rw [hq]
  nlinarith only [hr, congrArg (fun x : ℝ ↦ x ^ 2) ht]

private theorem arcCone_not_piecewiseC1 :
    ¬ definition_4_5_1 univ (bestApprox (arcCone : Set V)) 0 := by
  rintro ⟨_, U, _, hU, h0, k, _, P, hP⟩
  let J (i : Fin k) := fderiv ℝ (P i) 0
  have hd (i : Fin k) : HasFDerivAt (P i) (J i) 0 :=
    ((hP.2 i 0 h0).contDiffAt (hU.mem_nhds h0)).differentiableAt_one.hasFDerivAt
  let a (i : Fin k) := J i (coneVec 1 0 0) 2
  let b (i : Fin k) := J i (coneVec 0 1 0) 2
  let S (i : Fin k) := {t | radius t / 2 = a i + t * b i}
  have hfin : (⋃ i, S i).Finite := finite_iUnion fun i ↦ affine_intersection_finite (a i) (b i)
  apply (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).not_finite
  refine hfin.subset fun t ht ↦ ?_
  obtain ⟨i, _, hi⟩ := hP.1.exists_hasRightLineDerivAt (J := fun i _ ↦ J i)
    hU h0 (fun i ↦ (hP.2 i).continuousOn) hd (coneVec 1 t 0)
  have he : bestApprox (arcCone : Set V) (coneVec 1 t 0) = J i (coneVec 1 t 0) :=
    ((arcCone_deriv _).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hi.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [projection_arcCone t ht, coneVec_line t, map_add, map_smul] at he
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change radius t / 2 = a i + t * b i
  simpa only [a, b, coneVec_third, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    using (congrArg (fun v : V ↦ v 2) he)

/-- The printed Theorem 4.5.2 fails with feasible-relative CRCQ. The
projector onto a cone can have a nonlinear dependence on the direction
at its vertex, although a C² convex inequality gives CRCQ there. -/
theorem counterexample_4_5_2_feasible_relative_crcq :
    ∃ (g : Unit → V → ℝ),
      (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, ConvexOn ℝ univ (g i)) ∧
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) 0) ∧
      ¬ definition_4_5_1 univ (bestApprox (inequalityFeasible g)) 0 := by
  let g (_ : Unit) := integratedConstraint halfspaceContact (-1) 1
  have he : inequalityFeasible g = (arcCone : Set V) := arcCone_feasible
  have h0 : (0 : V) ∈ inequalityFeasible g := he.symm ▸ arcCone.zero_mem
  refine ⟨g, fun _ ↦ integratedConstraint_contDiff halfspaceContact_contDiff,
    fun _ ↦ integratedConstraint_convexOn halfspaceContact_contDiff.continuous
      halfspaceContact_convexOn, ?_, ?_⟩
  · rw [bestApprox_eq_self_of_mem (he.symm ▸ arcCone.convex) h0]
    exact isInequalityCRCQPoint_of_nonnegative h0
      (fun _ v ↦ integratedConstraint_nonneg halfspaceContact (-1) 1 v)
  · rw [he]
    exact arcCone_not_piecewiseC1

end FacchineiPang.Chapter04
