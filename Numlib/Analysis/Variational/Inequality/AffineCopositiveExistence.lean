/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Cone.Dual
import Numlib.Analysis.Variational.Inequality.AffineSharp
import Numlib.Analysis.Variational.Inequality.Coercivity

/-!
# Existence for copositive affine variational inequalities on cones

A constant term in the interior of the dual of the homogeneous kernel gives a
nonempty compact solution set. Positive identity regularization gives solutions
that are uniformly bounded, and a compact projection transfers solvability to
zero regularization.
-/

open Bornology ConvexAnalysis Set

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem closed_complementary_graph {X : Type*} [TopologicalSpace X]
    {K : Set V} (hK : IsClosed K) {z w : X → V} (hz : Continuous z) (hw : Continuous w) :
    IsClosed {p | z p ∈ K ∧ w p ∈ PointedCone.dual (innerₗ V) K ∧ inner ℝ (z p) (w p) = 0} := by
  have hdual : IsClosed (PointedCone.dual (innerₗ V) K : Set V) :=
    PointedCone.isClosed_dual fun y => continuous_const.inner continuous_id
  exact (hK.preimage hz).inter
    ((hdual.preimage hw).inter (isClosed_eq (hz.inner hw) continuous_const))

private theorem regularization_mul_norm_le {K : Set V} {A : V →ₗ[ℝ] V} {q x : V} {t : ℝ}
    (hA : A.IsCopositiveOn K) (hx : x ∈ K)
    (h : inner ℝ (q + A x + t • x) x ≤ 0) : t * ‖x‖ ≤ ‖q‖ := by
  by_cases hx₀ : x = 0
  · simp [hx₀, norm_nonneg]
  have hxpos := norm_pos_iff.mpr hx₀
  have hq : -‖q‖ * ‖x‖ ≤ inner ℝ q x := by
    linarith only [neg_abs_le (inner ℝ q x), abs_real_inner_le_norm q x]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact (mul_le_mul_iff_of_pos_right hxpos).mp (by nlinarith only [h, hq, hA x hx])

variable [FiniteDimensional ℝ V]

private theorem exists_uniform_bound_regularization (K : PointedCone ℝ V)
    (hK : IsClosed (K : Set V)) (A : V →ₗ[ℝ] V) (q : V) (hA : A.IsCopositiveOn (K : Set V))
    (hq : q ∈ interior (PointedCone.dual (innerₗ V) (kernel (K : Set V) A) : Set V)) :
    ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ∀ x, Complementarity.IsSolution (K : Set V)
      (fun y => q + A y + t • y) x → ‖x‖ ≤ R := by
  let C := Icc (0 : ℝ) ‖q‖ ×ˢ Metric.sphere (0 : V) 1
  let z (p : ℝ × C) := (p.2 : ℝ × V).2
  let τ (p : ℝ × C) := (p.2 : ℝ × V).1
  let f (p : ℝ × C) := p.1 • q + A (z p) + τ p • z p
  let G : Set (ℝ × C) := {p | z p ∈ (K : Set V) ∧
    f p ∈ PointedCone.dual (innerₗ V) (K : Set V) ∧ inner ℝ (z p) (f p) = 0 ∧
    inner ℝ q (z p) ≤ 0}
  let B := Prod.fst '' G
  have hz : Continuous z := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hτ : Continuous τ := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f := ((continuous_fst.smul continuous_const).add
    (A.continuous_of_finiteDimensional.comp hz)).add (hτ.smul hz)
  have hG : IsClosed G := by
    have heq : G = {p | z p ∈ (K : Set V) ∧
        f p ∈ PointedCone.dual (innerₗ V) (K : Set V) ∧ inner ℝ (z p) (f p) = 0} ∩
        {p | inner ℝ q (z p) ≤ 0} := by
      ext p
      simp only [G, mem_ofPred_eq, mem_inter_iff, and_assoc]
    rw [heq]
    exact (closed_complementary_graph hK hz hf).inter
      (isClosed_le (continuous_const.inner hz) continuous_const)
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_Icc.prod (isCompact_sphere 0 1))
  have hB : IsClosed B := isClosedMap_fst_of_compactSpace _ hG
  have hB₀ : (0 : ℝ) ∉ B := by
    rintro ⟨⟨u, p⟩, hp, rfl⟩
    obtain ⟨hpK, hpd, hpo, hpq⟩ := hp
    let d : V := (p : ℝ × V).2
    let t : ℝ := (p : ℝ × V).1
    have ht : 0 ≤ t := p.property.1.1
    have hdunit : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp p.property.2
    have hdne : d ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hdunit
      exact zero_ne_one hdunit
    change d ∈ (K : Set V) at hpK
    change inner ℝ d ((0 : ℝ) • q + A d + t • d) = 0 at hpo
    rw [zero_smul, zero_add, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hdunit, one_pow, mul_one, real_inner_comm (A d) d] at hpo
    have hquad := hA d hpK
    have ht₀ : t = 0 := by linarith only [hpo, ht, hquad]
    have hdquad : inner ℝ (A d) d = 0 := by linarith only [hpo, ht₀]
    change (0 : ℝ) • q + A d + t • d ∈ PointedCone.dual (innerₗ V) (K : Set V) at hpd
    rw [zero_smul, zero_add, ht₀, zero_smul, add_zero] at hpd
    have hdk : d ∈ kernel (K : Set V) A := by
      rw [kernel_eq_cpKernel K hK]
      exact Complementarity.isSolution_iff.mpr
        ⟨hpK, hpd, (real_inner_comm (A d) d).trans hdquad⟩
    exact (inner_pos_of_mem_interior_dual hq hdk hdne).not_ge hpq
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hB₀)
  refine ⟨max 1 ε⁻¹, fun t ht x hx => ?_⟩
  by_cases hxsmall : ‖x‖ ≤ 1
  · exact hxsmall.trans (le_max_left _ _)
  obtain ⟨hxK, hxd, hxo⟩ := Complementarity.isSolution_iff.mp hx
  change inner ℝ x (q + A x + t • x) = 0 at hxo
  have hxo' := (real_inner_comm (q + A x + t • x) x).symm.trans hxo
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans (lt_of_not_ge hxsmall)
  have htB : t ≤ ‖q‖ :=
    (le_mul_of_one_le_right ht (not_le.mp hxsmall).le).trans
      (regularization_mul_norm_le hA hxK hxo'.le)
  let u := ‖x‖⁻¹
  have hu : 0 < u := inv_pos.mpr hxpos
  let d := u • x
  have hdunit : d ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, show d = u • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos hu]
    exact inv_mul_cancel₀ hxpos.ne'
  have hp : (t, d) ∈ C := ⟨⟨ht, htB⟩, hdunit⟩
  have heq : u • (q + A x + t • x) = u • q + A d + t • d := by
    simp only [d, smul_add, map_smul, smul_comm u t x]
  have hBmem : u ∈ B := by
    refine ⟨(u, ⟨(t, d), hp⟩), ?_, rfl⟩
    change d ∈ (K : Set V) ∧
      u • q + A d + t • d ∈ PointedCone.dual (innerₗ V) (K : Set V) ∧
      inner ℝ d (u • q + A d + t • d) = 0 ∧ inner ℝ q d ≤ 0
    refine ⟨K.smul_mem hu.le hxK, ?_, ?_, ?_⟩
    · rw [← heq]
      exact (PointedCone.dual (innerₗ V) (K : Set V)).smul_mem hu.le hxd
    · rw [← heq, show d = u • x from rfl, real_inner_smul_left, real_inner_smul_right, hxo]
      simp
    · rw [show d = u • x from rfl, real_inner_smul_right]
      refine mul_nonpos_of_nonneg_of_nonpos hu.le ?_
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hxo'
      linarith only [hxo', hA x hxK, mul_nonneg ht (sq_nonneg ‖x‖)]
  have huε : ε ≤ u := by
    refine le_of_not_gt fun h => hball (mem_ball_zero_iff.mpr ?_) hBmem
    simpa only [Real.norm_eq_abs, abs_of_pos hu] using h
  change ε ≤ ‖x‖⁻¹ at huε
  have huε' : ε ≤ 1 / ‖x‖ := by rwa [one_div]
  have hmul := (le_div_iff₀ hxpos).mp huε'
  have hbound : ‖x‖ ≤ ε⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hmul)
  exact hbound.trans (le_max_right _ _)

/-- A closed convex cone, a copositive linear part and a constant term in the interior
of the dual of the VI kernel give a nonempty compact solution set. -/
theorem compact_nonempty_solutions_of_isCopositiveOn (K : PointedCone ℝ V)
    (hcl : IsClosed (K : Set V)) (A : V →ₗ[ℝ] V) (q : V) (hA : A.IsCopositiveOn (K : Set V))
    (hq : q ∈ interior (PointedCone.dual (innerₗ V) (kernel (K : Set V) A) : Set V)) :
    {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 (K : Set V) x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 (K : Set V) x} := by
  have hVI {F : V → V} {x : V} :
      IsVariationalInequalitySolution F 0 0 (K : Set V) x ↔
        Complementarity.IsSolution (K : Set V) F x :=
    Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone K) K.zero_mem
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hcont : Continuous (fun y => q + A y) :=
    continuous_const.add A.continuous_of_finiteDimensional
  obtain ⟨R, hR⟩ := exists_uniform_bound_regularization K hcl A q hA hq
  have hregularized (t : ℝ) (ht : 0 < t) :
      ∃ x, Complementarity.IsSolution (K : Set V) (fun y => q + A y + t • y) x := by
    have hc : Continuous (fun y => q + A y + t • y) :=
      hcont.add (continuous_const.smul continuous_id)
    have hB : IsBounded {x ∈ (K : Set V) | inner ℝ (q + A x + t • x) (x - (0 : V)) ≤ 0} := by
      apply (Metric.isBounded_closedBall (x := (0 : V)) (r := ‖q‖ / t)).subset
      rintro x ⟨hx, hp⟩
      rw [sub_zero] at hp
      exact mem_closedBall_zero_iff.mpr
        ((le_div_iff₀ ht).mpr (by simpa only [mul_comm] using regularization_mul_norm_le hA hx hp))
    have hs := compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
      hcl hK hc.continuousOn K.zero_mem hB
    obtain ⟨x, hx⟩ := hs.1
    exact ⟨x, hVI.mp (show IsVariationalInequalitySolution _ 0 0 (K : Set V) x from hx)⟩
  let D := Metric.closedBall (0 : V) R
  let P : Set (ℝ × D) := {p |
    Complementarity.IsSolution (K : Set V) (fun y => q + A y + p.1 • y) (p.2 : V)}
  let T := Prod.fst '' P
  have hP : IsClosed P := by
    have hz : Continuous (fun p : ℝ × D => (p.2 : V)) :=
      continuous_subtype_val.comp continuous_snd
    have hf : Continuous (fun p : ℝ × D => q + A (p.2 : V) + p.1 • (p.2 : V)) :=
      (hcont.comp hz).add (continuous_fst.smul hz)
    simpa only [P, Complementarity.isSolution_iff] using closed_complementary_graph hcl hz hf
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have hT : IsClosed T := isClosedMap_fst_of_compactSpace _ hP
  have hTpos : Ioi (0 : ℝ) ⊆ T := by
    intro t ht
    obtain ⟨x, hx⟩ := hregularized t ht
    have hxD : x ∈ D := mem_closedBall_zero_iff.mpr (hR t ht.le x hx)
    exact ⟨(t, ⟨x, hxD⟩), hx, rfl⟩
  have h₀ : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.self_mem_Ici
  have hT₀ : (0 : ℝ) ∈ T := hT.closure_subset_iff.mpr hTpos h₀
  obtain ⟨⟨t, x⟩, hx, ht⟩ := hT₀
  change t = 0 at ht
  subst t
  have hxVI : IsVariationalInequalitySolution (fun y => q + A y) 0 0 (K : Set V) (x : V) := by
    have hx' : Complementarity.IsSolution (K : Set V) (fun y => q + A y + (0 : ℝ) • y) (x : V) := hx
    exact hVI.mpr (by simpa only [zero_smul, add_zero] using hx')
  refine ⟨⟨x, hxVI⟩, (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hcont.continuousOn) ?_⟩
  intro y hy
  have hyVI : IsVariationalInequalitySolution (fun z => q + A z) 0 0 (K : Set V) y := hy
  have hy' := hVI.mp hyVI
  exact mem_closedBall_zero_iff.mpr (hR 0 le_rfl y (by simpa only [zero_smul, add_zero] using hy'))

/-- If a copositive affine VI on a closed convex cone has closed range and the kernel
dual has nonempty interior, the range contains the entire kernel dual. -/
theorem dual_kernel_subset_range_of_isClosed (K : PointedCone ℝ V) (hK : IsClosed (K : Set V))
    (A : V →ₗ[ℝ] V) (hA : A.IsCopositiveOn (K : Set V)) (hR : IsClosed (range (K : Set V) A))
    (hne : (interior (PointedCone.dual (innerₗ V) (kernel (K : Set V) A) : Set V)).Nonempty) :
    (PointedCone.dual (innerₗ V) (kernel (K : Set V) A) : Set V) ⊆ range (K : Set V) A := by
  let D := PointedCone.dual (innerₗ V) (kernel (K : Set V) A)
  have hcl : IsClosed (D : Set V) :=
    PointedCone.isClosed_dual fun y => continuous_const.inner continuous_id
  have hv : Convex ℝ (D : Set V) := (D : ConvexCone ℝ V).convex
  have hsub : interior (D : Set V) ⊆ range (K : Set V) A := fun q hq =>
    (compact_nonempty_solutions_of_isCopositiveOn K hK A q hA hq).1
  rw [← hcl.closure_eq, ← hv.closure_interior_eq_closure_of_nonempty_interior hne]
  exact hR.closure_subset_iff.mpr hsub

end AffineVI
