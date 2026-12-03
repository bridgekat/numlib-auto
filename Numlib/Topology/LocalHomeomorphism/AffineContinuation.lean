/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Affine
import Numlib.Topology.LocalHomeomorphism.PathFamily

/-!
# Global inversion from continuation of affine segments
-/

open Filter Set Topology
open scoped unitInterval

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

/-- A local homeomorphism on a nonempty preconnected source is a homeomorphism
onto a real normed space if it has continuation for every affine segment. -/
theorem IsLocalHomeomorph.isHomeomorph_of_affine_continuation
    [PreconnectedSpace X] [Nonempty X] (hf : IsLocalHomeomorph f)
    (hcont : ∀ y z : E, HasPathContinuation f (AffineMap.lineMap y z)) :
    IsHomeomorph f := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let q (xt : X × I) := AffineMap.lineMap (f xt.1) (f x₀) (xt.2 : ℝ)
  have hq : Continuous q := by
    have hcf : Continuous f := hf.continuous
    dsimp only [q]
    simp_rw [AffineMap.lineMap_apply_module']
    fun_prop
  have hpaths (x : X) : HasPathContinuation f (fun t ↦ q (x, projIcc 0 1 zero_le_one t)) :=
    (hcont (f x) (f x₀)).congr (fun t ht ↦ by simp [q, projIcc_of_mem zero_le_one ht])
  obtain ⟨p, ⟨hp, hpq, hp₀⟩, _⟩ :=
    hf.exists_lift_family hq continuous_id (r := id) (fun _ ↦ by simp [q]) hpaths
  have hpend (x : X) : f (p (x, 1)) = f x₀ := by simpa [q] using hpq x 1
  have hpEnd : Continuous (fun x ↦ p (x, 1)) :=
    hp.comp (continuous_id.prodMk continuous_const)
  have hend := (T2Space.isSeparatedMap f).const_of_comp hf.isLocallyInjective hpEnd
    (fun x y ↦ (hpend x).trans (hpend y).symm)
  refine ⟨hf.continuous, hf.isOpenMap, ?_, ?_⟩
  · intro x y hxy
    have hrow (a : X) : Continuous (fun t : I ↦ p (a, unitInterval.symm t)) :=
      hp.comp (continuous_const.prodMk unitInterval.continuous_symm)
    have hqq (t : I) : q (x, t) = q (y, t) := by simp only [q, hxy]
    have hre (t : I) : f (p (x, unitInterval.symm t)) = f (p (y, unitInterval.symm t)) :=
      (hpq x _).trans ((hqq _).trans (hpq y _).symm)
    have hr₀ : p (x, unitInterval.symm 0) = p (y, unitInterval.symm 0) := by
      simpa only [unitInterval.symm_zero] using hend x y
    have hrev := (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective
      (hrow x) (hrow y) (funext hre) (0 : I) hr₀
    simpa only [unitInterval.symm_one, hp₀, id_eq] using congrFun hrev (1 : I)
  · intro y
    obtain ⟨v, _, hvq, _, _⟩ := hf.exists_lift_of_hasPathContinuation
      (q := AffineMap.lineMap (f x₀) y) AffineMap.lineMap_continuous.continuousOn
      (hcont (f x₀) y) (x₀ := x₀) (by simp)
    refine ⟨v 1, ?_⟩
    simpa using hvq (x := (1 : ℝ)) (by simp)
