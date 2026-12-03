/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Calculus

/-!
# Semismoothness of products of finitely many maps
-/

open Asymptotics Filter Metric Set Topology
open scoped NNReal

variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : E → G} {a : E}

section finiteProduct

variable [Fintype ι] {u : ι → E → F} {D : ι → E → F}

/-- Finite products of Bouligand derivatives are taken coordinatewise. -/
theorem HasBouligandDerivativeAt.pi (h : ∀ i, HasBouligandDerivativeAt (u i) (D i) a) :
    HasBouligandDerivativeAt (fun x i ↦ u i x) (fun v i ↦ D i v) a := by
  classical
  choose K U hU hLip using fun i ↦ (h i).1
  let W := {x | ∀ i, x ∈ U i}
  have hW : W ∈ 𝓝 a :=
    Filter.eventually_all.mpr fun i ↦ hU i
  let κ := Finset.univ.sup K
  refine ⟨⟨κ, W, hW, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩, fun d ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hh := (hLip i).norm_sub_le (hx i) (hy i)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := K) (Finset.mem_univ i)) (norm_nonneg _))
  · change HasDerivWithinAt (fun t : ℝ ↦ fun i ↦ u i (a + t • d)) (fun i ↦ D i d) (Ici 0) 0
    exact hasDerivWithinAt_pi.mpr fun i ↦ (h i).2 d

/-- A finite family of semismooth components gives a semismooth vector map. -/
theorem IsSemismoothAt.pi (h : ∀ i, IsSemismoothAt (u i) a) :
    IsSemismoothAt (fun x i ↦ u i x) a := by
  have hD : ∀ᶠ x in 𝓝 a, ∀ i, BouligandDifferentiableAt (u i) x :=
    Filter.eventually_all.mpr fun i ↦ (h i).1
  have hEq := hD.mono fun x hx ↦
    (HasBouligandDerivativeAt.pi (fun i ↦ (hx i).hasBouligandDerivativeAt))
  refine ⟨hEq.mono fun _ hx ↦ ⟨_, hx⟩, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  have hh : ∀ᶠ x in 𝓝 a, ∀ i, ‖radialDerivativeError (u i) a x‖ ≤ ε * ‖x - a‖ :=
    Filter.eventually_all.mpr fun i ↦ (h i).2.bound hε
  filter_upwards [hEq, hh] with x hx hbound
  rw [radialDerivativeError, hx.bouligandDerivative_eq, hEq.self_of_nhds.bouligandDerivative_eq]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hbound

/-- A finite family of strongly semismooth components gives a strongly
semismooth vector map. -/
theorem IsStronglySemismoothAt.pi (h : ∀ i, IsStronglySemismoothAt (u i) a) :
    IsStronglySemismoothAt (fun x i ↦ u i x) a := by
  classical
  have hD : ∀ᶠ x in 𝓝 a, ∀ i, BouligandDifferentiableAt (u i) x :=
    Filter.eventually_all.mpr fun i ↦ (h i).1
  have hEq := hD.mono fun x hx ↦
    (HasBouligandDerivativeAt.pi (fun i ↦ (hx i).hasBouligandDerivativeAt))
  choose C hC hBound using fun i ↦ (h i).2
  let M := ∑ i, C i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨hEq.mono fun _ hx ↦ ⟨_, hx⟩, M, hM, ?_⟩
  filter_upwards [hEq, Filter.eventually_all.mpr hBound] with x hx hx'
  rw [radialDerivativeError, hx.bouligandDerivative_eq, hEq.self_of_nhds.bouligandDerivative_eq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (hx' i).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
    (Finset.mem_univ i)) (sq_nonneg _))

end finiteProduct

/-- Strong semismoothness is preserved by forming a pair. -/
theorem IsStronglySemismoothAt.prodMk (hf : IsStronglySemismoothAt f a)
    (hg : IsStronglySemismoothAt g a) : IsStronglySemismoothAt (fun x ↦ (f x, g x)) a := by
  have hD := (hf.1.and hg.1).mono fun x hx ↦
    hx.1.hasBouligandDerivativeAt.prodMk hx.2.hasBouligandDerivativeAt
  obtain ⟨C, hC, hCf⟩ := hf.2
  obtain ⟨D, hD', hDg⟩ := hg.2
  refine ⟨hD.mono fun _ hx ↦ ⟨_, hx⟩, max C D, hC.trans (le_max_left _ _), ?_⟩
  filter_upwards [hD, hCf, hDg] with x hx hxf hxg
  rw [radialDerivativeError, hx.bouligandDerivative_eq, hD.self_of_nhds.bouligandDerivative_eq]
  change max ‖radialDerivativeError f a x‖ ‖radialDerivativeError g a x‖ ≤ _
  exact max_le (hxf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    (hxg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- A continuous linear map has identically zero radial derivative error. -/
theorem ContinuousLinearMap.isStronglySemismoothAt (L : E →L[ℝ] F) (a : E) :
    IsStronglySemismoothAt L a := by
  have hD (x : E) : BouligandDifferentiableAt L x := ⟨L,
    L.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith univ_mem
      L.lipschitzWith.lipschitzOnWith⟩
  have he (x : E) : bouligandDerivative L x = L :=
    funext fun d ↦ ((L.hasFDerivAt (x := x)).hasRightLineDerivAt d).bouligandDerivative_eq
  exact ⟨Eventually.of_forall hD, 0, le_rfl, Eventually.of_forall fun x ↦ by
    simp only [radialDerivativeError, he, sub_self, norm_zero, zero_mul, le_refl]⟩
