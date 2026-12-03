/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder
import Numlib.Topology.Semicontinuity.CompactModels
import Numlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth inner compositions and finite linear Newton rows
-/

open Asymptotics Filter Set Topology
open scoped NNReal

namespace Newton

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {a : E} {T : F → Set (F →L[ℝ] G)}

private theorem smooth_backward_remainder (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ‖f a - f x - fderiv ℝ f x (a - x)‖ ≤ ε * ‖x - a‖ := by
  have hd := (hf.differentiable one_ne_zero a).hasFDerivAt
  have hnear : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x - fderiv ℝ f a‖ < ε / 2 := by
    have hc := (hf.continuous_fderiv one_ne_zero).continuousAt (x := a)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc.tendsto _ (half_pos hε)
  filter_upwards [hd.isLittleO.bound (half_pos hε), hnear] with x hx hAx
  have he : f a - f x - fderiv ℝ f x (a - x) =
      -((f x - f a - fderiv ℝ f a (x - a)) + (fderiv ℝ f a - fderiv ℝ f x) (x - a)) := by
    rw [sub_apply, ← neg_sub x a, map_neg]
    abel
  rw [he, norm_neg]
  calc
    _ ≤ ‖f x - f a - fderiv ℝ f a (x - a)‖ + ‖(fderiv ℝ f a - fderiv ℝ f x) (x - a)‖ :=
      norm_add_le _ _
    _ ≤ ε / 2 * ‖x - a‖ + ε / 2 * ‖x - a‖ := by
      apply add_le_add hx
      refine ((fderiv ℝ f a - fderiv ℝ f x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_sub_rev]
      exact hAx.le
    _ = _ := by ring

private theorem approximationAt_of_uniform_linear_remainder
    {S : E → Set (E →L[ℝ] F)} (hne : ∀ x, (S x).Nonempty)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ S x, ‖f x + A (a - x) - f a‖ ≤ ε * ‖x - a‖) :
    ApproximationAt f (fun x ↦ (fun A : E →L[ℝ] F ↦ (A : E → F)) '' S x) a := by
  apply approximationAt_of_eventually_norm_remainder_le
  · exact Eventually.of_forall fun x ↦ (hne x).image _
  · exact Eventually.of_forall fun _ A hA ↦ by rcases hA with ⟨B, _, rfl⟩; exact B.map_zero
  · intro ε hε
    exact (h ε hε).mono fun x hx A hA ↦ by
      obtain ⟨B, hB, rfl⟩ := hA
      exact hx B hB

/-- The ordinary derivative of a continuously differentiable map is a
singleton linear Newton approximation. -/
theorem isLinearApproximationAt_singleton_fderiv (hf : ContDiff ℝ 1 f) :
    IsLinearApproximationAt f (fun x ↦ {fderiv ℝ f x}) a := by
  have hne : ∀ x, ({fderiv ℝ f x} : Set (E →L[ℝ] F)).Nonempty :=
    fun _ ↦ singleton_nonempty _
  refine ⟨hf.locallyLipschitz a, approximationAt_of_uniform_linear_remainder hne ?_,
    hne, fun _ ↦ isCompact_singleton, ?_⟩
  · intro ε hε
    filter_upwards [smooth_backward_remainder (a := a) hf hε] with x hx A hA
    rw [mem_singleton_iff.mp hA]
    convert hx using 1
    rw [← norm_neg]
    congr 1
    abel
  · rw [upperHemicontinuousAt_iff]
    intro S hS
    rw [nhdsSet_singleton] at hS
    obtain ⟨O, hOS, hO, hA⟩ := mem_nhds_iff.mp hS
    have he : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ O :=
      (hf.continuous_fderiv one_ne_zero).continuousAt.tendsto.eventually (hO.mem_nhds hA)
    exact he.mono fun x hx ↦ by
      rw [nhdsSet_singleton]
      exact mem_of_superset (hO.mem_nhds hx) hOS

/-- Pulling each outer model back through the ordinary derivative gives
a linear Newton approximation of a composition with a smooth inner map. -/
theorem IsLinearApproximationAt.comp_contDiff
    (hT : ∀ y, IsLinearApproximationAt g T y) (hf : ContDiff ℝ 1 f) :
    IsLinearApproximationAt (g ∘ f)
      (fun x ↦ (fun B : F →L[ℝ] G ↦ B.comp (fderiv ℝ f x)) '' T (f x)) a := by
  have hne x := ((hT (f x)).nonempty (f x)).image
    (fun B : F →L[ℝ] G ↦ B.comp (fderiv ℝ f x))
  have hc : Continuous (fun p : E × (F →L[ℝ] G) ↦ p.2.comp (fderiv ℝ f p.1)) :=
    continuous_snd.clm_comp ((hf.continuous_fderiv one_ne_zero).comp continuous_fst)
  have hLip : LocallyLipschitz g := fun y ↦ (hT y).locallyLipschitz
  refine ⟨(hLip.comp hf.locallyLipschitz) a, approximationAt_of_uniform_linear_remainder hne ?_,
    hne, fun x ↦ ((hT (f x)).compact (f x)).image
      (hc.comp (continuous_const.prodMk continuous_id)), ?_⟩
  · intro ε hε
    obtain ⟨K, U, hU, hK⟩ := hf.locallyLipschitz a
    obtain ⟨C, hC, hB⟩ := (hT (f a)).eventually_norm_le_models
    let d := ε / ((K : ℝ) + C + 1)
    have hd : 0 < d := div_pos hε (by positivity)
    have haU := mem_of_mem_nhds hU
    have hnear := (hT (f a)).approximation.eventually_norm_remainder_le hd
    filter_upwards [hU, hf.continuous.continuousAt.eventually hnear,
      hf.continuous.continuousAt.eventually hB, smooth_backward_remainder (a := a) hf hd]
      with x hx hT' hbound hrem
    rintro A ⟨B, hBx, rfl⟩
    have hin : (B : F → G) ∈ (fun B : F →L[ℝ] G ↦ (B : F → G)) '' T (f x) :=
      mem_image_of_mem _ hBx
    have hdist := hK.norm_sub_le hx haU
    have heq : g (f x) + B (fderiv ℝ f x (a - x)) - g (f a) =
        (g (f x) + B (f a - f x) - g (f a)) - B (f a - f x - fderiv ℝ f x (a - x)) := by
      simp only [map_sub]
      abel
    change ‖g (f x) + B (fderiv ℝ f x (a - x)) - g (f a)‖ ≤ _
    rw [heq]
    calc
      _ ≤ ‖g (f x) + B (f a - f x) - g (f a)‖ + ‖B‖ * ‖f a - f x - fderiv ℝ f x (a - x)‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))
      _ ≤ d * ((K : ℝ) * ‖x - a‖) + C * (d * ‖x - a‖) := add_le_add
        ((hT' _ hin).trans (mul_le_mul_of_nonneg_left hdist hd.le))
        (mul_le_mul (hbound B hBx) hrem (norm_nonneg _) hC.le)
      _ ≤ ε * ‖x - a‖ := by
        have hEq : d * ((K : ℝ) + C + 1) = ε := by dsimp [d]; field_simp
        calc
          _ ≤ d * ((K : ℝ) + C + 1) * ‖x - a‖ := by
            nlinarith [mul_nonneg hd.le (norm_nonneg (x - a))]
          _ = _ := by rw [hEq]
  · exact ((hT (f a)).upperHemicontinuousAt.comp hf.continuous.continuousAt).continuous_image
      ((hT (f a)).compact _) hc

section EuclideanRows

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
  {u : ι → E → ℝ} {S : ι → E → Set (E →L[ℝ] ℝ)}

local notation "V" => EuclideanSpace ℝ ι
private noncomputable def rowToEuclidean (I : Type*) : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm.toContinuousLinearMap

local notation "L" => (rowToEuclidean ι)

/-- Assemble independent continuous linear coordinate rows into a
continuous linear map with Euclidean target. -/
noncomputable def assembleLinearRows (A : ι → E →L[ℝ] ℝ) : E →L[ℝ] V :=
  (L).comp (ContinuousLinearMap.pi A)

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Evaluation of an assembled linear map gives its corresponding row. -/
@[simp]
theorem assembleLinearRows_apply (A : ι → E →L[ℝ] ℝ) (x : E) (i : ι) :
    assembleLinearRows A x i = A i x := rfl

set_option linter.unusedFintypeInType false in
private theorem continuous_assembleLinearRows :
    Continuous (assembleLinearRows (E := E) (ι := ι)) := by
  let M : (ι → E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] V) :=
    { toFun := assembleLinearRows
      map_add' := fun A B ↦ by ext v i; rfl
      map_smul' := fun c A ↦ by ext v i; rfl }
  exact M.continuous_of_finiteDimensional

private theorem norm_le_coord_bound (v : V) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖v i‖ ≤ r) :
    ‖v‖ ≤ ‖L‖ * r := ((L).le_opNorm (WithLp.ofLp v)).trans
  (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hr).mpr h) (norm_nonneg _))

/-- A finite family of scalar Newton schemes assembles into a Euclidean
linear Newton scheme. -/
theorem isLinearApproximationAt_assembleLinearRows
    (h : ∀ i, IsLinearApproximationAt (u i) (S i) a) :
    IsLinearApproximationAt (fun x ↦ WithLp.toLp 2 (fun i ↦ u i x))
      (fun x ↦ assembleLinearRows '' Set.pi univ (fun i ↦ S i x)) a := by
  classical
  have hne (x : E) : (assembleLinearRows '' Set.pi univ (fun i ↦ S i x)).Nonempty := by
    choose A hA using fun i ↦ (h i).nonempty x
    exact ⟨assembleLinearRows A, A, fun i _ ↦ hA i, rfl⟩
  have hcmp (x : E) := isCompact_univ_pi fun i ↦ (h i).compact x
  refine ⟨?_, approximationAt_of_uniform_linear_remainder hne ?_, hne,
    fun x ↦ (hcmp x).image continuous_assembleLinearRows, ?_⟩
  · choose K U hU hK using fun i ↦ (h i).locallyLipschitz
    let W := {x : E | ∀ i, x ∈ U i}
    have hW : W ∈ 𝓝 a := Filter.eventually_all.mpr hU
    let M := Finset.univ.sup K
    refine ⟨‖L‖₊ * M, W, hW, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul]
    have hb := norm_le_coord_bound (WithLp.toLp 2 (fun i ↦ u i x) - WithLp.toLp 2 (fun i ↦ u i y))
      (r := (M : ℝ) * ‖x - y‖) (by positivity) fun i ↦ ?_
    · exact hb.trans_eq (by
        change ‖L‖ * (↑M * ‖x - y‖) = (‖L‖ * ↑M) * ‖x - y‖
        ring)
    · exact ((hK i).norm_sub_le (hx i) (hy i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i))
          (norm_nonneg _))
  · intro ε hε
    let d := ε / (‖L‖ + 1)
    have hd : 0 < d := div_pos hε (by positivity)
    have hall := Filter.eventually_all.mpr
      (fun i ↦ (h i).approximation.eventually_norm_remainder_le hd)
    filter_upwards [hall] with x hx A hA
    obtain ⟨B, hB, rfl⟩ := hA
    let w : V := WithLp.toLp 2 (fun i ↦ u i x) + assembleLinearRows B (a - x) -
      WithLp.toLp 2 (fun i ↦ u i a)
    have he (i : ι) : ‖w i‖ ≤ d * ‖x - a‖ :=
      hx i _ (mem_image_of_mem _ (hB i (mem_univ i)))
    calc
      ‖w‖ ≤ ‖L‖ * (d * ‖x - a‖) := norm_le_coord_bound w (by positivity) he
      _ ≤ ε * ‖x - a‖ := by
        have ht : d * (‖L‖ + 1) = ε := by dsimp [d]; field_simp
        nlinarith [mul_nonneg hd.le (norm_nonneg (x - a))]
  · have hu := upperHemicontinuousAt_pi_of_isCompact (a := a)
      (fun i ↦ (h i).upperHemicontinuousAt) (fun i ↦ (h i).compact a)
    exact hu.continuous_image (hcmp a) (continuous_assembleLinearRows.comp continuous_snd)

end EuclideanRows

end Newton
