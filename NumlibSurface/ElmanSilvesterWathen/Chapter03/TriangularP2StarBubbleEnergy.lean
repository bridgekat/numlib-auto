/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularP2StarBubbles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodTransverseShape

/-!
# Shape-uniform energy of triangular cubic bubble sums

The inverse affine chart controls the physical first derivative of the normalized
reference cubic. The open triangles are disjoint, so the gradient energy of a bubble
sum is bounded using the area of each triangle and the amplitude on that triangle.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem referenceBubble_contDiff : ContDiff ℝ 1 stokesTriangleReferenceBubble := by
  rw [show stokesTriangleReferenceBubble =
    fun x => 27 * ((1 - x 0 - x 1) * x 0 * x 1) from
      funext stokesTriangleReferenceBubble_apply]
  fun_prop

/-- The derivative of the mapped interior cubic is the reference derivative
composed with the inverse linear part of the cell map. -/
theorem stokesTriangleLocalBubble_fderiv_eq {Ω : Opens V}
    (T : Triangulation Ω) (i : T.elems) (x : V) :
    fderiv ℝ (stokesTriangleLocalBubble T i) x =
      (fderiv ℝ stokesTriangleReferenceBubble ((T.linearPart i).symm (x - i.val 0))).comp
        (T.linearPart i).symm.toContinuousLinearMap := by
  let A := (T.linearPart i).symm.toContinuousLinearMap
  have hA : HasFDerivAt (fun y => A (y - i.val 0)) A x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (i.val 0))
  exact (((referenceBubble_contDiff.differentiable one_ne_zero)
    (A (x - i.val 0))).hasFDerivAt.comp x hA).fderiv

/-- A single reference constant bounds the physical derivative by the inverse affine chart norm. -/
theorem exists_stokesTriangleLocalBubble_fderiv_norm_le :
    ∃ C > 0, ∀ {Ω : Opens V} (T : Triangulation Ω) (i : T.elems) {x : V},
      x ∈ T.K i →
        ‖fderiv ℝ (stokesTriangleLocalBubble T i) x‖ ≤
          C * ‖(T.linearPart i).symm.toContinuousLinearMap‖ := by
  obtain ⟨C, hC⟩ := isBounded_referenceTriangle.isCompact_closure.exists_bound_of_continuousOn
    (referenceBubble_contDiff.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro Ω T i x hx
  let M := (T.linearPart i).symm
  let y := M (x - i.val 0)
  have hy : y ∈ (referenceTriangle : Set V) := by
    change x ∈ (T.Kopens i : Set V) at hx
    rw [← T.image_referenceTriangle i] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa only [y, M, T.affine_symm] using hz
  rw [stokesTriangleLocalBubble_fderiv_eq]
  exact ((fderiv ℝ stokesTriangleReferenceBubble y).opNorm_comp_le M.toContinuousLinearMap).trans
    (mul_le_mul_of_nonneg_right ((hC y (subset_closure hy)).trans (le_max_left _ _))
      (norm_nonneg _))

variable {Ω : Opens V} (T : Triangulation Ω)

/-- The sum of the homogeneous bubble velocities with one vector amplitude on each cell. -/
def stokesTriangleBubbleSum (a : T.elems → V) : stokesZeroBoundaryVelocity Ω :=
  ∑ i, stokesTriangleBubbleVelocity T i (a i)

private def partialₗ (k l : Fin 2) : StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)).comp
    (PiLp.proj 2 (fun _ : Fin 2 => SobolevEuclidean 2 1 2 Ω) k)

/-- On each open triangle only its own bubble contributes to the weak gradient of the sum. -/
theorem stokesTriangleBubbleSum_weakDeriv_ae_eq (a : T.elems → V) (j : T.elems) (k l : Fin 2) :
    (weakDeriv ((stokesTriangleBubbleSum T a).val k) (MultiIndexLE.single l) : V → ℝ)
      =ᵐ[volume.restrict (T.K j)] fun x =>
        a j k * fderiv ℝ (stokesTriangleLocalBubble T j) x (EuclideanSpace.single l 1) := by
  classical
  let v (i : T.elems) := (stokesTriangleBubbleVelocity T i (a i)).val
  let d (i : T.elems) := partialₗ (Ω := Ω) k l (v i)
  have hd : weakDeriv ((stokesTriangleBubbleSum T a).val k) (MultiIndexLE.single l) =
      ∑ i, d i := by
    change partialₗ (Ω := Ω) k l (stokesTriangleBubbleSum T a).val = _
    simp only [stokesTriangleBubbleSum, Submodule.coe_sum, map_sum, d, v]
  rw [hd]
  have hle : volume.restrict (T.K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (T.K_subset j) le_rfl
  have h (i : T.elems) : (d i : V → ℝ) =ᵐ[volume.restrict (T.K j)] fun x =>
      if j = i then a i k * fderiv ℝ (stokesTriangleLocalBubble T i) x (EuclideanSpace.single l 1)
      else 0 := by
    change (weakDeriv (v i k) (MultiIndexLE.single l) : V → ℝ) =ᵐ[_] _
    by_cases hji : j = i <;>
      simpa [hji, v] using stokesTriangleBubbleVelocity_weakDeriv_ae_eq T i j (a i) k l
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d), ae_all_iff.2 h] with x hx hi
  rw [hx]
  simp_rw [hi]
  simp

private theorem bubbleSum_energy_eq (a : T.elems → V) :
    let u := (stokesTriangleBubbleSum T a).val
    stokesVelocityForm Ω u u =
      ∑ i, ∑ k : Fin 2, ∑ l : Fin 2, ∫ x in T.K i,
        (a i k * fderiv ℝ (stokesTriangleLocalBubble T i) x (EuclideanSpace.single l 1)) ^ 2 := by
  let u := (stokesTriangleBubbleSum T a).val
  change stokesVelocityForm Ω u u = _
  rw [stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul]
  simp_rw [(StokesElementPartition.ofTriangulation T).integral_mul_eq_sum]
  let f (i : T.elems) (k l : Fin 2) :=
    ∫ x in T.K i, (partialₗ k l u) x * (partialₗ k l u) x
  change (∑ k : Fin 2, ∑ l : Fin 2, ∑ i, f i k l) = _
  calc
    _ = ∑ k : Fin 2, ∑ i, ∑ l : Fin 2, f i k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k : Fin 2, ∑ l : Fin 2, f i k l := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      apply integral_congr_ae
      filter_upwards [stokesTriangleBubbleSum_weakDeriv_ae_eq T a i k l] with x hx
      change (partialₗ k l u) x = _ at hx
      rw [hx, pow_two]

/-- Under a common minimum-angle bound the energy of the sum of diameter-scaled
bubble velocities is bounded by an area-weighted sum of squared direction norms. -/
theorem exists_stokesTriangleBubbleSum_energy_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ B > 0, ∀ {Ω : Opens V} (T : Triangulation Ω),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ b : T.elems → V,
        let a i := poissonTriangleSize (poissonTriangleSimplex T i) • b i
        let u := (stokesTriangleBubbleSum T a).val
        stokesVelocityForm Ω u u ≤ B * ∑ i, volume.real (T.K i) * ‖b i‖ ^ 2 := by
  obtain ⟨C, hC, hder⟩ := exists_stokesTriangleLocalBubble_fderiv_norm_le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    (hθ'.trans_lt (by linarith [Real.pi_pos]))
  let M := C * (3 / Real.sin θ)
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨4 * M ^ 2, by positivity, ?_⟩
  intro Ω T hangle b
  let h (i : T.elems) := poissonTriangleSize (poissonTriangleSimplex T i)
  let a (i : T.elems) := h i • b i
  change stokesVelocityForm Ω (stokesTriangleBubbleSum T a).val
    (stokesTriangleBubbleSum T a).val ≤ _
  rw [bubbleSum_energy_eq]
  have H (i : T.elems) (k l : Fin 2) :
      (∫ x in T.K i, (a i k * fderiv ℝ (stokesTriangleLocalBubble T i) x
        (EuclideanSpace.single l 1)) ^ 2) ≤ (M * ‖b i‖) ^ 2 * volume.real (T.K i) := by
    let f := fun x => (a i k * fderiv ℝ (stokesTriangleLocalBubble T i) x
      (EuclideanSpace.single l 1)) ^ 2
    let N := ‖(T.linearPart i).symm.toContinuousLinearMap‖
    have hf : Continuous f := ((continuous_const.mul
      (((stokesTriangleLocalBubble_contDiff T i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).pow 2)
    have hfi : IntegrableOn f (T.K i) :=
      (hf.continuousOn.integrableOn_compact (T.isBounded_K i).isCompact_closure).mono_set
        subset_closure
    let : IsFiniteMeasure (volume.restrict (T.K i)) :=
      isFiniteMeasure_restrict.2 (T.isBounded_K i).measure_lt_top.ne
    have hpt {x : V} (hx : x ∈ T.K i) : f x ≤ (M * ‖b i‖) ^ 2 := by
      dsimp only [f]
      rw [← sq_abs, abs_mul]
      apply (sq_le_sq₀ (by positivity) (by positivity)).2
      have hh : 0 ≤ h i := Metric.diam_nonneg
      have ha : |a i k| ≤ h i * ‖b i‖ := by
        simp only [a, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (b i) k) hh
      have hd : |fderiv ℝ (stokesTriangleLocalBubble T i) x (EuclideanSpace.single l 1)| ≤ C * N :=
        ((fderiv ℝ (stokesTriangleLocalBubble T i) x).le_opNorm _).trans
          (by simpa [EuclideanSpace.single, PiLp.norm_single] using hder T i hx)
      calc
        _ ≤ (h i * ‖b i‖) * (C * N) :=
          mul_le_mul ha hd (abs_nonneg _) (by positivity)
        _ = (C * (h i * N)) * ‖b i‖ := by ring
        _ ≤ M * ‖b i‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (stokesTriangle_size_mul_inverseNorm_le i hθ (hangle i)) hC.le) (norm_nonneg _)
    calc
      _ ≤ ∫ _ in T.K i, (M * ‖b i‖) ^ 2 :=
        integral_mono_ae hfi (integrable_const _)
          ((ae_restrict_mem (T.isOpen_K i).measurableSet).mono fun _ hx => hpt hx)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => H i k l).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_two]
  ring

end

end ElmanSilvesterWathen.Chapter03
