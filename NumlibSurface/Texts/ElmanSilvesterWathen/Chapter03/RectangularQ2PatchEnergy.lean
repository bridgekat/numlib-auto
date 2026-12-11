/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes
import Mathlib.Algebra.Order.Chebyshev

/-!
# Elman, Silvester and Wathen, Chapter 3: Energy of sums of local tests on fitted rectangles

This module accompanies Chapter 3 of [elman2014finite]. The homogeneous velocity carrier of the
fitted tensor-product Q₂ method.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*}

/-- The homogeneous velocity carrier of the fitted tensor-product Q₂ method. -/
def stokesRectangleQ2VelocitySpace (M : PoissonRectangleQ1Mesh Ω I) :
    Submodule ℝ (StokesVelocity Ω) where
  carrier := {v | ∀ a, v a ∈ M.tensorSpace G₂ ∧ v a ∈ SobolevEuclideanZero 2 1 2 Ω}
  zero_mem' a := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' hu hv a := ⟨Submodule.add_mem _ (hu a).1 (hv a).1,
    Submodule.add_mem _ (hu a).2 (hv a).2⟩
  smul_mem' c _ hv a := ⟨Submodule.smul_mem _ c (hv a).1, Submodule.smul_mem _ c (hv a).2⟩

private theorem q2_reproduces_refQ1 (f : V → ℝ) :
    poissonReferenceTensor q2Axis (poissonReferenceTensor q1Axis f) =
      poissonReferenceTensor q1Axis f := by
  let g (z : Fin 2 → ℝ) := poissonReferenceTensor q1Axis f (WithLp.toLp 2 z)
  have hg : g ∈ TensorLagrange.space ℝ (Fin 2) 2 := by
    change nodalInterp (TensorLagrange.node q1Axis) (TensorLagrange.shape q1Axis)
      (f ∘ WithLp.toLp 2) ∈ TensorLagrange.space ℝ (Fin 2) (Fintype.card (Fin 2))
    exact TensorLagrange.nodalInterp_mem_space q1Axis_injective _
  have hle : TensorLagrange.space ℝ (Fin 2) 2 ≤ TensorLagrange.space ℝ (Fin 2) 3 := by
    apply Submodule.span_mono
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p, fun a => (hp a).trans ?_, rfl⟩
    decide
  have hg' : g ∈ TensorLagrange.space ℝ (Fin 2) (Fintype.card (Fin 3)) := hle hg
  have h := TensorLagrange.nodalInterp_eq q2Axis_injective hg'
  funext x
  exact congrFun h (WithLp.ofLp x)

private theorem q2_reproduces_cellQ1 (T : PoissonRectangle) (f : V → ℝ) :
    T.tensorInterpolate (G₂).axis (T.interpolate f) = T.interpolate f := by
  unfold PoissonRectangle.interpolate
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  change poissonReferenceTensor q2Axis (T.pullback (T.tensorInterpolate q1Axis f)) ∘
    _ = _
  rw [T.pullback_tensorInterpolate, q2_reproduces_refQ1]
  rfl

/-- The assembled bilinear space is contained in the assembled biquadratic space. -/
theorem stokesRectangleQ1Space_le_q2TensorSpace (M : PoissonRectangleQ1Mesh Ω I) :
    M.q1Space ≤ M.tensorSpace G₂ := by
  rintro w ⟨f, rfl⟩
  have heq : M.tensorInterp G₂ (M.glued f) = M.q1Interp f := by
    apply ext_of_fn_ae_eq
    have hG : M.tensorGlued G₂ (M.glued f) =ᵐ[volume.restrict (Ω : Set V)] M.glued f := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hx' : x ∈ closure (Ω : Set V) := subset_closure hx
      obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hx')
      let i := M.owner t
      have hi : x ∈ closure ((M.cells i).cell : Set V) := M.triangle_in_cell t ht
      rw [M.tensorGlued_on_cell G₂ _ i hi, M.glued_on_cell f i hi]
      have hn (b : Fin 2 → Fin 3) :
          M.glued f ((M.cells i).tensorNode G₂ b) =
            (M.cells i).interpolate f ((M.cells i).tensorNode G₂ b) :=
        M.glued_on_cell f i ((M.cells i).tensorNode_mem_closure_cell G₂ b)
      rw [(M.cells i).tensorInterpolate_congr_nodes G₂ hn, q2_reproduces_cellQ1]
    exact (M.fn_tensorInterp G₂ _).trans (hG.trans (M.fn_q1Interp f).symm)
  change M.q1Interp f ∈ M.tensorSpace G₂
  rw [← heq]
  exact M.tensorInterp_mem G₂ _

/-- The enclosed physical Q₁ carrier used by the coarse transfer is a subspace
of the homogeneous Q₂ velocity carrier. -/
theorem stokesRectangleQ1VelocityTestSpace_le_q2 [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R)) :
    stokesRectangleQ1VelocityTestSpace M R hI ≤ stokesRectangleQ2VelocitySpace M := by
  intro v hv a
  exact ⟨stokesRectangleQ1Space_le_q2TensorSpace M (hv a).1,
    stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover hv a⟩

private theorem gradNorm_sum_le {D : Opens V} {E : Type*} (s : Finset E) (v : E → H[D]) :
    gradNorm (∑ e ∈ s, v e) ≤ ∑ e ∈ s, gradNorm (v e) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have hz : gradNorm (0 : H[D]) ^ 2 = 0 := by
        rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
      nlinarith only [hz, gradNorm_nonneg (0 : H[D])]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (gradNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem gradNorm_sum_sq_le {D : Opens V} {E : Type*} [Fintype E]
    (s : Finset E) (N : ℕ) (hN : s.card ≤ N) (v : E → H[D])
    (hv : ∀ e ∉ s, v e = 0) (c : E → ℝ) :
    gradNorm (∑ e, c e • v e) ^ 2 ≤ (N : ℝ) * ∑ e, c e ^ 2 * gradNorm (v e) ^ 2 := by
  classical
  have hz : gradNorm (0 : H[D]) = 0 := by
    have hz' : gradNorm (0 : H[D]) ^ 2 = 0 := by
      rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
    nlinarith only [hz', gradNorm_nonneg (0 : H[D])]
  rw [← Finset.sum_subset s.subset_univ (fun e _ he => by simp only [hv e he, smul_zero])]
  have h := (sq_le_sq₀ (gradNorm_nonneg _) (Finset.sum_nonneg fun _ _ => gradNorm_nonneg _)).2
    (gradNorm_sum_le s fun e => c e • v e)
  refine h.trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun e => gradNorm (c e • v e))).trans ?_
  simp only [gradNorm_smul, mul_pow, sq_abs]
  rw [← Finset.sum_subset s.subset_univ (fun e _ he => by
    rw [hv e he, hz, zero_pow (by decide : 2 ≠ 0), mul_zero])]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

private def restrictComponent (M : PoissonRectangleQ1Mesh Ω I) (i : I) (a : Fin 2) :
    StokesVelocity Ω →L[ℝ] H[(M.cells i).cell] :=
  (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).comp
    (PiLp.proj 2 (fun _ : Fin 2 => H[Ω]) a)

private theorem energy_eq_sum_gradNorm [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (u : StokesVelocity Ω) :
    stokesVelocityForm Ω u u = ∑ i, ∑ a, gradNorm (restrictComponent M i a u) ^ 2 := by
  rw [stokesVelocityForm_eq_sum_rectangles M]
  simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rfl

/-- Cellwise bounded overlap gives the energy of a weighted sum of local
velocity tests. The bound depends on the overlap and the largest test
energy, with a constant independent of the number of cells. -/
theorem stokesRectangle_patchEnergy_sum_le [Finite I] {E : Type*} [Fintype E]
    (M : PoissonRectangleQ1Mesh Ω I) (s : I → Finset E) (N : ℕ)
    (hN : ∀ i, (s i).card ≤ N) (u : E → StokesVelocity Ω)
    (hlocal : ∀ i e, e ∉ s i → ∀ a, poissonRectangleRestrictH1 M i (u e a) = 0)
    (B : ℝ) (hB : ∀ e, stokesVelocityForm Ω (u e) (u e) ≤ B) (c : E → ℝ) :
    stokesVelocityForm Ω (∑ e, c e • u e) (∑ e, c e • u e) ≤
      ((N : ℝ) * B) * ∑ e, c e ^ 2 := by
  let _ := Fintype.ofFinite I
  rw [energy_eq_sum_gradNorm M]
  have hl (i : I) (a : Fin 2) :
      gradNorm (restrictComponent M i a (∑ e, c e • u e)) ^ 2 ≤
        (N : ℝ) * ∑ e, c e ^ 2 * gradNorm (restrictComponent M i a (u e)) ^ 2 := by
    rw [map_sum]
    simp only [map_smul]
    exact gradNorm_sum_sq_le (s i) N (hN i) _ (fun e he => hlocal i e he a) c
  calc
    _ ≤ ∑ i, ∑ a : Fin 2, (N : ℝ) *
        ∑ e, c e ^ 2 * gradNorm (restrictComponent M i a (u e)) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hl i a
    _ = ∑ i, ∑ a : Fin 2, ∑ e, (N : ℝ) *
        (c e ^ 2 * gradNorm (restrictComponent M i a (u e)) ^ 2) := by
      simp only [Finset.mul_sum]
    _ = ∑ e, (N : ℝ) * (c e ^ 2 * stokesVelocityForm Ω (u e) (u e)) := by
      simp only [energy_eq_sum_gradNorm M, Finset.mul_sum]
      calc
        _ = ∑ i, ∑ e, ∑ a : Fin 2, (N : ℝ) *
            (c e ^ 2 * gradNorm (restrictComponent M i a (u e)) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ((N : ℝ) * B) * ∑ e, c e ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      calc
        _ ≤ (N : ℝ) * (c e ^ 2 * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB e) (sq_nonneg _))
            (Nat.cast_nonneg _)
        _ = _ := by ring

/-- A bound on the energy of weighted test sums controls the sum of the
squared pressure moments by the squared dual divergence norm. -/
theorem stokesRectangle_pressureMoments_sq_le {E : Type*} [Fintype E]
    (X : Submodule ℝ (StokesVelocity Ω)) (u : E → X)
    {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hc : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hsum : ∀ c : E → ℝ, stokesVelocityForm Ω
      (∑ e, c e • (u e : StokesVelocity Ω)) (∑ e, c e • (u e : StokesVelocity Ω)) ≤
        B * ∑ e, c e ^ 2)
    (p : StokesPressure Ω) :
    (∑ e, stokesPressureForm Ω p (u e) ^ 2) ≤
      (B / α) * ‖(stokesPressureForm Ω p).comp X.subtypeL‖ ^ 2 := by
  let b := (stokesPressureForm Ω p).comp X.subtypeL
  let c (e : E) := b (u e)
  let S := ∑ e, c e ^ 2
  let w : X := ∑ e, c e • u e
  have hw : b w = S := by
    simp only [w, S, map_sum, map_smul, smul_eq_mul, c, pow_two]
  have hSv : S ≤ ‖b‖ * ‖w‖ :=
    hw ▸ (le_abs_self (b w)).trans (b.le_opNorm w)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoe : (w : StokesVelocity Ω) = ∑ e, c e • (u e : StokesVelocity Ω) := by
    change X.subtypeL (∑ e, c e • u e) = _
    rw [map_sum]
    simp only [map_smul, Submodule.subtypeL_apply]
  have hv : ‖w‖ ^ 2 ≤ B / α * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
    refine (hc w).trans ?_
    rw [hcoe]
    exact hsum c
  change S ≤ B / α * ‖b‖ ^ 2
  by_cases hs : S = 0
  · rw [hs]
    positivity
  have hsq := (sq_le_sq₀ hS (mul_nonneg (norm_nonneg b) (norm_nonneg w))).2 hSv
  rw [mul_pow] at hsq
  have h := hsq.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hS (Ne.symm hs))
  calc
    _ = S ^ 2 := by ring
    _ ≤ _ := h.trans_eq (by ring)

end

end ElmanSilvesterWathen.Chapter03
