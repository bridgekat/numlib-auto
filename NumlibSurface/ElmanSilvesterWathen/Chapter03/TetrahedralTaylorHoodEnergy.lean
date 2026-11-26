/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPressureControl

/-!
# Uniform Dirichlet energy of the quadratic chord test

The physical inverse affine chart bounds the six local quadratic
shape gradients. The length of each physical edge cancels the inverse
length in its midpoint shape derivative.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "K(" i ")" => M.partition.cell i
local notation "b(" i ", " r ")" => stokesTetrahedronPhysicalBarycentric M i r
local notation "Db(" i ", " r ")" => stokesTetrahedronPhysicalBarycentricDerivative M i r
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖
local notation "F(" i ", " e ")" => stokesTetrahedronP2EdgeShape M i e
local notation "C(" p ", " i ", " e ")" => stokesTetrahedronEdgeCoefficient M p i e
local notation "E(" p ", " i ")" => stokesTetrahedronCellChordEnergy M p i
local notation "𝓔(" i ")" => stokesTetrahedronFreeEdges M i

private theorem vertex_sub_le (i : I) (a b' : Fin 4) : ‖v(i, b') - v(i, a)‖ ≤ 2 * h(i) := by
  have hclosed : IsClosed {x : V | ‖x - v(i, a)‖ ≤ 2 * h(i)} :=
    isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hsub : closure (K(i) : Set V) ⊆ {x : V | ‖x - v(i, a)‖ ≤ 2 * h(i)} :=
    closure_minimal (fun _ hx => stokesTetrahedron_norm_sub_vertex_le M i a hx) hclosed
  apply hsub
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (p1Node_mem b')

private theorem coefficient_norm_le (p : V → ℝ) (i : I) (e : Edge 3) (he : e ∈ 𝓔(i)) :
    ‖C(p, i, e)‖ ≤ 2 * h(i) * Real.sqrt E(p, i) := by
  obtain ⟨a, b', hab, hpair⟩ := Finset.card_eq_two.mp e.card
  rw [stokesTetrahedronEdgeCoefficient_eq M p i e hab hpair, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (vertex_sub_le M i a b')
    (stokesTetrahedron_abs_edgeDifference_le M p i he hab hpair) (abs_nonneg _)
    (by positivity [stokesTetrahedronChartScale_pos M i])

private theorem bary_le_one (i : I) {x : V} (hx : x ∈ (K(i) : Set V)) (a : Fin 4) :
    0 ≤ b(i, a) x ∧ b(i, a) x ≤ 1 := by
  have hb := (stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).1 (subset_closure hx)
  exact ⟨hb a, (Finset.single_le_sum (fun r _ => hb r) (Finset.mem_univ a)).trans_eq
    (sum_bary _)⟩

private theorem shape_derivative_norm_le (i : I) (e : Edge 3) {x : V}
    (hx : x ∈ (K(i) : Set V)) : ‖fderiv ℝ (F(i, e)) x‖ ≤ 24 * inv(i) := by
  obtain ⟨a, b', hab, he⟩ := Finset.card_eq_two.mp e.card
  rw [(stokesTetrahedronP2EdgeShape_hasFDerivAt M i e hab he x).fderiv, norm_smul]
  have hb (r s : Fin 4) : ‖b(i, r) x • Db(i, s)‖ ≤ 3 * inv(i) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bary_le_one M i hx r).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bary_le_one M i hx r).2).trans
      (stokesTetrahedronBarycentricDerivative_norm_le M i s)
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hb a b') (hb b' a))) (norm_nonneg _)).trans_eq
    (by norm_num; ring)

private theorem cellChord_hasFDerivAt (p : V → ℝ) (i : I) (k : Fin 3) (x : V) :
    HasFDerivAt (fun x => stokesTetrahedronCellChord M p i x k)
      (∑ e ∈ 𝓔(i), C(p, i, e) k • fderiv ℝ (F(i, e)) x) x := by
  have h := HasFDerivAt.fun_sum (u := 𝓔(i)) fun e _ =>
    (((stokesTetrahedronP2EdgeShape_contDiff M i e).differentiable (by simp) x).hasFDerivAt
      ).const_mul (C(p, i, e) k)
  convert h using 1
  funext y
  simp only [stokesTetrahedronCellChord, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, mul_comm]

set_option maxHeartbeats 900000 in
-- The estimate uses the common six-term physical representation in every component.
private theorem cellChord_fderiv_norm_le (p : V → ℝ) (i : I) (k : Fin 3) {σ : ℝ}
    (hσ : 0 < σ) (hshape : h(i) * inv(i) ≤ σ) {x : V} (hx : x ∈ (K(i) : Set V)) :
    ‖fderiv ℝ (fun x => stokesTetrahedronCellChord M p i x k) x‖ ≤ 288 * σ * Real.sqrt E(p, i) := by
  rw [(cellChord_hasFDerivAt M p i k x).fderiv]
  have hc (e : Edge 3) : |C(p, i, e) k| ≤ ‖C(p, i, e)‖ := by
    rw [← Real.norm_eq_abs]
    let P : V →L[ℝ] ℝ := EuclideanSpace.proj k
    have hP : ‖P‖ ≤ 1 := EuclideanSpace.norm_proj_le k
    exact (P.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hP (norm_nonneg (C(p, i, e)))).trans_eq (one_mul _))
  have hcard : (𝓔(i)).card ≤ 6 := by
    have h := Finset.card_le_univ (𝓔(i))
    rw [card_edge] at h
    exact h.trans_eq (by decide)
  calc
    _ ≤ ∑ e ∈ 𝓔(i), ‖C(p, i, e) k • fderiv ℝ (F(i, e)) x‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ 𝓔(i), 48 * σ * Real.sqrt E(p, i) := by
      apply Finset.sum_le_sum
      intro e he
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ((hc e).trans (coefficient_norm_le M p i e he))
        (shape_derivative_norm_le M i e hx) (norm_nonneg _) (by
          positivity [stokesTetrahedronChartScale_pos M i])).trans ?_
      calc
        _ = 48 * (h(i) * inv(i)) * Real.sqrt E(p, i) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (show ((𝓔(i)).card : ℝ) ≤ 6 by exact_mod_cast hcard)
        (mul_nonneg (mul_nonneg (by norm_num) hσ.le) (Real.sqrt_nonneg _))).trans_eq ?_
      ring

variable [Fintype I]

/-- The assembled quadratic chord test has shape-uniform Dirichlet energy
bounded by the same pressure energy appearing in the exact divergence row. -/
theorem stokesTetrahedronChordTest_energy_le (p : V → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, h(i) * inv(i) ≤ σ) :
    stokesVelocityForm Ω (stokesTetrahedronChordTest M p).val (stokesTetrahedronChordTest M p).val ≤
      (9 * 288 ^ (2 : ℕ)) * σ ^ 2 * stokesTetrahedronChordEnergy M p := by
  let u : U₀ := ⟨_, stokesTetrahedronP2Velocity_le_zeroBoundary M
    (stokesTetrahedronChordTest M p).property⟩
  change stokesVelocityForm Ω u.val u.val ≤ _
  rw [← stokesTetrahedronCellVelocityGradientSq_sum M u]
  have hc (i : I) (k : Fin 3) :
      gradNorm (stokesTetrahedronRestrictVelocityComponentL M i k u) ^ 2 ≤
          3 * (volume.real (K(i) : Set V) * (288 * σ * Real.sqrt E(p, i)) ^ 2) := by
    let f (x : V) := stokesTetrahedronCellChord M p i x k
    have hf : ContDiff ℝ 1 f := by
      have he : f = fun x => ∑ e ∈ 𝓔(i), F(i, e) x * C(p, i, e) k := by
        funext x
        simp only [f, stokesTetrahedronCellChord, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul]
      rw [he]
      simpa only [Finset.sum_apply] using (ContDiff.sum (s := 𝓔(i)) fun e _ =>
        (stokesTetrahedronP2EdgeShape_contDiff M i e).mul
          (contDiff_const : ContDiff ℝ 1 (fun _ : V => C(p, i, e) k)))
    have hrep : fn (stokesTetrahedronRestrictVelocityComponentL M i k u)
        =ᵐ[volume.restrict (K(i) : Set V)] f :=
      (SobolevMultiIndex.fn_restrictL (M.cell_le i) (u.val k)).trans
        (stokesTetrahedronChordTest_ae M p i k)
    exact stokesTetrahedronCell_gradNorm_sq_le_of_fderiv_bound M i _ hf hrep
      (fun _ hx => cellChord_fderiv_norm_le M p i k hσ (hshape i) hx)
  unfold stokesTetrahedronCellVelocityGradientSq
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hc i k).trans_eq ?_
  unfold stokesTetrahedronChordEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_pow, Real.sq_sqrt (stokesTetrahedronCellChordEnergy_nonneg M p i)]
  change _ = (9 * 288 ^ (2 : ℕ)) * σ ^ 2 * (volume.real (K(i) : Set V) * E(p, i))
  ring

/-- The assembled chord energy is nonnegative on every fitted mesh. -/
theorem stokesTetrahedronChordEnergy_nonneg (p : V → ℝ) :
    0 ≤ stokesTetrahedronChordEnergy M p :=
  Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg
    (stokesTetrahedronCellChordEnergy_nonneg M p i)

end
end ElmanSilvesterWathen.Chapter03
