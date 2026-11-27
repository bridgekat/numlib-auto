/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralScaledSeam

/-! # A physical defect estimate for star partitions -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "m[" D "]" => volume.restrict (D : Set V)

private theorem partition_integral_eq_sum {D : Opens V} {A : Type*} [Fintype A]
    (T : StokesElementPartition D A) {g : V → ℝ} (hg : Integrable g m[D]) :
    (∫ x in (D : Set V), g x) = ∑ a, ∫ x in (T.cell a : Set V), g x := by
  have hμ : m[D] = ∑ a, m[T.cell a] := by
    rw [← Measure.restrict_congr_set T.cover]
    exact (Measure.restrict_iUnion_ae T.disjoint (fun a =>
      (T.cell a).isOpen.measurableSet.nullMeasurableSet)).trans (Measure.sum_fintype _)
  exact (congrArg (fun μ : Measure V => ∫ x, g x ∂μ) hμ).trans
    (integral_finsetSum_measure fun a _ =>
      hg.mono_measure (Measure.restrict_mono (T.cell_le a) le_rfl))

private theorem constant_norm_sq {U : Opens V} [IsFiniteMeasure m[U]] :
    ‖stokesConstantPressure U‖ ^ 2 = (volume (U : Set V)).toReal := by
  rw [L2.norm_sq_eq_integral_sq]
  have h := (memLp_const (μ := m[U]) (p := 2) (1 : ℝ)).coeFn_toLp
  have he : (fun x => stokesConstantPressure U x ^ 2) =ᵐ[m[U]] fun _ => (1 : ℝ) := by
    filter_upwards [h] with x hx
    change stokesConstantPressure U x = 1 at hx
    simp [hx]
  rw [integral_congr_ae he]
  simp [MeasureTheory.measureReal_def]

private theorem moment_sq_le {D U : Opens V} [IsFiniteMeasure m[D]]
    (hU : U ≤ D) (p : StokesPressure D) :
    (∫ x in (U : Set V), p x) ^ 2 ≤
      (volume (U : Set V)).toReal * ∫ x in (U : Set V), p x ^ 2 := by
  let hμ : m[U] ≤ m[D] := Measure.restrict_mono hU le_rfl
  let _ : IsFiniteMeasure m[U] := isFiniteMeasure_of_le m[D] hμ
  let q : StokesPressure U := Lp.monoMeasureL hμ p
  have hq : (q : V → ℝ) =ᵐ[m[U]] p := Lp.coeFn_monoMeasureL hμ p
  have h := abs_real_inner_le_norm (stokesConstantPressure U) q
  rw [stokesConstantPressure_inner, integral_congr_ae hq] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, constant_norm_sq, L2.norm_sq_eq_integral_sq,
    integral_congr_ae (hq.mono fun _ hx => congrArg (fun t : ℝ => t ^ 2) hx)] at hh
  exact hh

private theorem divergence_norm_le_two {D : Opens V} (u : StokesVelocity D) :
    ‖stokesDivergence D u‖ ≤ 2 * ‖u‖ := by
  rw [stokesDivergence_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 2, ‖u‖ := Finset.sum_le_sum fun a _ =>
      (norm_weakDeriv_single_le_gradNorm _ _).trans
        ((gradNorm_le_norm _).trans (PiLp.norm_apply_le u a))
    _ = _ := by rw [Fin.sum_univ_two, two_mul]

set_option maxHeartbeats 1400000 in
-- Apply physical cellwise Cauchy–Schwarz, then the Euclidean edge pairing.
/-- In a physical star partition, each leaf contributes its own integrated
mean-zero defect. If each leaf's volume is at most the squared corresponding
edge weight times a common squared constant, the weighted graph estimate
is independent of the number of leaves and the ratios of the edge weights. -/
theorem stokesMacroelement_starGraph_defect
    {D : Opens V} [IsFiniteMeasure m[D]] {E : Type*} [Fintype E]
    (T : StokesElementPartition D (Option E)) (weight : E → ℝ)
    (hweight : ∀ e, 0 < weight e) {C : ℝ} (hC : 0 ≤ C)
    (hvol : ∀ e, (volume (T.cell (some e) : Set V)).toReal ≤ C ^ 2 * weight e ^ 2)
    (p : stokesMeanZeroPressure D) (z : Option E → ℝ) :
    |∑ a, (∫ x in (T.cell a : Set V), (p : StokesPressure D) x) * z a| ≤
      C * ‖p‖ * ‖(WithLp.toLp 2 fun e => weight e * (z (some e) - z none) :
        EuclideanSpace ℝ E)‖ := by
  let r (a : Option E) := ∫ x in (T.cell a : Set V), (p : StokesPressure D) x
  let ψ : StokesPressure D := p
  let d : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => r (some e) / weight e
  let b : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => weight e * (z (some e) - z none)
  have hlocal (e : E) : (r (some e) / weight e) ^ 2 ≤
      C ^ 2 * ∫ x in (T.cell (some e) : Set V), ψ x ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hweight e))]
    have h := (moment_sq_le (T.cell_le (some e)) ψ).trans
      (mul_le_mul_of_nonneg_right (hvol e) (integral_nonneg fun _ => sq_nonneg _))
    exact h.trans_eq (by ring)
  have hnorm : ‖d‖ ≤ C * ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    change ‖d‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, L2.norm_sq_eq_integral_sq,
      partition_integral_eq_sum T (Lp.memLp ψ).integrable_sq, Fintype.sum_option]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ ∑ e, C ^ 2 * ∫ x in (T.cell (some e) : Set V), ψ x ^ 2 :=
        Finset.sum_le_sum fun e _ => hlocal e
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg C)
  have hp := (mem_stokesMeanZeroPressure D ψ).mp p.property
  have ht := (partition_integral_eq_sum T ((Lp.memLp ψ).integrable (by norm_num))).symm.trans hp
  change (∑ a, r a) = 0 at ht
  have hz : (∑ a, r a * z a) = ⟪d, b⟫_ℝ := by
    rw [Fintype.sum_option] at ht ⊢
    rw [PiLp.inner_apply]
    have hc (e : E) : ⟪d e, b e⟫_ℝ = r (some e) * (z (some e) - z none) := by
      rw [Real.inner_apply]
      change (r (some e) / weight e) * (weight e * (z (some e) - z none)) = _
      rw [← mul_assoc, div_mul_cancel₀ _ (hweight e).ne']
    simp_rw [hc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith only [congrArg (fun t : ℝ => t * z none) ht]
  change |∑ a, r a * z a| ≤ C * ‖p‖ * ‖b‖
  rw [hz]
  exact (abs_real_inner_le_norm d b).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

set_option maxHeartbeats 1650000 in
-- Instantiate the seam graph with zero base map and the physical outflow sum.
open scoped Classical in
/-- On a fitted star partition, one physical seam per leaf and a bound on
leaf area divided by squared seam flux give a conservative transfer on all
homogeneous Sobolev velocities. The root can have arbitrary volume. -/
theorem stokesQuadrilateral_conservativeTransfer_of_starGeometry
    {D : Opens V} [IsFiniteMeasure m[D]] {I E : Type*} [Finite I] [Fintype E]
    (M : PoissonConvexQuadrilateralMesh D I) (S : E → StokesFittedQuadrilateralSeam M)
    {J : Option E → Type*} [∀ a, Finite (J a)]
    (T : StokesElementPartition D (Option E))
    (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
    (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
    (owner : I → Option E) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)
    (hleft : ∀ e, owner ((S e).embedding.fine 0) = some e)
    (hright : ∀ e, owner ((S e).embedding.fine 1) = none)
    (N : ℕ) (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α C : ℝ} (hB₀ : 0 ≤ B) (hα : 0 < α) (hC : 0 ≤ C)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (hvol : ∀ e, (volume (T.cell (some e) : Set V)).toReal ≤ C ^ 2 * (S e).flux ^ 2)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (Real.sqrt ((N : ℝ) * B / α) * (2 * C)) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  let base : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M := fun _ => 0
  have hbase (u : stokesZeroBoundaryVelocity D) : ‖base u‖ ≤ 0 * ‖u‖ := by
    simp only [base, norm_zero, zero_mul, le_refl]
  have hzero (a : Option E) :
      (∫ x in (T.cell a : Set V), stokesDivergence D (0 : StokesVelocity D) x) = 0 := by
    rw [← stokesIntegratedDivergenceL_apply (T.cell_le a), map_zero]
  obtain ⟨tr, hb, hm⟩ := stokesQuadrilateral_conservativeTransfer_of_graphEstimate
    M S T P F owner howner N hN (K₀ := 0) (K₁ := 2 * C) hB₀ hα (by positivity) hB
    hcoer base hbase (fun u z => by
      let p : stokesMeanZeroPressure D :=
        ⟨stokesDivergence D u, stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) u⟩
      have h := stokesMacroelement_starGraph_defect T (fun e => (S e).flux)
        (fun e => (S e).flux_pos) hC hvol p z
      simp only [base, Submodule.coe_zero, hzero, sub_zero, hleft, hright]
      refine h.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      change C * ‖stokesDivergence D (u : StokesVelocity D)‖ ≤ (2 * C) * ‖(u : StokesVelocity D)‖
      exact (mul_le_mul_of_nonneg_left (divergence_norm_le_two (u : StokesVelocity D)) hC)
        |>.trans_eq (by ring))
  exact ⟨tr, fun u => by simpa only [zero_add] using hb u, hm⟩

end
end ElmanSilvesterWathen.Chapter03
