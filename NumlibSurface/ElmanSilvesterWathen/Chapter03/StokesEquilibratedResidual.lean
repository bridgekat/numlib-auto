/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorForcedReliability

/-! # Guaranteed Stokes residual bounds by physical stress equilibration -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" G "]" => SobolevEuclidean 2 1 2 G

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : StokesElementPartition Ω I)

private abbrev cellH1 (i : I) (v : H[Ω]) : H[M.cell i] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i) v

private abbrev cellL2 (i : I) (q : StokesPressure Ω) : StokesPressure (M.cell i) :=
  Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q

local notation "∂[" j "]" => fun u => weakDeriv u (MultiIndexLE.single j)

/-- The row entries of a physical stress lie in the cellwise $L^2$ spaces.
The velocity-gradient formulation uses the nonsymmetric stress $\nabla u-pI$. -/
abbrev StokesBrokenStress := ∀ i, Fin 2 → Fin 2 → StokesPressure (M.cell i)

/-- Pair the cell stress with the weak gradient of a conforming velocity. -/
def stokesStressPairing (S : StokesBrokenStress M) (v : StokesVelocity Ω) : ℝ :=
  ∑ i, ∑ k, ∑ j, ⟪S i k j, ∂[j] (cellH1 M i (v k))⟫_ℝ

/-- Physical weak equilibrium on the homogeneous essential trace space.
For a volume body force and a prescribed natural traction, this is the weak
Green identity for a row-wise equilibrated stress. -/
def stokesEquilibratedStress (X : Submodule ℝ (StokesVelocity Ω))
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (S : StokesBrokenStress M) : Prop :=
  ∀ v : X, stokesStressPairing M S v = ℓ v

/-- The cellwise weak gradient minus the discrete pressure times the identity. -/
def stokesDiscreteBrokenStress (w : StokesVelocity Ω) (ph : StokesPressure Ω) :
    StokesBrokenStress M :=
  fun i k j => ∂[j] (cellH1 M i (w k)) - if k = j then cellL2 M i ph else 0

/-- The physical estimator combines the $L^2$ stress defect with the divergence
defect. It requires no derivatives of the discrete pressure across cells. -/
def stokesEquilibratedIndicator (S : StokesBrokenStress M) (w : StokesVelocity Ω)
    (ph : StokesPressure Ω) : ℝ :=
  Real.sqrt ((∑ i, ∑ k, ∑ j, ‖S i k j - stokesDiscreteBrokenStress M w ph i k j‖ ^ 2) +
    ‖stokesDivergence Ω w‖ ^ 2)


/-- A reconstructed stress obtained by adding cellwise gradient corrections
has squared stress-defect energy equal to the sum of their Dirichlet energies. -/
theorem stokesEquilibratedIndicator_eq_of_gradientCorrection
    (w : StokesVelocity Ω) (ph : StokesPressure Ω) (z : ∀ i, Fin 2 → H[M.cell i]) :
    stokesEquilibratedIndicator M (fun i k j =>
      stokesDiscreteBrokenStress M w ph i k j + ∂[j] (z i k)) w ph =
      Real.sqrt ((∑ i, ∑ k, gradNorm (z i k) ^ 2) + ‖stokesDivergence Ω w‖ ^ 2) := by
  unfold stokesEquilibratedIndicator
  simp only [add_sub_cancel_left]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Elliptic.gradNorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem inner_eq_sum (q r : StokesPressure Ω) :
    ⟪q, r⟫_ℝ = ∑ i, ⟪cellL2 M i q, cellL2 M i r⟫_ℝ := by
  rw [L2.inner_eq_integral_mul, M.integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_monoMeasureL _ q).symm.mul (Lp.coeFn_monoMeasureL _ r).symm)

private theorem dirichlet_eq_sum_of_derivatives (w v : H[Ω]) :
    Elliptic.dirichletForm Ω w v = ∑ i, ∑ j : Fin 2,
      ⟪∂[j] (cellH1 M i w), ∂[j] (cellH1 M i v)⟫_ℝ := by
  rw [Elliptic.dirichletForm_apply_inner]
  simp_rw [inner_eq_sum M]
  rw [Finset.sum_comm]
  rfl

private theorem discreteStress_pairing (w v : StokesVelocity Ω) (ph : StokesPressure Ω) :
    stokesStressPairing M (stokesDiscreteBrokenStress M w ph) v =
      stokesVelocityForm Ω w v - stokesPressureForm Ω ph v := by
  have hd : stokesPressureForm Ω ph v =
      ∑ i, ∑ k : Fin 2, ⟪cellL2 M i ph, ∂[k] (cellH1 M i (v k))⟫_ℝ := by
    change ⟪ph, stokesDivergence Ω v⟫_ℝ = _
    rw [stokesDivergence_apply, inner_sum]
    simp_rw [inner_eq_sum M]
    rw [Finset.sum_comm]
    rfl
  rw [stokesStressPairing, stokesVelocityForm_apply, hd]
  simp_rw [dirichlet_eq_sum_of_derivatives M]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [stokesDiscreteBrokenStress, inner_sub_left, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), inner_zero_left]
  · simp

private def stressEnergy (S : StokesBrokenStress M) (d : StokesPressure Ω) :
    WithLp 2 ((PiLp 2 (fun i => PiLp 2 (fun _ : Fin 2 =>
      PiLp 2 (fun _ : Fin 2 => StokesPressure (M.cell i))))) × StokesPressure Ω) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun k => WithLp.toLp 2 (S i k))), d)

private theorem stressEnergy_norm (S : StokesBrokenStress M) (d : StokesPressure Ω) :
    ‖stressEnergy M S d‖ =
      Real.sqrt ((∑ i, ∑ k, ∑ j, ‖S i k j‖ ^ 2) + ‖d‖ ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [stressEnergy, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.norm_sq_eq_of_L2]

private def testStress (v : StokesVelocity Ω) : StokesBrokenStress M :=
  fun i k j => ∂[j] (cellH1 M i (v k))

private theorem testStress_sq (v : StokesVelocity Ω) :
    (∑ i, ∑ k, ∑ j, ‖testStress M v i k j‖ ^ 2) =
      stokesVelocityGradientNorm v ^ 2 := by
  rw [stokesVelocityGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [testStress, ← real_inner_self_eq_norm_sq]
  rw [← dirichlet_eq_sum_of_derivatives M, Elliptic.dirichletForm_self_eq_gradNorm_sq]


set_option maxHeartbeats 3500000 in
-- The broken stress and the restricted Sobolev gradient lie in a dependent Hilbert product.
/-- Equilibrium bounds the signed weak momentum defect of any comparison fields.
The test uses the physical velocity gradient and the estimate requires only
the comparison fields and the given load. -/
theorem stokesEquilibrated_momentum_bound (X : Submodule ℝ (StokesVelocity Ω))
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (S : StokesBrokenStress M)
    (hS : stokesEquilibratedStress M X ℓ S)
    (w : StokesVelocity Ω) (ph : StokesPressure Ω) (v : X) :
    |ℓ v - stokesVelocityForm Ω w v + stokesPressureForm Ω ph v| ≤
      stokesEquilibratedIndicator M S w ph * stokesVelocityGradientNorm (v : StokesVelocity Ω) := by
  let D : StokesBrokenStress M := fun i k j => S i k j - stokesDiscreteBrokenStress M w ph i k j
  have hm : stokesStressPairing M D v =
      ℓ v - stokesVelocityForm Ω w v + stokesPressureForm Ω ph v := by
    simp only [D, stokesStressPairing, inner_sub_left, Finset.sum_sub_distrib]
    change stokesStressPairing M S v -
      stokesStressPairing M (stokesDiscreteBrokenStress M w ph) v = _
    rw [hS v, discreteStress_pairing]
    ring
  have hη : ‖stressEnergy M D 0‖ ≤ stokesEquilibratedIndicator M S w ph := by
    rw [stressEnergy_norm]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have htest : ‖stressEnergy M (testStress M v) 0‖ =
      stokesVelocityGradientNorm (v : StokesVelocity Ω) := by
    rw [stressEnergy_norm, testStress_sq]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  have h := abs_real_inner_le_norm (stressEnergy M D 0) (stressEnergy M (testStress M v) 0)
  rw [htest] at h
  rw [← hm]
  have hb : |stokesStressPairing M D v| ≤ ‖stressEnergy M D 0‖ *
      stokesVelocityGradientNorm (v : StokesVelocity Ω) := by
    simpa only [WithLp.prod_inner_apply, stressEnergy, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.inner_apply, PiLp.toLp_apply, inner_zero_right, add_zero, testStress,
      stokesStressPairing] using h
  exact hb.trans (mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _))

set_option maxHeartbeats 2400000 in
-- Normalize the velocity and pressure subtype coercions before subtracting the forms.
private theorem momentum_error (X : Submodule ℝ (StokesVelocity Ω))
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (S : StokesBrokenStress M)
    (hS : stokesEquilibratedStress M X ℓ S)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hMom : ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v)
    (v : X) :
    stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
      stokesStressPairing M (fun i k j => S i k j - stokesDiscreteBrokenStress M w ph i k j) v := by
  simp only [stokesStressPairing, inner_sub_left, Finset.sum_sub_distrib]
  change _ = stokesStressPairing M S v - stokesStressPairing M (stokesDiscreteBrokenStress M w ph) v
  rw [hS v, discreteStress_pairing, map_sub, sub_apply, map_sub, sub_apply, ← hMom v]
  ring

set_option maxHeartbeats 4000000 in
-- Compare the mixed residual with the inner product in a dependent product of cell spaces.
/-- The equilibrated stress estimator bounds the full weak mixed residual
with coefficient one in the physical gradient-pressure test energy. -/
theorem stokesEquilibrated_residual_bound (X : Submodule ℝ (StokesVelocity Ω))
    (Q : Submodule ℝ (StokesPressure Ω)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (S : StokesBrokenStress M) (hS : stokesEquilibratedStress M X ℓ S)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hMom : ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v)
    (hDiv : stokesDivergence Ω u = 0)
    (he : u - w ∈ X) (hp : p - ph ∈ Q) (z : StokesDiscretePair Ω X Q) :
    |stokesDiscreteMixedForm Ω X Q (WithLp.toLp 1 (⟨u - w, he⟩, ⟨p - ph, hp⟩)) z| ≤
      stokesEquilibratedIndicator M S w ph * stokesMixedGradientEnergy z := by
  let D : StokesBrokenStress M := fun i k j => S i k j - stokesDiscreteBrokenStress M w ph i k j
  have hpress : -stokesPressureForm Ω z.snd (u - w) =
      ⟪stokesDivergence Ω w, (z.snd : StokesPressure Ω)⟫_ℝ := by
    change -⟪(z.snd : StokesPressure Ω), stokesDivergence Ω (u - w)⟫_ℝ = _
    rw [map_sub, hDiv, zero_sub, inner_neg_right, neg_neg, real_inner_comm]
  rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
  change |stokesVelocityForm Ω (u - w) z.fst - stokesPressureForm Ω z.snd (u - w) -
    stokesPressureForm Ω (p - ph) z.fst| ≤ _
  rw [sub_right_comm, sub_eq_add_neg, hpress, momentum_error M X ℓ S hS u w p ph hMom]
  change |stokesStressPairing M D z.fst +
    ⟪stokesDivergence Ω w, (z.snd : StokesPressure Ω)⟫_ℝ| ≤ _
  have h := abs_real_inner_le_norm (stressEnergy M D (stokesDivergence Ω w))
    (stressEnergy M (testStress M z.fst) z.snd)
  rw [stressEnergy_norm, stressEnergy_norm, testStress_sq] at h
  simpa only [stokesEquilibratedIndicator, stokesMixedGradientEnergy, Submodule.norm_coe,
    WithLp.prod_inner_apply,
    stressEnergy, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.inner_apply, PiLp.toLp_apply,
    testStress, stokesStressPairing, D] using h

set_option maxHeartbeats 3000000 in
-- The mixed energy uses a dependent subtype of positive-energy tests.
/-- **Remark 3.20** of [elman2014finite], the guaranteed upper bound in the
physical gradient-pressure error energy. The positive continuous stability
lower bound $\gamma$ is the only factor relating the residual to the error. -/
theorem remark_3_20 (X : Submodule ℝ (StokesVelocity Ω))
    (Q : Submodule ℝ (StokesPressure Ω)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (S : StokesBrokenStress M) (hS : stokesEquilibratedStress M X ℓ S)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hMom : ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v)
    (hDiv : stokesDivergence Ω u = 0)
    (he : u - w ∈ X) (hp : p - ph ∈ Q)
    {γ : ℝ} (hγ : 0 < γ) (hstab : stokesGradientBStability Ω X Q γ) :
    Real.sqrt (stokesVelocityGradientNorm (u - w) ^ 2 + ‖p - ph‖ ^ 2) ≤
      stokesEquilibratedIndicator M S w ph / γ := by
  let y : StokesDiscretePair Ω X Q := WithLp.toLp 1 (⟨u - w, he⟩, ⟨p - ph, hp⟩)
  let E := stokesMixedGradientEnergy (Ω := Ω) (X := X) (Q := Q)
  change E y ≤ stokesEquilibratedIndicator M S w ph / γ
  by_cases hy : E y = 0
  · rw [hy]
    exact div_nonneg (Real.sqrt_nonneg _) hγ.le
  · let : Nonempty {z : StokesDiscretePair Ω X Q // 0 < E z} :=
      ⟨⟨y, lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)⟩⟩
    apply (le_div_iff₀' hγ).2
    exact (hstab y).trans (ciSup_le fun z =>
      (div_le_iff₀ z.2).2 ((le_abs_self _).trans
        (stokesEquilibrated_residual_bound M X Q ℓ S hS u w p ph hMom hDiv he hp z.1)))



/-- A positive indicator and a strictly smaller stability lower bound yield
a strict error upper bound. The non-strict estimate also covers zero residual. -/
theorem remark_3_20_strict (X : Submodule ℝ (StokesVelocity Ω))
    (Q : Submodule ℝ (StokesPressure Ω)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (S : StokesBrokenStress M) (hS : stokesEquilibratedStress M X ℓ S)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hMom : ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v)
    (hDiv : stokesDivergence Ω u = 0) (he : u - w ∈ X) (hp : p - ph ∈ Q)
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hstab : stokesGradientBStability Ω X Q γ)
    (hη : 0 < stokesEquilibratedIndicator M S w ph) :
    Real.sqrt (stokesVelocityGradientNorm (u - w) ^ 2 + ‖p - ph‖ ^ 2) <
      stokesEquilibratedIndicator M S w ph / δ :=
  (remark_3_20 M X Q ℓ S hS u w p ph hMom hDiv he hp (hδ.trans hδγ) hstab).trans_lt
    (div_lt_div_of_pos_left hη hδ hδγ)

set_option maxHeartbeats 4500000 in
-- The two pressure representatives and the full physical trace determine different subtypes.
/-- The enclosed estimate with the pressure error measured modulo constants.
The exact velocity has zero total boundary flux, as needed to recover full
weak incompressibility from the mean-zero pressure tests. -/
theorem remark_3_20_enclosed_quotient
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] {B : BoundaryData Ω} (T : B.TraceFamily)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (S : StokesBrokenStress M)
    (hS : stokesEquilibratedStress M (stokesBoundaryTrace Ω T Set.univ).ker ℓ S)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hMom : ∀ v : (stokesBoundaryTrace Ω T Set.univ).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v)
    (hCont : ∀ q : stokesMeanZeroPressure Ω, stokesPressureForm Ω q u = 0)
    (hFlux : (∫ x in (Ω : Set V), stokesDivergence Ω u x) = 0)
    (hTrace : stokesBoundaryTrace Ω T Set.univ u = stokesBoundaryTrace Ω T Set.univ w)
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : stokesGradientBStability Ω (stokesBoundaryTrace Ω T Set.univ).ker
      (stokesMeanZeroPressure Ω) γ) :
    Real.sqrt (stokesVelocityGradientNorm (u - w) ^ 2 +
      ‖stokesPressureMeanZeroProjection Ω (p - ph)‖ ^ 2) ≤
        stokesEquilibratedIndicator M S w ph / γ := by
  let X := (stokesBoundaryTrace Ω T Set.univ).ker
  let r := stokesPressureMeanZeroProjection Ω (p - ph)
  have hDiv : stokesDivergence Ω u = 0 := by
    have hi : ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 :=
      ((stokesMeanZero_divergenceTesting_iff Ω hFlux).mp hCont) (stokesDivergence Ω u)
    exact inner_self_eq_zero.mp hi
  have he : u - w ∈ X := by
    change stokesBoundaryTrace Ω T Set.univ (u - w) = 0
    rw [map_sub, sub_eq_zero, hTrace]
  have hpressure : ph + r - ph = r := by abel
  have hMom' (v : X) :
      stokesVelocityForm Ω u v - stokesPressureForm Ω (ph + r) v = ℓ v := by
    have hr : stokesPressureForm Ω r v = stokesPressureForm Ω (p - ph) v :=
      stokesPressureForm_meanZeroProjection_eq Ω (p - ph)
        (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
    rw [map_add, add_apply, hr, map_sub, sub_apply]
    linarith only [hMom v]
  have hp : ph + r - ph ∈ stokesMeanZeroPressure Ω := by
    rw [hpressure]
    exact stokesPressureMeanZeroProjection_mem Ω (p - ph)
  simpa only [hpressure] using remark_3_20 M X (stokesMeanZeroPressure Ω) ℓ S hS u w
    (ph + r) ph hMom' hDiv he hp hγ hstab

end

end ElmanSilvesterWathen.Chapter03
