/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.MixedPCD

/-!
# Elman, Silvester and Wathen, Chapter 9: The conforming pressure-gradient boundary matrix

The gradient and negative divergence blocks of the Stokes discretization differ by the pressure and
normal-velocity pairing on the velocity natural boundary. The pressure is conforming in $H^1$, so
the auxiliary pressure trace condition used in mixed PCD annihilates this boundary term. A vanishing
normal velocity trace also annihilates it. This material accompanies Chapter 9 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω}

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "V" => StokesVelocity Ω
local notation "L₂Ω" => StokesPressure Ω
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "val" => fnL ℝ basis 1 2 Ω volume
local notation "∂[" i "]" => weakDerivL ℝ basis 1 2 Ω volume (MultiIndexLE.single i)

variable (Ω) in
/-- The $L^2(\Omega)$ pairing of the weak pressure gradient and a velocity test. -/
noncomputable def pressureGradientForm :
    H →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i : Fin d, (innerSL ℝ : L₂Ω →L[ℝ] L₂Ω →L[ℝ] ℝ).bilinearComp
    ∂[i] ((val).comp (PiLp.proj 2 (fun _ : Fin d => H) i))

/-- In coordinates the pressure gradient pairs each weak derivative with the
corresponding velocity component. -/
theorem pressureGradientForm_apply (p : H) (v : V) :
    pressureGradientForm Ω p v =
      ∑ i, ⟪weakDeriv p (MultiIndexLE.single i), val (v i)⟫_ℝ := by
  simp [pressureGradientForm, weakDerivL_apply]

variable (Ω) in
/-- The Stokes divergence pairing restricted to conforming $H^1$ pressures. -/
noncomputable def conformingPressureDivergenceForm :
    H →L[ℝ] V →L[ℝ] ℝ := (stokesPressureForm Ω).comp val

/-- The conforming divergence form uses the same $L^2$ pressure pairing as Stokes. -/
theorem conformingPressureDivergenceForm_apply (p : H) (v : V) :
    conformingPressureDivergenceForm Ω p v = stokesPressureForm Ω (val p) v := rfl

/-- The normal component of the velocity trace on a portion of the physical
boundary, in $L^2(\sigma\vert_\Gamma)$. -/
noncomputable def pressureGradientNormalTrace (T : B.TraceFamily) (Γ : Set (FlowSpace d)) :
    V →L[ℝ] Lp ℝ 2 (B.σ.restrict Γ) :=
  (Lp.monoMeasureL Measure.restrict_le_self).comp
    (∑ i : Fin d, ((B.mulNormalL 2 i).comp (T.traceL 2 ENNReal.ofNat_ne_top)).comp
      (PiLp.proj 2 (fun _ : Fin d => H) i))

/-- The normal trace is the sum of the scalar velocity traces times the components
of the physical outward normal. -/
theorem pressureGradientNormalTrace_ae_eq (T : B.TraceFamily) (Γ : Set (FlowSpace d))
    (v : V) : (pressureGradientNormalTrace T Γ v : FlowSpace d → ℝ) =ᵐ[B.σ.restrict Γ]
      fun x => ∑ i, B.ν x i * (T.traceL 2 ENNReal.ofNat_ne_top (v i)) x := by
  simp only [pressureGradientNormalTrace, ContinuousLinearMap.comp_apply,
    sum_apply, PiLp.proj_apply]
  refine (Lp.coeFn_monoMeasureL Measure.restrict_le_self _).trans (ae_mono
    (Measure.restrict_le_self (s := Γ)) ?_)
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.2 (fun i => B.coeFn_mulNormalL 2 i
    (T.traceL 2 ENNReal.ofNat_ne_top (v i)))] with x hx
  simp only [Finset.sum_apply, hx]

/-- Homogeneous component traces on a boundary portion imply zero normal trace there. -/
theorem pressureGradientNormalTrace_eq_zero_of_components (T : B.TraceFamily)
    (Γ : Set (FlowSpace d)) (v : V)
    (hv : ∀ i, Chapter01.poissonBoundaryTrace T Γ (v i) = 0) :
    pressureGradientNormalTrace T Γ v = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have ht (i : Fin d) := (Chapter01.poissonBoundaryTrace_ae_eq T Γ (v i)).symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp (hv i))
  filter_upwards [pressureGradientNormalTrace_ae_eq T Γ v, ae_all_iff.2 ht] with x hx hzero
  simp [hx, hzero]

/-- The physical pressure and normal-velocity trace pairing on $\Gamma$. -/
noncomputable def pressureGradientBoundaryForm (T : B.TraceFamily) (Γ : Set (FlowSpace d)) :
    H →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (Chapter01.poissonBoundaryTrace T Γ)
    (pressureGradientNormalTrace T Γ)

/-- The boundary correction is an integral against the physical surface measure. -/
theorem pressureGradientBoundaryForm_apply (T : B.TraceFamily) (Γ : Set (FlowSpace d))
    (p : H) (v : V) : pressureGradientBoundaryForm T Γ p v =
      ∫ x in Γ, (T.traceL 2 ENNReal.ofNat_ne_top p) x *
        (∑ i, B.ν x i * (T.traceL 2 ENNReal.ofNat_ne_top (v i)) x) ∂B.σ := by
  change ⟪Chapter01.poissonBoundaryTrace T Γ p, pressureGradientNormalTrace T Γ v⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Chapter01.poissonBoundaryTrace_ae_eq T Γ p).mul
    (pressureGradientNormalTrace_ae_eq T Γ v))

private theorem pressureGradient_green_full (T : B.TraceFamily) (p : H) (v : V) :
    pressureGradientForm Ω p v + conformingPressureDivergenceForm Ω p v =
      pressureGradientBoundaryForm T univ p v := by
  have hdiv : conformingPressureDivergenceForm Ω p v =
      ∑ i, ⟪val p, weakDeriv (v i) (MultiIndexLE.single i)⟫_ℝ := by
    change ⟪val p, stokesDivergence Ω v⟫_ℝ = _
    rw [stokesDivergence_apply, inner_sum]
  rw [pressureGradientForm_apply, hdiv, ← Finset.sum_add_distrib,
    pressureGradientBoundaryForm_apply, setIntegral_univ]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L2.inner_eq_integral_mul, fnL_apply]
    exact (T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top p (v i) i).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))
  · intro i _
    have hi := (Lp.memLp (T.traceL 2 ENNReal.ofNat_ne_top p)).integrable_mul
      (B.memLp_ν_apply_mul (Lp.memLp (T.traceL 2 ENNReal.ofNat_ne_top (v i))) i)
    exact hi

/-- Green's formula for the gradient form and the Stokes divergence pairing.
Only the velocity natural boundary contributes when the normal trace vanishes
on the complementary, velocity essential boundary. -/
theorem pressureGradientForm_green (T : B.TraceFamily) {ΓN : Set (FlowSpace d)}
    (hΓN : MeasurableSet ΓN) (p : H) (v : V)
    (hD : pressureGradientNormalTrace T ΓNᶜ v = 0) :
    pressureGradientForm Ω p v =
      -conformingPressureDivergenceForm Ω p v + pressureGradientBoundaryForm T ΓN p v := by
  have hz : pressureGradientBoundaryForm T ΓNᶜ p v = 0 := by
    change ⟪Chapter01.poissonBoundaryTrace T ΓNᶜ p, pressureGradientNormalTrace T ΓNᶜ v⟫_ℝ = _
    rw [hD, inner_zero_right]
  have hsplit : pressureGradientBoundaryForm T univ p v =
      pressureGradientBoundaryForm T ΓN p v + pressureGradientBoundaryForm T ΓNᶜ p v := by
    simp only [pressureGradientBoundaryForm_apply, setIntegral_univ]
    refine (integral_add_compl hΓN ?_).symm
    have hLp : MemLp (fun x => ∑ i, B.ν x i *
        (T.traceL 2 ENNReal.ofNat_ne_top (v i)) x) 2 B.σ := by
      simpa only [Measure.restrict_univ] using
        MemLp.ae_eq (pressureGradientNormalTrace_ae_eq T univ v)
          (Lp.memLp (pressureGradientNormalTrace T univ v))
    exact (Lp.memLp (T.traceL 2 ENNReal.ofNat_ne_top p)).integrable_mul hLp
  have h := pressureGradient_green_full T p v
  rw [hsplit, hz, add_zero] at h
  linarith

variable {ι κ : Type*}

/-- The discrete pressure gradient with velocity test rows and conforming pressure columns. -/
noncomputable def pressureGradientMatrix (φ : ι → V) (ψ : κ → H) : Matrix ι κ ℝ :=
  fun i j => pressureGradientForm Ω (ψ j) (φ i)

/-- The negative-divergence matrix $B$ on the conforming pressure family. -/
noncomputable def pressureGradientDivergenceMatrix (φ : ι → V) (ψ : κ → H) : Matrix κ ι ℝ :=
  fun j i => -conformingPressureDivergenceForm Ω (ψ j) (φ i)

/-- The matrix $R$ of (9.32) of [elman2014finite], formed from the pressure
and outward normal-velocity traces on the velocity natural boundary. -/
noncomputable def pressureGradientBoundaryCorrectionMatrix (T : B.TraceFamily)
    (ΓN : Set (FlowSpace d)) (φ : ι → V) (ψ : κ → H) : Matrix ι κ ℝ :=
  fun i j => pressureGradientBoundaryForm T ΓN (ψ j) (φ i)

/-- The pressure-gradient matrix in its integration-by-parts representation.
The boundary correction adds the natural-boundary pressure and normal-test pairing. -/
noncomputable def pressureGradientBoundaryMatrix (T : B.TraceFamily) (ΓN : Set (FlowSpace d))
    (φ : ι → V) (ψ : κ → H) : Matrix ι κ ℝ :=
  (pressureGradientDivergenceMatrix φ ψ)ᵀ + pressureGradientBoundaryCorrectionMatrix T ΓN φ ψ

/-- **Equation (9.32)** of [elman2014finite]. In conforming discrete bases,
$G=B^T+R$ by Green's formula. -/
theorem pressureGradientMatrix_eq_transpose_add_boundary (T : B.TraceFamily)
    {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN) (φ : ι → V) (ψ : κ → H)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0) :
    pressureGradientMatrix φ ψ = (pressureGradientDivergenceMatrix φ ψ)ᵀ +
      pressureGradientBoundaryCorrectionMatrix T ΓN φ ψ := by
  ext i j
  exact pressureGradientForm_green T hΓN (ψ j) (φ i) (hD i)

/-- Under the velocity essential condition, the boundary representation and
the weak-gradient assembly give the same matrix. -/
theorem pressureGradientMatrix_eq_boundaryMatrix (T : B.TraceFamily) {ΓN : Set (FlowSpace d)}
    (hΓN : MeasurableSet ΓN) (φ : ι → V) (ψ : κ → H)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0) :
    pressureGradientMatrix φ ψ = pressureGradientBoundaryMatrix T ΓN φ ψ :=
  pressureGradientMatrix_eq_transpose_add_boundary T hΓN φ ψ hD

/-- Testing the weak gradient of the pressure expansion gives the action of $G$. -/
theorem pressureGradientMatrix_mulVec [Fintype κ] (φ : ι → V) (ψ : κ → H) (P : κ → ℝ)
    (i : ι) : (pressureGradientMatrix φ ψ *ᵥ P) i =
      pressureGradientForm Ω (∑ j, P j • ψ j) (φ i) := by
  simp only [pressureGradientMatrix, mulVec, dotProduct, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The action of $R$ pairs the pressure expansion with the actual normal trace. -/
theorem pressureGradientBoundaryCorrectionMatrix_mulVec [Fintype κ] (T : B.TraceFamily)
    (ΓN : Set (FlowSpace d)) (φ : ι → V) (ψ : κ → H) (P : κ → ℝ) (i : ι) :
    (pressureGradientBoundaryCorrectionMatrix T ΓN φ ψ *ᵥ P) i =
      pressureGradientBoundaryForm T ΓN (∑ j, P j • ψ j) (φ i) := by
  simp only [pressureGradientBoundaryCorrectionMatrix, mulVec, dotProduct, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- On a pressure expansion with zero natural-boundary trace, $G$ and $B^T$
have the same action. -/
theorem pressureGradientMatrix_mulVec_eq_transpose_of_pressureTrace [Fintype κ]
    (T : B.TraceFamily) {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN)
    (φ : ι → V) (ψ : κ → H) (P : κ → ℝ)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0)
    (hp : ∑ j, P j • ψ j ∈ pcdPressureTestSpace T ΓN) :
    pressureGradientMatrix φ ψ *ᵥ P = (pressureGradientDivergenceMatrix φ ψ)ᵀ *ᵥ P := by
  rw [pressureGradientMatrix_eq_transpose_add_boundary T hΓN φ ψ hD, add_mulVec]
  apply add_eq_left.mpr
  ext i
  rw [pressureGradientBoundaryCorrectionMatrix_mulVec]
  change ⟪Chapter01.poissonBoundaryTrace T ΓN (∑ j, P j • ψ j),
    pressureGradientNormalTrace T ΓN (φ i)⟫_ℝ = 0
  rw [(mem_pcdPressureTestSpace T ΓN _).mp hp, inner_zero_left]

/-- If every pressure basis function has zero trace on the velocity natural
boundary, the entire pressure-gradient matrix equals $B^T$. -/
theorem pressureGradientMatrix_eq_transpose_of_pressureTrace
    (T : B.TraceFamily) {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN)
    (φ : ι → V) (ψ : κ → H)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0)
    (hp : ∀ j, ψ j ∈ pcdPressureTestSpace T ΓN) :
    pressureGradientMatrix φ ψ = (pressureGradientDivergenceMatrix φ ψ)ᵀ := by
  rw [pressureGradientMatrix_eq_transpose_add_boundary T hΓN φ ψ hD]
  apply add_eq_left.mpr
  ext i j
  change ⟪Chapter01.poissonBoundaryTrace T ΓN (ψ j),
    pressureGradientNormalTrace T ΓN (φ i)⟫_ℝ = 0
  rw [(mem_pcdPressureTestSpace T ΓN _).mp (hp j), inner_zero_left]

/-- A velocity test with zero normal trace on the natural boundary gives the
same row of $G$ and $B^T$, for every conforming pressure. -/
theorem pressureGradientMatrix_row_eq_transpose_of_normalTrace
    (T : B.TraceFamily) {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN)
    (φ : ι → V) (ψ : κ → H) (i : ι)
    (hD : pressureGradientNormalTrace T ΓNᶜ (φ i) = 0)
    (hN : pressureGradientNormalTrace T ΓN (φ i) = 0) :
    pressureGradientMatrix φ ψ i = (pressureGradientDivergenceMatrix φ ψ)ᵀ i := by
  funext j
  have hz : pressureGradientBoundaryForm T ΓN (ψ j) (φ i) = 0 := by
    change ⟪Chapter01.poissonBoundaryTrace T ΓN (ψ j),
      pressureGradientNormalTrace T ΓN (φ i)⟫_ℝ = 0
    rw [hN, inner_zero_right]
  exact (pressureGradientForm_green T hΓN (ψ j) (φ i) hD).trans (by rw [hz, add_zero]; rfl)

/-- **Equation (9.33)** of [elman2014finite]. The gradient form occupies the
upper right block, with the usual viscous and negative divergence blocks. -/
noncomputable def pressureGradientStokesMatrix (φ : ι → V) (ψ : κ → H) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks (Matrix.of fun i j => stokesVelocityForm Ω (φ j) (φ i)) (pressureGradientMatrix φ ψ)
    (pressureGradientDivergenceMatrix φ ψ) 0

private theorem pressureGradient_blockRows [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (U f : ι → ℝ) (P g : κ → ℝ) :
    fromBlocks A G D 0 *ᵥ Sum.elim U P = Sum.elim f g ↔
      (∀ i, (A *ᵥ U + G *ᵥ P) i = f i) ∧ ∀ j, (D *ᵥ U) j = g j := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    Sum.elim_eq_iff]
  exact and_congr funext_iff funext_iff

/-- The matrix in (9.33) tests the viscous and pressure-gradient momentum
terms against the velocity family and the negative divergence against the
pressure family. The right-hand sides are the coefficient loads. -/
theorem pressureGradientStokesMatrix_mulVec_iff [Fintype ι] [Fintype κ]
    (φ : ι → V) (ψ : κ → H) (U f : ι → ℝ) (P g : κ → ℝ) :
    pressureGradientStokesMatrix φ ψ *ᵥ Sum.elim U P = Sum.elim f g ↔
      (∀ i, stokesVelocityForm Ω (∑ j, U j • φ j) (φ i) +
        pressureGradientForm Ω (∑ j, P j • ψ j) (φ i) = f i) ∧
      (∀ j, -conformingPressureDivergenceForm Ω (ψ j) (∑ i, U i • φ i) = g j) := by
  have hA (i : ι) : ((Matrix.of fun i j => stokesVelocityForm Ω (φ j) (φ i)) *ᵥ U) i =
      stokesVelocityForm Ω (∑ j, U j • φ j) (φ i) := by
    simp only [mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hB (j : κ) : (pressureGradientDivergenceMatrix φ ψ *ᵥ U) j =
      -conformingPressureDivergenceForm Ω (ψ j) (∑ i, U i • φ i) := by
    simp only [pressureGradientDivergenceMatrix, mulVec, dotProduct, map_sum, map_smul,
      smul_eq_mul, ← Finset.sum_neg_distrib, neg_mul]
    exact Finset.sum_congr rfl fun _ _ => congrArg Neg.neg (mul_comm _ _)
  rw [pressureGradientStokesMatrix, pressureGradient_blockRows]
  simp only [Pi.add_apply, hA, pressureGradientMatrix_mulVec, hB]

/-- For the same coefficient loads, the gradient and divergence saddle
matrices agree exactly when the boundary correction matrix vanishes. -/
theorem pressureGradientStokesMatrix_eq_iff (T : B.TraceFamily) {ΓN : Set (FlowSpace d)}
    (hΓN : MeasurableSet ΓN) (φ : ι → V) (ψ : κ → H)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0) :
    pressureGradientStokesMatrix φ ψ =
      fromBlocks (Matrix.of fun i j => stokesVelocityForm Ω (φ j) (φ i))
        (pressureGradientDivergenceMatrix φ ψ)ᵀ (pressureGradientDivergenceMatrix φ ψ) 0 ↔
      pressureGradientBoundaryCorrectionMatrix T ΓN φ ψ = 0 := by
  simp [pressureGradientStokesMatrix, fromBlocks_inj,
    pressureGradientMatrix_eq_transpose_add_boundary T hΓN φ ψ hD]

end ElmanSilvesterWathen.Chapter09
