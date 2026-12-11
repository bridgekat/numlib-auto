/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Elman, Silvester and Wathen, Chapter 9: Discrete divergence and grad–div augmentation

Problem 9.4 of [elman2014finite] gives the pressure and velocity Riesz systems. The exact pressure
mass yields the weak grad–div form on the projected divergences. An arbitrary positive pressure
weighting gives a positive weighted form. For resolved divergence and homogeneous velocity tests,
the strong form of the exact mass augmentation uses the negative gradient of divergence.
-/

open Matrix Module TopologicalSpace MeasureTheory SobolevMultiIndex
open scoped Matrix InnerProductSpace

namespace ElmanSilvesterWathen.Chapter09

open Chapter03

section DiscreteForms

variable {d : ℕ} (Ω : Opens (FlowSpace d))
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
variable {V : Submodule ℝ (StokesVelocity Ω)}
variable {P : Submodule ℝ (StokesPressure Ω)}

private theorem coe_basis_expansion {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} (φ : Basis ι ℝ W) (x : ι → ℝ) :
    (φ.equivFun.symm x : E) = ∑ i, x i • (φ i : E) := by
  change W.subtype (φ.equivFun.symm x) = _
  rw [φ.equivFun_symm_apply, map_sum]
  simp

omit [Fintype n] [DecidableEq m] in
private theorem stokesPressureMass_pairing (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (x y : m → ℝ) :
    y ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ x) =
      ⟪(ψ.equivFun.symm x : StokesPressure Ω), (ψ.equivFun.symm y : StokesPressure Ω)⟫_ℝ := by
  have hQ : (stokesMatrixForms Ω φ ψ 0).pressureMass =
      SesqForm.gramMatrix (innerSL ℝ :
      SesqForm ℝ (StokesPressure Ω)) (fun i => (ψ i : StokesPressure Ω)) := by
    ext i j
    exact real_inner_comm (ψ j : StokesPressure Ω) (ψ i : StokesPressure Ω)
  rw [hQ, SesqForm.dotProduct_gramMatrix_mulVec_real,
    coe_basis_expansion ψ x, coe_basis_expansion ψ y]
  rfl

omit [DecidableEq m] in
/-- **Problem 9.4** of [elman2014finite]. In the pressure basis the negative
divergence projection is the solution of $Q p=B u$. -/
theorem discreteNegativeDivergence_riesz_basis (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (x : n → ℝ) (p : m → ℝ) :
    let S := stokesMatrixForms Ω φ ψ 0
    (∀ q : m → ℝ,
      ⟪(ψ.equivFun.symm p : StokesPressure Ω), (ψ.equivFun.symm q : StokesPressure Ω)⟫_ℝ =
        -stokesPressureForm Ω (ψ.equivFun.symm q) (φ.equivFun.symm x)) ↔
      S.pressureMass *ᵥ p = S.divergence *ᵥ x := by
  classical
  intro S
  simp_rw [← stokesPressureMass_pairing Ω φ ψ p, ← stokesMatrixForms_divergence_pairing Ω φ ψ 0]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    simpa using hi
  · intro h q
    rw [h]

set_option maxHeartbeats 400000 in
-- Matching the velocity Gram matrix with the mass form unfolds both matrix definitions.
omit [DecidableEq m] in
/-- **Problem 9.4** of [elman2014finite]. The Riesz gradient in the velocity
basis is determined by the velocity mass matrix and $B^T$. The mass here
acts on velocity degrees of freedom. -/
theorem discreteGradient_riesz_basis (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (p : m → ℝ) (z : n → ℝ) :
    let S := stokesMatrixForms Ω φ ψ 0
    (∀ x : n → ℝ, Chapter10.unsteadyVelocityMassForm Ω (φ.equivFun.symm z) (φ.equivFun.symm x) =
        -stokesPressureForm Ω (ψ.equivFun.symm p) (φ.equivFun.symm x)) ↔
      Chapter10.unsteadyVelocityMass Ω φ *ᵥ z = S.divergenceᵀ *ᵥ p := by
  classical
  intro S
  have hp (x : n → ℝ) : x ⬝ᵥ (Chapter10.unsteadyVelocityMass Ω φ *ᵥ z) =
      Chapter10.unsteadyVelocityMassForm Ω (φ.equivFun.symm z) (φ.equivFun.symm x) := by
    change x ⬝ᵥ (SesqForm.gramMatrix (Chapter10.unsteadyVelocityMassForm Ω)
      (fun i => (φ i : StokesVelocity Ω)) *ᵥ z) = _
    rw [SesqForm.dotProduct_gramMatrix_mulVec_real, coe_basis_expansion φ z,
      coe_basis_expansion φ x]
  have ht (x : n → ℝ) : p ⬝ᵥ (S.divergence *ᵥ x) = x ⬝ᵥ (S.divergenceᵀ *ᵥ p) :=
    (dotProduct_transpose_mulVec S.divergence x p).symm
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    rw [← hp, ← stokesMatrixForms_divergence_pairing Ω φ ψ 0 (Pi.single i 1) p] at hi
    change Pi.single i 1 ⬝ᵥ (Chapter10.unsteadyVelocityMass Ω φ *ᵥ z) =
      p ⬝ᵥ (S.divergence *ᵥ Pi.single i 1) at hi
    rw [ht] at hi
    simpa using hi
  · intro h x
    rw [← hp, ← stokesMatrixForms_divergence_pairing Ω φ ψ 0, ht, h]

omit [DecidableEq m] in
/-- The velocity coefficient matrix for the discrete gradient is $Q_v^{-1}B^T$,
where $Q_v$ is the positive definite velocity mass matrix. -/
theorem discreteGradient_coefficients [DecidableEq n] (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (p : m → ℝ) (z : n → ℝ) :
    let S := stokesMatrixForms Ω φ ψ 0
    (∀ x : n → ℝ, Chapter10.unsteadyVelocityMassForm Ω (φ.equivFun.symm z) (φ.equivFun.symm x) =
        -stokesPressureForm Ω (ψ.equivFun.symm p) (φ.equivFun.symm x)) ↔
      z = (Chapter10.unsteadyVelocityMass Ω φ)⁻¹ *ᵥ (S.divergenceᵀ *ᵥ p) := by
  intro S
  let Qv := Chapter10.unsteadyVelocityMass Ω φ
  have hQ : Qv.PosDef := Chapter10.unsteadyVelocityMass_posDef Ω φ
  apply (discreteGradient_riesz_basis Ω φ ψ p z).trans
  change Qv *ᵥ z = S.divergenceᵀ *ᵥ p ↔ z = Qv⁻¹ *ᵥ (S.divergenceᵀ *ᵥ p)
  constructor
  · intro h
    rw [← h, nonsing_inv_mulVec_mulVec hQ.isUnit]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]

/-- The pressure-space representative of the negative weak divergence. -/
noncomputable def discreteNegativeDivergence (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (x : n → ℝ) : StokesPressure Ω :=
  let S := stokesMatrixForms Ω φ ψ 0
  ψ.equivFun.symm (S.pressureMass⁻¹ *ᵥ (S.divergence *ᵥ x))

/-- The projected divergence satisfies the exact pressure-space Riesz equations. -/
theorem discreteNegativeDivergence_pairing (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (x : n → ℝ) (q : m → ℝ) :
    ⟪discreteNegativeDivergence Ω φ ψ x, (ψ.equivFun.symm q : StokesPressure Ω)⟫_ℝ =
      -stokesPressureForm Ω (ψ.equivFun.symm q) (φ.equivFun.symm x) := by
  let S := stokesMatrixForms Ω φ ψ 0
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ (0 : Matrix m m ℝ)
  have he : S.pressureMass *ᵥ (S.pressureMass⁻¹ *ᵥ (S.divergence *ᵥ x)) =
      S.divergence *ᵥ x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]
  exact ((discreteNegativeDivergence_riesz_basis Ω φ ψ x _).2 he) q

/-- If the weak divergence already lies in the pressure space, its projected
negative is the actual negative weak divergence. -/
theorem discreteNegativeDivergence_eq_neg_of_mem (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (x : n → ℝ) (h : stokesDivergence Ω (φ.equivFun.symm x) ∈ P) :
    discreteNegativeDivergence Ω φ ψ x = -stokesDivergence Ω (φ.equivFun.symm x) := by
  let u := (φ.equivFun.symm x : StokesVelocity Ω)
  let v := discreteNegativeDivergence Ω φ ψ x + stokesDivergence Ω u
  have hv : v ∈ P := P.add_mem (Subtype.property (ψ.equivFun.symm _)) h
  obtain ⟨q, hq⟩ := ψ.equivFun.symm.surjective (⟨v, hv⟩ : P)
  have hx := discreteNegativeDivergence_pairing Ω φ ψ x q
  have he : (ψ.equivFun.symm q : StokesPressure Ω) = v := congrArg Subtype.val hq
  rw [he] at hx
  have hx' : ⟪discreteNegativeDivergence Ω φ ψ x, v⟫_ℝ =
      -⟪v, stokesDivergence Ω u⟫_ℝ := hx
  have h0 : ⟪v, v⟫_ℝ = 0 := by
    rw [show v = discreteNegativeDivergence Ω φ ψ x + stokesDivergence Ω u from rfl,
      inner_add_left]
    change ⟪discreteNegativeDivergence Ω φ ψ x, v⟫_ℝ + ⟪stokesDivergence Ω u, v⟫_ℝ = 0
    rw [hx', real_inner_comm (stokesDivergence Ω u), neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp h0)

/-- The augmentation for a pressure weighting $T$ is the $T^{-1}$ pairing
of the two pressure load vectors. Positive $T$ makes this augmentation
nonnegative when the same velocity vector is used in both slots. -/
theorem augmentedNavierStokes_weightedGradDiv (B : Matrix m n ℝ) (T : Matrix m m ℝ)
    (x y : n → ℝ) :
    y ⬝ᵥ ((Bᵀ * T⁻¹ * B) *ᵥ x) = (B *ᵥ y) ⬝ᵥ (T⁻¹ *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Any positive pressure weighting and nonnegative augmentation coefficient
make the added velocity quadratic form positive semidefinite. -/
theorem augmentedNavierStokes_weightedGradDiv_nonneg (B : Matrix m n ℝ)
    {T : Matrix m m ℝ} (hT : T.PosDef) {γ : ℝ} (hγ : 0 ≤ γ) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ ((γ • (Bᵀ * T⁻¹ * B)) *ᵥ x) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, augmentedNavierStokes_weightedGradDiv]
  exact mul_nonneg hγ (by simpa only [star_trivial] using
    hT.inv.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ x))

/-- With the exact pressure mass, the augmented velocity term is the
positive weak grad–div form on the pressure-space projections. -/
theorem augmentedNavierStokes_gradDiv (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (γ : ℝ) (x y : n → ℝ) :
    let S := stokesMatrixForms Ω φ ψ 0
    let B := S.divergence
    let Q := S.pressureMass
    y ⬝ᵥ ((γ • (Bᵀ * Q⁻¹ * B)) *ᵥ x) =
      γ * ⟪discreteNegativeDivergence Ω φ ψ x, discreteNegativeDivergence Ω φ ψ y⟫_ℝ := by
  intro S B Q
  let p := Q⁻¹ *ᵥ (B *ᵥ x)
  let q := Q⁻¹ *ᵥ (B *ᵥ y)
  have hQ : Q.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ (0 : Matrix m m ℝ)
  have hsym : Qᵀ = Q := isHermitian_iff_isSymm.mp hQ.1 |>.eq
  have hqy : Q *ᵥ q = B *ᵥ y := by
    dsimp only [q]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, augmentedNavierStokes_weightedGradDiv]
  congr 1
  change (B *ᵥ y) ⬝ᵥ p = ⟪(ψ.equivFun.symm p : StokesPressure Ω),
    (ψ.equivFun.symm q : StokesPressure Ω)⟫_ℝ
  rw [← stokesPressureMass_pairing Ω φ ψ p q, ← hqy, ← hsym]
  rw [dotProduct_comm (Qᵀ *ᵥ q) p]
  exact dotProduct_transpose_mulVec Q p q

set_option maxHeartbeats 400000 in
-- The `change` steps compare pressure inner products through the subspace coercion.
/-- If the trial divergence is resolved by the pressure space, the exact
mass augmentation equals the full weak grad–div form. -/
theorem augmentedNavierStokes_gradDiv_of_mem (φ : Basis n ℝ V) (ψ : Basis m ℝ P)
    (γ : ℝ) (x y : n → ℝ) (hx : stokesDivergence Ω (φ.equivFun.symm x) ∈ P) :
    let S := stokesMatrixForms Ω φ ψ 0
    let B := S.divergence
    let Q := S.pressureMass
    y ⬝ᵥ ((γ • (Bᵀ * Q⁻¹ * B)) *ᵥ x) =
      γ * ⟪stokesDivergence Ω (φ.equivFun.symm x), stokesDivergence Ω (φ.equivFun.symm y)⟫_ℝ := by
  dsimp only
  rw [augmentedNavierStokes_gradDiv Ω φ ψ γ x y,
    discreteNegativeDivergence_eq_neg_of_mem Ω φ ψ x hx]
  congr 1
  let u := stokesDivergence Ω (φ.equivFun.symm x)
  obtain ⟨q, hq⟩ := ψ.equivFun.symm.surjective (⟨u, hx⟩ : P)
  have hu : (ψ.equivFun.symm q : StokesPressure Ω) = u := congrArg Subtype.val hq
  have hy := discreteNegativeDivergence_pairing Ω φ ψ y q
  rw [hu] at hy
  change ⟪discreteNegativeDivergence Ω φ ψ y, u⟫_ℝ =
    -⟪u, stokesDivergence Ω (φ.equivFun.symm y)⟫_ℝ at hy
  rw [inner_neg_left]
  change -⟪u, discreteNegativeDivergence Ω φ ψ y⟫_ℝ =
    ⟪u, stokesDivergence Ω (φ.equivFun.symm y)⟫_ℝ
  rw [real_inner_comm (discreteNegativeDivergence Ω φ ψ y) u, hy, neg_neg]

end DiscreteForms

section StrongGradient

variable {d : ℕ} (Ω : Opens (FlowSpace d))

/-- For a homogeneous-trace test, the strong momentum term corresponding
to the positive grad–div form is the negative gradient of the divergence.
The divergence is represented by the scalar $H^1$ function $s$. -/
theorem stokesGradDiv_eq_neg_gradient {B : BoundaryData Ω} (T : B.TraceFamily)
    (u v : StokesVelocity Ω) (s : SobolevEuclidean d 1 2 Ω)
    (hs : weakDeriv s 0 = stokesDivergence Ω u)
    (hv : stokesBoundaryTrace Ω T Set.univ v = 0) :
    ⟪stokesDivergence Ω u, stokesDivergence Ω v⟫_ℝ =
      ∑ i : Fin d, Elliptic.load Ω (-weakDeriv s (MultiIndexLE.single i)) (v i) := by
  have ht (i : Fin d) : Chapter01.poissonBoundaryTrace T Set.univ (v i) = 0 :=
    congrArg (fun z : StokesBoundaryValues (B.σ.restrict Set.univ) => z i) hv
  have hnormal : pressureGradientNormalTrace T (∅ : Set (FlowSpace d))ᶜ v = 0 := by
    rw [Set.compl_empty]
    exact pressureGradientNormalTrace_eq_zero_of_components T Set.univ v ht
  have hg := pressureGradientForm_green T (ΓN := ∅) MeasurableSet.empty s v hnormal
  rw [pressureGradientBoundaryForm_apply, setIntegral_empty, add_zero,
    pressureGradientForm_apply, conformingPressureDivergenceForm_apply] at hg
  have hi : (∑ i : Fin d, Elliptic.load Ω (weakDeriv s (MultiIndexLE.single i)) (v i)) =
      -⟪weakDeriv s 0, stokesDivergence Ω v⟫_ℝ := by
    simp only [Elliptic.load_apply_inner]
    exact hg
  simp only [Elliptic.load_apply_inner, inner_neg_left] at hi ⊢
  rw [Finset.sum_neg_distrib, ← hs]
  simpa only [neg_neg] using (congrArg Neg.neg hi).symm

/-- The exact pressure mass augmentation acts as the strong momentum term
$-\gamma\nabla(\nabla\cdot u)$ when the trial divergence is resolved and the
test velocity has homogeneous trace. -/
theorem augmentedNavierStokes_gradDiv_eq_neg_gradient
    {B : BoundaryData Ω} (T : B.TraceFamily)
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {V : Submodule ℝ (StokesVelocity Ω)} {P : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ V) (ψ : Basis m ℝ P) (γ : ℝ) (x y : n → ℝ)
    (s : SobolevEuclidean d 1 2 Ω)
    (hs : weakDeriv s 0 = stokesDivergence Ω (φ.equivFun.symm x))
    (hx : stokesDivergence Ω (φ.equivFun.symm x) ∈ P)
    (hy : stokesBoundaryTrace Ω T Set.univ (φ.equivFun.symm y) = 0) :
    let S := stokesMatrixForms Ω φ ψ 0
    let D := S.divergence
    let Q := S.pressureMass
    let v : StokesVelocity Ω := φ.equivFun.symm y
    y ⬝ᵥ ((γ • (Dᵀ * Q⁻¹ * D)) *ᵥ x) =
      γ * (∑ i : Fin d, Elliptic.load Ω (-weakDeriv s (MultiIndexLE.single i)) (v i)) := by
  dsimp only
  rw [augmentedNavierStokes_gradDiv_of_mem Ω φ ψ γ x y hx]
  exact congrArg (γ * ·) (stokesGradDiv_eq_neg_gradient Ω T _ _ s hs hy)

end StrongGradient

end ElmanSilvesterWathen.Chapter09
