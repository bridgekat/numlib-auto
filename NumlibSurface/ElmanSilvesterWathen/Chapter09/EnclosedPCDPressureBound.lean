/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Mass norm of the enclosed pressure transport in PCD

On a conforming pressure space with a volume Poincaré inequality, the
Neumann stiffness inverse applied to the weak pressure operator of
§9.2 of [elman2014finite] is bounded in the physical pressure mass norm. The inverse transport
bound at positive viscosity uses accretivity of the pressure solve and
the conservative convection estimate in the mixed mass and stiffness norms.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Matrix MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

universe u

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 800 in
set_option maxHeartbeats 1500000 in
-- The two presentations unfold the same volume restriction and Sobolev value.
/-- The pressure mass used in (9.14)–(9.18) is the volume Gram matrix
of §1.6 in the same conforming scalar basis. -/
theorem pcdPressureMass_eq_poissonMassMatrix {n : ℕ} (D : Opens (FlowSpace n)) {m : Type u}
    {Y : Submodule ℝ (SobolevEuclidean n 1 2 D)} (φ : Module.Basis m ℝ Y) :
    @pcdPressureMass n m D Y φ = @poissonMassMatrix n D m Y φ := by
  ext i j
  change Elliptic.pairing D (ContinuousLinearMap.id ℝ _) 0 0 (φ j) (φ i) =
    inner ℝ (poissonVolumeValue (φ j : SobolevEuclidean n 1 2 D))
      (poissonVolumeValue (φ i : SobolevEuclidean n 1 2 D))
  simp [Elliptic.pairing_apply, poissonVolumeValue, fnL_eq_weakDeriv_zero]

noncomputable section

variable {m : Type u} [Fintype m]

local macro "eform" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))
local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term => `(√(eform $A $x))

private theorem energy_sq {A : Matrix m m ℝ} (hA : A.PosDef) (x : m → ℝ) :
    enorm A x ^ 2 = eform A x :=
  Real.sq_sqrt (by simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x)

private theorem energy_pair_le {A : Matrix m m ℝ} (hA : A.PosDef) (x y : m → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ enorm A x * enorm A y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, energy_sq hA, energy_sq hA, pow_two]
  simpa only [star_trivial] using hA.star_dotProduct_mulVec_mul_le x y

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 800 in
set_option maxHeartbeats 1500000 in
-- The two norms are those of different physical Gram matrices.
/-- The conservative pressure convection pairs the pressure mass norm of the
trial coefficients with the stiffness norm of the test coefficients. -/
theorem enclosedPCD_pressure_convection_mixedBound
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) (φ : Module.Basis m ℝ P) (ν : ℝ) (x y : m → ℝ) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 Ω)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := pressureConvectionDiffusionMatrix Ω ν W.toLp ψ
    |x ⬝ᵥ ((F - ν • A) *ᵥ y)| ≤ ‖W.toLp‖ * enorm A x * enorm Q y := by
  intro ψ Q A F
  have hQ : enorm Q y = ‖poissonVolumeValue (∑ i, y i • ψ i)‖ := by
    rw [show Q = poissonMassMatrix φ from pcdPressureMass_eq_poissonMassMatrix Ω φ,
      poissonMassMatrix_quadratic, Real.sqrt_sq (norm_nonneg _)]
  have hA : enorm A x = gradNorm (∑ i, x i • ψ i) := by
    rw [show A = poissonStiffness φ from rfl, poissonStiffness_quadratic,
      Real.sqrt_sq (gradNorm_nonneg _)]
  have hN : F - ν • A = (Chapter06.convectionForm Ω W.toLp).gramMatrix ψ := by
    ext i j
    change Chapter06.convectionDiffusionForm Ω ν W.toLp (ψ j) (ψ i) -
      ν * Elliptic.dirichletForm Ω (ψ j) (ψ i) = Chapter06.convectionForm Ω W.toLp (ψ j) (ψ i)
    rw [Chapter06.convectionDiffusionForm_apply]
    ring
  rw [hN, SesqForm.dotProduct_gramMatrix_mulVec_real,
    enclosedPCD_convection_skew T hd W (∑ i, y i • ψ i) (∑ i, x i • ψ i), abs_neg, hA, hQ]
  exact Chapter06.abs_convectionForm_le Ω W.toLp (∑ i, x i • ψ i) (∑ i, y i • ψ i)

private theorem pressure_basis_massNorm_poincare
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    (φ : Module.Basis m ℝ P) {C : ℝ}
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω)) (x : m → ℝ) :
    enorm (pcdPressureMass Ω φ) x ≤
      C * enorm (pressureLaplacianMatrix Ω (fun i => (φ i : SobolevEuclidean d 1 2 Ω))) x := by
  change enorm (pcdPressureMass Ω φ) x ≤ C * enorm (poissonStiffness φ) x
  rw [pcdPressureMass_eq_poissonMassMatrix, poissonMassMatrix_quadratic, poissonStiffness_quadratic,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (gradNorm_nonneg _)]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using hP (∑ i, x i • φ i)


set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 800 in
set_option maxHeartbeats 1500000 in
-- Duality with the pressure Poisson solve transfers the mixed estimate to the mass norm.
/-- The inverse pressure stiffness transfers a mixed stiffness–mass
transport estimate to a bound in the physical pressure mass norm. -/
theorem pcdPressure_advection_massBound_of_mixed_bound [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    (φ : Module.Basis m ℝ P) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω))
    (N : Matrix m m ℝ) :
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω (fun i => (φ i : SobolevEuclidean d 1 2 Ω))
    (∀ x y, |x ⬝ᵥ (N *ᵥ y)| ≤ M * enorm A x * enorm Q y) →
      ∀ x, enorm Q (A⁻¹ *ᵥ (N *ᵥ x)) ≤ (C * M) * enorm Q x := by
  intro Q A hmix x
  have hQ := pcdPressureMass_posDef φ
  have hA : A.PosDef := poissonStiffness_posDef_of_poincare φ C hP
  let y := A⁻¹ *ᵥ (N *ᵥ x)
  let z := A⁻¹ *ᵥ (Q *ᵥ y)
  have hy : A *ᵥ y = N *ᵥ x := mulVec_nonsing_inv_mulVec hA.isUnit _
  have hz : A *ᵥ z = Q *ᵥ y := mulVec_nonsing_inv_mulVec hA.isUnit _
  have hZ : enorm A z ≤ C * enorm Q y := by
    rcases (Real.sqrt_nonneg (eform A z)).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hC (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_right _ hpos
    calc
      enorm A z * enorm A z = z ⬝ᵥ (Q *ᵥ y) := by rw [← pow_two, energy_sq hA, hz]
      _ ≤ |z ⬝ᵥ (Q *ᵥ y)| := le_abs_self _
      _ ≤ enorm Q z * enorm Q y := energy_pair_le hQ _ _
      _ ≤ (C * enorm A z) * enorm Q y :=
        mul_le_mul_of_nonneg_right (pressure_basis_massNorm_poincare Ω φ hP z) (Real.sqrt_nonneg _)
      _ = _ := by ring
  change enorm Q y ≤ _
  rcases (Real.sqrt_nonneg (eform Q y)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  have hAcomm : y ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.isHermitian.isSymm.eq, dotProduct_comm]
  calc
    enorm Q y * enorm Q y = z ⬝ᵥ (N *ᵥ x) := by
      rw [← pow_two, energy_sq hQ, ← hz, hAcomm, hy]
    _ ≤ |z ⬝ᵥ (N *ᵥ x)| := le_abs_self _
    _ ≤ M * enorm A z * enorm Q x :=
      hmix z x
    _ ≤ M * (C * enorm Q y) * enorm Q x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hM)
        (Real.sqrt_nonneg _)
    _ = _ := by ring

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 800 in
set_option maxHeartbeats 1500000 in
-- The volume Gram form and the Sobolev weak derivative use the same pressure basis.
/-- **Section 9.2.2** of [elman2014finite]. Let the pressure basis belong to a
conforming subspace with $\|p\|_2\le C\|\nabla p\|_2$. For a conservative tangential
wind, the pressure transport preconditioned by the Neumann stiffness has
mass operator norm at most $C\|w\|_\infty$, independently of the basis. -/
theorem enclosedPCD_pressure_advection_massBound [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) (φ : Module.Basis m ℝ P) (ν : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω))
    (x : m → ℝ) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 Ω)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := pressureConvectionDiffusionMatrix Ω ν W.toLp ψ
    enorm Q (A⁻¹ *ᵥ ((F - ν • A) *ᵥ x)) ≤ (C * ‖W.toLp‖) * enorm Q x := by
  intro ψ Q A F
  exact pcdPressure_advection_massBound_of_mixed_bound Ω φ hC (norm_nonneg _) hP (F - ν • A)
    (enclosedPCD_pressure_convection_mixedBound Ω T hd W φ ν) x

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 800 in
set_option maxHeartbeats 1500000 in
-- Identify the pressure Gram norm with the volume norm of the basis expansion.
/-- The inverse order of the pressure matrices in (9.18) leads to the
transport factor $A_p^{-1}F_p$. Its physical mass norm is bounded below
by $ν-C\|w\|_\infty$ and above by $ν+C\|w\|_\infty$ on the gauged space. -/
theorem enclosedPCD_pressure_transport_massBounds [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) (φ : Module.Basis m ℝ P) {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω))
    (x : m → ℝ) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 Ω)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := pressureConvectionDiffusionMatrix Ω ν W.toLp ψ
    (ν - C * ‖W.toLp‖) * enorm Q x ≤ enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ∧
      enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ≤ (ν + C * ‖W.toLp‖) * enorm Q x := by
  intro ψ Q A F
  let G := (poissonVolumeValue : SobolevEuclidean d 1 2 Ω →L[ℝ] poissonL2 Ω).toLinearMap.comp
    (P.subtype.comp φ.equivFun.symm.toLinearMap)
  have hG (b : m → ℝ) : enorm Q b = ‖G b‖ := by
    have hsum : (φ.equivFun.symm b : SobolevEuclidean d 1 2 Ω) =
        ∑ i, b i • (φ i : SobolevEuclidean d 1 2 Ω) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (φ.equivFun_symm_apply b)
    change enorm Q b = ‖poissonVolumeValue (φ.equivFun.symm b : SobolevEuclidean d 1 2 Ω)‖
    rw [show Q = poissonMassMatrix φ from pcdPressureMass_eq_poissonMassMatrix Ω φ,
      poissonMassMatrix_quadratic, hsum, Real.sqrt_sq (norm_nonneg _)]
  have hA : A.PosDef := poissonStiffness_posDef_of_poincare φ C hP
  let y := A⁻¹ *ᵥ (F *ᵥ x)
  let r := A⁻¹ *ᵥ ((F - ν • A) *ᵥ x)
  have hr : r = y - ν • x := by
    dsimp only [r, y]
    rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul,
      nonsing_inv_mulVec_mulVec hA.isUnit]
  have hb : ‖G r‖ ≤ (C * ‖W.toLp‖) * ‖G x‖ := by
    rw [← hG, ← hG]
    exact enclosedPCD_pressure_advection_massBound Ω T hd W φ ν hC hP x
  have hgy : G y = ν • G x + G r := by
    rw [hr, map_sub, map_smul]
    abel
  have hgr : G r = G y - ν • G x := by rw [hr, map_sub, map_smul]
  change _ * enorm Q x ≤ enorm Q y ∧ enorm Q y ≤ _ * enorm Q x
  rw [hG x, hG y]
  constructor
  · have hrw : ν • G x = G y - G r := by rw [hgr]; abel
    have h : ‖ν • G x‖ ≤ ‖G y‖ + ‖G r‖ := hrw ▸ norm_sub_le (G y) (G r)
    rw [norm_smul, Real.norm_of_nonneg hν] at h
    rw [sub_mul]
    linarith only [h, hb]
  · rw [hgy, add_mul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hν]
      linarith only [hb])

private theorem energyNorm_sub_le {Q : Matrix m m ℝ} (hQ : Q.PosDef) (x y : m → ℝ) :
    enorm Q (x - y) ≤ enorm Q x + enorm Q y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [energy_sq hQ, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, add_sq]
  have hxy := (neg_le_abs (x ⬝ᵥ (Q *ᵥ y))).trans (energy_pair_le hQ x y)
  have hyx := (neg_le_abs (y ⬝ᵥ (Q *ᵥ x))).trans (energy_pair_le hQ y x)
  nlinarith only [energy_sq hQ x, energy_sq hQ y, hxy, hyx]

private theorem energyNorm_smul_of_nonneg (Q : Matrix m m ℝ) {a : ℝ} (ha : 0 ≤ a)
    (x : m → ℝ) : enorm Q (a • x) = a * enorm Q x := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]


set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 1700000 in
-- Testing the pressure convection–diffusion solve controls the inverse transport.
private theorem pressure_transport_inverse_massBound_of_mixed [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    (φ : Module.Basis m ℝ P) {ν C M : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω))
    (F : Matrix m m ℝ) :
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω (fun i => (φ i : SobolevEuclidean d 1 2 Ω))
    (∀ x, eform F x = ν * eform A x) →
      (∀ x y, |x ⬝ᵥ ((F - ν • A) *ᵥ y)| ≤ M * enorm A x * enorm Q y) →
      A.PosDef ∧ IsUnit F ∧ ∀ y, enorm Q ((A⁻¹ * F)⁻¹ *ᵥ y) ≤
        ((1 + C * M / ν) / ν) * enorm Q y := by
  intro Q A hFenergy hmix
  have hQ : Q.PosDef := pcdPressureMass_posDef φ
  have hA : A.PosDef := poissonStiffness_posDef_of_poincare φ C hP
  have hF : IsUnit F := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hpos : 0 < eform A v := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
    have h := hFenergy v
    rw [hvz, dotProduct_zero] at h
    exact (mul_pos hν hpos).ne' h.symm
  refine ⟨hA, hF, fun y => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
    ← mulVec_mulVec]
  let N := F - ν • A
  let z := F⁻¹ *ᵥ (N *ᵥ y)
  let x := F⁻¹ *ᵥ (A *ᵥ y)
  have hz : F *ᵥ z = N *ᵥ y := mulVec_nonsing_inv_mulVec hF _
  have hsolve : ν • x = y - z := by
    dsimp only [x, z, N]
    rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, nonsing_inv_mulVec_mulVec hF]
    abel
  have htest : enorm A z ≤ (M / ν) * enorm Q y := by
    rcases (Real.sqrt_nonneg (eform A z)).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (div_nonneg hM hν.le) (Real.sqrt_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    apply le_of_mul_le_mul_right _ hpos
    calc
      (enorm A z * ν) * enorm A z = ν * enorm A z ^ 2 := by ring
      _ = ν * eform A z := by rw [energy_sq hA z]
      _ = z ⬝ᵥ (N *ᵥ y) := (hFenergy z).symm.trans (by rw [hz])
      _ ≤ |z ⬝ᵥ (N *ᵥ y)| := le_abs_self _
      _ ≤ M * enorm A z * enorm Q y :=
        hmix z y
      _ = (M * enorm Q y) * enorm A z := by ring
  have hmass : enorm Q z ≤ (C * M / ν) * enorm Q y := by
    exact ((pressure_basis_massNorm_poincare Ω φ hP z).trans
      (mul_le_mul_of_nonneg_left htest hC)).trans_eq (by ring)
  change enorm Q x ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hν]
  calc
    enorm Q x * ν = enorm Q (ν • x) := (mul_comm _ _).trans
      (energyNorm_smul_of_nonneg Q hν.le x).symm
    _ = enorm Q (y - z) := by rw [hsolve]
    _ ≤ enorm Q y + enorm Q z := energyNorm_sub_le hQ y z
    _ ≤ enorm Q y + (C * M / ν) * enorm Q y := add_le_add (le_refl _) hmass
    _ = (1 + C * M / ν) * enorm Q y := by ring

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 1700000 in
-- The two Galerkin matrices share one conforming Sobolev pressure basis.
/-- For positive viscosity, conservative enclosed convection gives an invertible
pressure convection–diffusion matrix on a conforming pressure space with a
physical Poincaré inequality. The inverse of $A_p^{-1}F_p$ has mass norm
bounded by $(1+C_p\|w\|_\infty/ν)/ν$. -/
theorem enclosedPCD_pressure_transport_inverse_massBound [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) (φ : Module.Basis m ℝ P) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω)) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 Ω)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := pressureConvectionDiffusionMatrix Ω ν W.toLp ψ
    A.PosDef ∧ IsUnit F ∧ ∀ y, enorm Q ((A⁻¹ * F)⁻¹ *ᵥ y) ≤
      ((1 + C * ‖W.toLp‖ / ν) / ν) * enorm Q y := by
  intro ψ Q A F
  exact pressure_transport_inverse_massBound_of_mixed Ω φ hν hC (norm_nonneg _) hP F
    (enclosedPCD_oseen_energy T hd W ν ψ)
    (enclosedPCD_pressure_convection_mixedBound Ω T hd W φ ν)


set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 1700000 in
-- Use the forward mixed estimate and the accretive solve estimate in the same mass norm.
/-- A pressure discretization with diffusion energy and a mixed mass–stiffness
bound on its remaining transport has two-sided bounds in the pressure mass
norm for the PCD factor $A_p^{-1}F_p$. -/
theorem pcdPressure_transport_massBounds_of_mixed_bound [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    (φ : Module.Basis m ℝ P) {ν C M : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω))
    (F : Matrix m m ℝ) :
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω (fun i => (φ i : SobolevEuclidean d 1 2 Ω))
    (∀ x, eform F x = ν * eform A x) →
      (∀ x y, |x ⬝ᵥ ((F - ν • A) *ᵥ y)| ≤ M * enorm A x * enorm Q y) →
      A.PosDef ∧ IsUnit F ∧ ∀ x,
        (ν / (1 + C * M / ν)) * enorm Q x ≤ enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ∧
          enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ≤ (ν + C * M) * enorm Q x := by
  intro Q A hFenergy hmix
  obtain ⟨hA, hF, hInv⟩ :=
    pressure_transport_inverse_massBound_of_mixed Ω φ hν hC hM hP F hFenergy hmix
  refine ⟨hA, hF, fun x => ⟨?_, ?_⟩⟩
  · have hden : 0 < 1 + C * M / ν := by positivity
    have hTransport : IsUnit (A⁻¹ * F) := (isUnit_nonsing_inv_iff.mpr hA.isUnit).mul hF
    have h := hInv ((A⁻¹ * F) *ᵥ x)
    rw [nonsing_inv_mulVec_mulVec hTransport, div_mul_eq_mul_div, le_div_iff₀ hν] at h
    rw [← mulVec_mulVec] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm ν]
    exact h.trans_eq (mul_comm _ _)
  · let y := A⁻¹ *ᵥ (F *ᵥ x)
    let r := A⁻¹ *ᵥ ((F - ν • A) *ᵥ x)
    have hr : r = y - ν • x := by
      dsimp only [r, y]
      rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul,
        nonsing_inv_mulVec_mulVec hA.isUnit]
    have hy : y = ν • x - (-r) := by rw [hr]; abel
    have hneg : enorm Q (-r) = enorm Q r := by
      rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hb := pcdPressure_advection_massBound_of_mixed_bound Ω φ hC hM hP (F - ν • A) hmix x
    change enorm Q r ≤ _ at hb
    change enorm Q y ≤ _
    calc
      _ = enorm Q (ν • x - (-r)) := congrArg (fun v => enorm Q v) hy
      _ ≤ enorm Q (ν • x) + enorm Q (-r) := energyNorm_sub_le (pcdPressureMass_posDef φ) _ _
      _ ≤ (ν + C * M) * enorm Q x := by
        rw [energyNorm_smul_of_nonneg Q hν.le, hneg, add_mul]
        exact add_le_add (le_refl _) hb

/-- The mass norm of $A_p^{-1}F_p$ is bounded below by
$ν/(1+C_p\|w\|_\infty/ν)$ and above by $ν+C_p\|w\|_\infty$. -/
theorem enclosedPCD_pressure_transport_boundedWind_massBounds [DecidableEq m]
    {d : ℕ} (Ω : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) (φ : Module.Basis m ℝ P) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 Ω)‖ ≤
      C * gradNorm (p : SobolevEuclidean d 1 2 Ω)) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 Ω)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := pressureConvectionDiffusionMatrix Ω ν W.toLp ψ
    A.PosDef ∧ IsUnit F ∧ ∀ x,
      (ν / (1 + C * ‖W.toLp‖ / ν)) * enorm Q x ≤ enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ∧
        enorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ≤ (ν + C * ‖W.toLp‖) * enorm Q x := by
  intro ψ Q A F
  exact pcdPressure_transport_massBounds_of_mixed_bound Ω φ hν hC (norm_nonneg _) hP F
    (enclosedPCD_oseen_energy T hd W ν ψ)
    (enclosedPCD_pressure_convection_mixedBound Ω T hd W φ ν)

end

end ElmanSilvesterWathen.Chapter09
