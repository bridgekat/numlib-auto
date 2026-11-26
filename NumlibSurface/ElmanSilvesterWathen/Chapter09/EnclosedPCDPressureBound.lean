/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Mass norm of the enclosed pressure transport in PCD

On a conforming pressure space with a volume Poincaré inequality, the
Neumann inverse followed by the weak pressure transport of §9.2 of
[elman2014finite] is bounded in the physical pressure mass norm.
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
  let N := F - ν • A
  have hQ := pcdPressureMass_posDef φ
  have hA : A.PosDef := poissonStiffness_posDef_of_poincare φ C hP
  let u (b : m → ℝ) : P := ∑ i, b i • φ i
  have hu (b : m → ℝ) : (u b : SobolevEuclidean d 1 2 Ω) = ∑ i, b i • ψ i := by simp [u, ψ]
  have hQE (b : m → ℝ) : enorm Q b = ‖poissonVolumeValue (u b : SobolevEuclidean d 1 2 Ω)‖ := by
    rw [show Q = poissonMassMatrix φ from pcdPressureMass_eq_poissonMassMatrix Ω φ,
      poissonMassMatrix_quadratic, ← hu, Real.sqrt_sq (norm_nonneg _)]
  have hAE (b : m → ℝ) : enorm A b = gradNorm (u b : SobolevEuclidean d 1 2 Ω) := by
    rw [show A = poissonStiffness φ from rfl, poissonStiffness_quadratic,
      ← hu, Real.sqrt_sq (gradNorm_nonneg _)]
  have hN : N = (Chapter06.convectionForm Ω W.toLp).gramMatrix ψ := by
    ext i j
    change Chapter06.convectionDiffusionForm Ω ν W.toLp (ψ j) (ψ i) -
      ν * Elliptic.dirichletForm Ω (ψ j) (ψ i) = Chapter06.convectionForm Ω W.toLp (ψ j) (ψ i)
    rw [Chapter06.convectionDiffusionForm_apply]
    ring
  have hconv (a b : m → ℝ) :
      |a ⬝ᵥ (N *ᵥ b)| ≤ ‖W.toLp‖ * enorm A a * enorm Q b := by
    rw [hN, SesqForm.dotProduct_gramMatrix_mulVec_real, ← hu, ← hu,
      enclosedPCD_convection_skew T hd W (u b) (u a), abs_neg,
      hAE, hQE]
    exact Chapter06.abs_convectionForm_le Ω W.toLp (u a) (u b)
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
        mul_le_mul_of_nonneg_right (by rw [hQE, hAE]; exact hP (u z)) (Real.sqrt_nonneg _)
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
    _ ≤ ‖W.toLp‖ * enorm A z * enorm Q x := hconv z x
    _ ≤ ‖W.toLp‖ * (C * enorm Q y) * enorm Q x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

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

end

end ElmanSilvesterWathen.Chapter09
