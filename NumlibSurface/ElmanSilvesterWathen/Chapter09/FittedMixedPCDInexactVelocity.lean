/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDInexactDiffusion

/-!
# Stationary momentum solves for fitted mixed PCD

Use a fixed scalar Richardson polynomial on the physical viscous
stiffness in each Oseen residual correction. The momentum contraction
is certified in the viscous dual norm required by the fitted outer
GMRES bound. The diffusion polynomial degree can depend on the mesh.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Set SobolevMultiIndex
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ENNReal

noncomputable section

section Stationary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A fixed number of residual corrections from zero. Each update
uses the same linear correction matrix $B$. -/
def pcdStationaryInverse (F B : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k + 1 =>
    let X := pcdStationaryInverse F B k
    X + B * (1 - F * X)

/-- The stationary inverse acts by multiplying the current residual
by the fixed correction matrix and adding it to the current iterate. -/
theorem pcdStationaryInverse_mulVec_succ (F B : Matrix n n ℝ) (k : ℕ) (b : n → ℝ) :
    let x := pcdStationaryInverse F B k *ᵥ b
    pcdStationaryInverse F B (k + 1) *ᵥ b = x + B *ᵥ (b - F *ᵥ x) := by
  simp only [pcdStationaryInverse, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]

/-- The defect of the inverse application acting on right-hand sides
is the power of the single-step residual matrix. -/
theorem pcdStationaryInverse_residual_pow (F B : Matrix n n ℝ) (k : ℕ) :
    1 - F * pcdStationaryInverse F B k = (1 - F * B) ^ k := by
  induction k with
  | zero => simp [pcdStationaryInverse]
  | succ k ih =>
    rw [pcdStationaryInverse, pow_succ', ← ih]
    noncomm_ring

private theorem pcdStationaryInverse_weighted_residual_le {F B U : Matrix n n ℝ}
    (hU : IsUnit U) {q : ℝ} (hq : ‖U⁻¹ * (1 - F * B) * U‖ ≤ q) (k : ℕ) :
    ‖U⁻¹ * (F * pcdStationaryInverse F B k - 1) * U‖ ≤ q ^ k := by
  let E := 1 - F * B
  have hUd := (isUnit_iff_isUnit_det U).mp hU
  have hp (j : ℕ) : U⁻¹ * E ^ j * U = (U⁻¹ * E * U) ^ j := by
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, nonsing_inv_mul U hUd]
    | succ j ih =>
      rw [pow_succ', pow_succ', ← ih]
      simp only [← Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_right U (U⁻¹ * E) hUd]
  have he : U⁻¹ * (F * pcdStationaryInverse F B k - 1) * U = -((U⁻¹ * E * U) ^ k) := by
    rw [← hp, ← Matrix.neg_mul, ← Matrix.mul_neg, ← pcdStationaryInverse_residual_pow, neg_sub]
  rw [he, norm_neg]
  exact (lpOpNorm_pow_le 2 _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hq k)

private def pcdVelocityDiffusionScale (A : Matrix n n ℝ) : ℝ :=
  1 + lpOpNorm ⊤ A

/-- The scalar Richardson contraction is measured on the unscaled
velocity stiffness. The step is the reciprocal of one plus the largest
absolute row sum. -/
def pcdVelocityDiffusionRate (A : Matrix n n ℝ) : ℝ :=
  ‖1 - (pcdVelocityDiffusionScale A)⁻¹ • A‖

set_option maxHeartbeats 1800000 in
-- Transfer coercivity and the row-sum upper bound to the shifted symmetric matrix.
/-- A lower Rayleigh bound and the assembled row sums give a spectral
norm bound for one scalar Richardson diffusion step. -/
theorem pcdVelocityDiffusionRate_le_of_coercivity {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hlow : A.toEuclideanLin.IsCoerciveWith c) :
    let L := 1 + lpOpNorm ⊤ A
    pcdVelocityDiffusionRate A ≤ 1 - min c L / L := by
  intro L
  let E := 1 - L⁻¹ • A
  have hL : 0 < L := by
    dsimp only [L]
    linarith [lpOpNorm_nonneg ⊤ A]
  have hAu : ‖A‖ ≤ L :=
    hA.l2_opNorm_le_linfty_opNorm.trans (by
      dsimp only [L]
      linarith)
  let a := min c L
  let q := 1 - a / L
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hL).mpr (min_le_right _ _))
  have hEh : E.IsHermitian := isHermitian_one.sub (hA.smul (star_trivial _))
  have hquad (x : EuclideanSpace ℝ n) :
      -q * ‖x‖ ^ 2 ≤ inner ℝ (E.toEuclideanLin x) x ∧
        inner ℝ (E.toEuclideanLin x) x ≤ q * ‖x‖ ^ 2 := by
    have hlo := (mul_le_mul_of_nonneg_right (min_le_left c L) (sq_nonneg ‖x‖)).trans
      (hlow.re_inner_apply_self x)
    simp only [RCLike.re_to_real] at hlo
    have hhi : inner ℝ (A.toEuclideanLin x) x ≤ L * ‖x‖ ^ 2 := calc
      _ ≤ ‖A.toEuclideanLin x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((norm_toEuclideanLin_apply_le A x).trans
          (mul_le_mul_of_nonneg_right hAu (norm_nonneg x))) (norm_nonneg x)
      _ = _ := by ring
    have h₁ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hL.le)
    have h₂ := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hL.le)
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h₂
    have h₃ := mul_nonneg hq (sq_nonneg ‖x‖)
    dsimp only [E]
    rw [toEuclideanLin_sub_apply, toEuclideanLin_smul_apply, toEuclideanLin_one_apply,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [q] at *
    rw [div_eq_mul_inv]
    constructor <;> nlinarith only [h₁, h₂, h₃]
  change ‖E‖ ≤ q
  rw [← l2_opNorm_toEuclideanCLM]
  exact norm_toEuclideanCLM_le_of_isSymmetricBoundedBy hq
    ⟨isSymmetric_toEuclideanLin_iff.mpr hEh, fun x => (hquad x).1, fun x => (hquad x).2⟩

/-- SPD velocity stiffness makes the scalar Richardson residual
iteration a strict contraction in the spectral norm. -/
theorem pcdVelocityDiffusionRate_lt_one {A : Matrix n n ℝ} (hA : A.PosDef) :
    pcdVelocityDiffusionRate A < 1 := by
  obtain ⟨c, hc, hlow⟩ := hA.isSymmetricCoercive_toEuclideanLin.2
  have hL : 0 < 1 + lpOpNorm ⊤ A := by linarith [lpOpNorm_nonneg ⊤ A]
  exact (pcdVelocityDiffusionRate_le_of_coercivity hA.isHermitian hlow).trans_lt
    (sub_lt_self _ (div_pos (lt_min hc hL) hL))

/-- Fixed scalar Richardson sweeps on the viscous stiffness, with
damping scaled by the reciprocal viscosity. -/
def pcdVelocityDiffusionApply (A : Matrix n n ℝ) (ν : ℝ) (j : ℕ) : Matrix n n ℝ :=
  pcdStationaryInverse (ν • A)
    ((ν⁻¹ * (pcdVelocityDiffusionScale A)⁻¹) • (1 : Matrix n n ℝ)) j

/-- A viscous diffusion sweep uses one stiffness product and scalar
damping. It can be applied without forming the inverse matrix. -/
theorem pcdVelocityDiffusionApply_mulVec_succ (A : Matrix n n ℝ) (ν : ℝ)
    (j : ℕ) (b : n → ℝ) :
    let x := pcdVelocityDiffusionApply A ν j *ᵥ b
    pcdVelocityDiffusionApply A ν (j + 1) *ᵥ b =
      x + (ν⁻¹ * (1 + lpOpNorm ⊤ A)⁻¹) • (b - (ν • A) *ᵥ x) := by
  simp only [pcdVelocityDiffusionApply, pcdStationaryInverse_mulVec_succ, smul_mulVec,
    one_mulVec, pcdVelocityDiffusionScale]

private theorem pcdViscous_uniformScalar_step {A : Matrix n n ℝ} {ν : ℝ} (hν : 0 < ν) :
    (ν • A) * ((ν⁻¹ * (pcdVelocityDiffusionScale A)⁻¹) • (1 : Matrix n n ℝ)) =
      (pcdVelocityDiffusionScale A)⁻¹ • A := by
  rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_right_comm, inv_mul_cancel₀ hν.ne', one_mul]

set_option maxHeartbeats 1600000 in
-- The square root of the viscous stiffness commutes with its scalar Richardson step.
/-- The viscous stiffness sweep has the same certified defect in the
viscous dual norm as in unscaled Euclidean coordinates. Its contraction
factor depends on the stiffness and is independent of viscosity. -/
theorem pcdVelocityDiffusionApply_weighted_defect_le {A : Matrix n n ℝ} (hA : A.PosDef)
    {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    let U := CFC.sqrt (ν • A)
    ‖U * pcdVelocityDiffusionApply A ν j * U - 1‖ ≤ pcdVelocityDiffusionRate A ^ j := by
  intro U
  let α := (pcdVelocityDiffusionScale A)⁻¹
  let F₀ := ν • A
  let B := (ν⁻¹ * α) • (1 : Matrix n n ℝ)
  obtain ⟨hU, _, hU₂⟩ := pcdOuterSqrt_spec (hA.smul hν)
  have hUd := (isUnit_iff_isUnit_det U).mp hU
  change U * U = F₀ at hU₂
  have hUF : U⁻¹ * F₀ = U := by
    rw [← hU₂, ← Matrix.mul_assoc, nonsing_inv_mul U hUd, Matrix.one_mul]
  have hsim : U⁻¹ * A * U = A := by
    have h : U⁻¹ * F₀ * U = F₀ := by rw [hUF, hU₂]
    change U⁻¹ * (ν • A) * U = ν • A at h
    rw [Matrix.mul_smul, Matrix.smul_mul] at h
    exact (smul_right_injective _ hν.ne') h
  have hb : F₀ * B = α • A := pcdViscous_uniformScalar_step hν
  have hstep : U⁻¹ * (1 - F₀ * B) * U = 1 - α • A := by
    rw [hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      nonsing_inv_mul U hUd, Matrix.mul_smul, Matrix.smul_mul, hsim]
  have hq : ‖U⁻¹ * (1 - F₀ * B) * U‖ ≤ pcdVelocityDiffusionRate A := by
    rw [hstep]
    rfl
  have h := pcdStationaryInverse_weighted_residual_le hU hq j
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul U hUd,
    ← Matrix.mul_assoc U⁻¹ F₀, hUF] at h
  exact h

/-- Fixed Oseen momentum corrections. The same fixed polynomial on the
viscous stiffness is applied to each residual. -/
def pcdVelocityRichardsonInverse (A F : Matrix n n ℝ) (ν : ℝ)
    (j k : ℕ) : Matrix n n ℝ :=
  pcdStationaryInverse F (pcdVelocityDiffusionApply A ν j) k

/-- An Oseen sweep forms the physical momentum residual and applies
the same fixed diffusion polynomial to it. -/
theorem pcdVelocityRichardsonInverse_mulVec_succ (A F : Matrix n n ℝ) (ν : ℝ)
    (j k : ℕ) (b : n → ℝ) :
    let x := pcdVelocityRichardsonInverse A F ν j k *ᵥ b
    pcdVelocityRichardsonInverse A F ν j (k + 1) *ᵥ b =
      x + pcdVelocityDiffusionApply A ν j *ᵥ (b - F *ᵥ x) :=
  pcdStationaryInverse_mulVec_succ F (pcdVelocityDiffusionApply A ν j) k b

set_option maxHeartbeats 1800000 in
-- Factor the normalized momentum residual into the Oseen and viscous defects.
/-- The viscous-dual residual norm contracts geometrically with the
joint coefficient `δ + (1 + δ) * q^j`, where `δ` is the normalized
Oseen perturbation and `q^j` bounds the viscous diffusion defect. -/
theorem pcdVelocityRichardsonInverse_weighted_residual_le
    {A F : Matrix n n ℝ} (hA : A.PosDef) {ν δ : ℝ} (hν : 0 < ν)
    (hδ : ‖(CFC.sqrt (ν • A))⁻¹ * F * (CFC.sqrt (ν • A))⁻¹ - 1‖ ≤ δ)
    (j k : ℕ) :
    let U := CFC.sqrt (ν • A)
    ‖U⁻¹ * (F * pcdVelocityRichardsonInverse A F ν j k - 1) * U‖ ≤
      (δ + (1 + δ) * pcdVelocityDiffusionRate A ^ j) ^ k := by
  intro U
  let H := U⁻¹ * F * U⁻¹
  let B := pcdVelocityDiffusionApply A ν j
  let P := U * B * U
  have hU : IsUnit U := (pcdOuterSqrt_spec (hA.smul hν)).1
  have hUd := (isUnit_iff_isUnit_det U).mp hU
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hH : ‖H‖ ≤ 1 + δ := by
    have hi : ‖(1 : Matrix n n ℝ)‖ ≤ 1 :=
      l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
    calc
      _ = ‖1 + (H - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix n n ℝ)‖ + ‖H - 1‖ := norm_add_le _ _
      _ ≤ 1 + δ := add_le_add hi hδ
  have heq : H * P = U⁻¹ * (F * B) * U := by
    dsimp only [H, P]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left U _ hUd]
  have hsplit : U⁻¹ * (1 - F * B) * U = (1 - H) + H * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul U hUd,
      Matrix.mul_sub H 1 P, Matrix.mul_one, heq]
    abel
  have hP : ‖1 - P‖ ≤ pcdVelocityDiffusionRate A ^ j := by
    rw [norm_sub_rev]
    exact pcdVelocityDiffusionApply_weighted_defect_le hA hν j
  have hstep : ‖U⁻¹ * (1 - F * B) * U‖ ≤ δ + (1 + δ) * pcdVelocityDiffusionRate A ^ j := by
    rw [hsplit]
    calc
      _ ≤ ‖1 - H‖ + ‖H * (1 - P)‖ := norm_add_le _ _
      _ ≤ δ + (1 + δ) * pcdVelocityDiffusionRate A ^ j := by
        apply add_le_add
        · rwa [norm_sub_rev]
        · exact (l2_opNorm_mul _ _).trans
            (mul_le_mul hH hP (norm_nonneg _) (by positivity))
  exact pcdStationaryInverse_weighted_residual_le hU hstep k

/-- A sufficient fixed diffusion degree for a one-third defect is
the nonnegative ceiling of `log 3 / (1 - q)`, for any certified
upper bound `q < 1` on the scalar Richardson contraction. -/
theorem pcdVelocityDiffusionRate_pow_le_third {A : Matrix n n ℝ} {q : ℝ}
    (hbound : pcdVelocityDiffusionRate A ≤ q) (hlt : q < 1) (j : ℕ)
    (hj : Real.log 3 / (1 - q) ≤ (j : ℝ)) : pcdVelocityDiffusionRate A ^ j ≤ 1 / 3 := by
  have hq : 0 < 1 - q := sub_pos.mpr hlt
  have hj' := (div_le_iff₀ hq).mp hj
  have hscalar : q ≤ Real.exp (-(1 - q)) := by
    convert Real.add_one_le_exp (-(1 - q)) using 1; ring
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans hbound
  have hexp : Real.exp (-(1 - q)) ^ j ≤ (1 : ℝ) / 3 := by
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    have h := Real.exp_le_exp.mpr hj'
    rwa [Real.exp_log (by norm_num)] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound j).trans
    ((pow_le_pow_left₀ hq₀ hscalar j).trans hexp)

end Stationary

section Fitted

local notation "V" => FlowSpace 2
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedVelocityIterationVertexDecEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

local instance fittedVelocityIterationFreeDecidable {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V) :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

local instance fittedVelocityIterationFiniteMeasure (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (stokesRectangleEnclosureBoundaryData R).isFiniteMeasure_volume_restrict

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}

private theorem velocityDiffusion_posDef_of_viscous {n : Type*}
    {A : Matrix n n ℝ} {ν : ℝ} (hν : 0 < ν) (hA : (ν • A).PosDef) : A.PosDef := by
  simpa only [smul_smul, inv_mul_cancel₀ hν.ne', one_smul] using hA.smul (inv_pos.mpr hν)

/-- The shared physical small-wind inputs and a one-third viscous
diffusion defect certify a factor of one half per fixed momentum sweep
in the dual viscosity-weighted residual coordinates of outer PCD. -/
theorem fittedMixedPCD_velocityRichardson_residual_le_of_inputs
    (hfit : FittedPCDOutlet M Γ) {ν a δ : ℝ} (hν : 0 < ν) (w : Lp V ⊤ μ[R])
    (j k : ℕ) :
    let sys := fittedOutletTaylorHoodMatrices M Γᶜ
    let F₀ := ν • sys.velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • sys.pressureMass
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    let U := CFC.sqrt F₀
    PCDOseenOuterInputs F₀ F sys.divergence P₀ P a δ →
    pcdVelocityDiffusionRate sys.velocity ^ j ≤ 1 / 3 →
    ‖U⁻¹ * (F * pcdVelocityRichardsonInverse sys.velocity F ν j k - 1) * U‖ ≤
      (1 / 2 : ℝ) ^ k := by
  intro sys F₀ F P₀ P U h hj
  have hv := pcdVelocityRichardsonInverse_weighted_residual_le
    (velocityDiffusion_posDef_of_viscous hν h.viscous_posDef) hν h.momentum_defect j k
  have hδ₀ := (norm_nonneg _).trans h.momentum_defect
  have hδ₁ : δ ≤ 1 / 8 := h.wind_small.trans (by linarith [Real.sqrt_nonneg (1 - a / 2)])
  have hq₀ : 0 ≤ pcdVelocityDiffusionRate sys.velocity ^ j := pow_nonneg (norm_nonneg _) _
  refine hv.trans (pow_le_pow_left₀ (by positivity) ?_ k)
  calc
    _ ≤ δ + (1 + δ) * (1 / 3) := by gcongr
    _ ≤ 1 / 2 := by linarith

set_option maxHeartbeats 4200000 in
-- Instantiate the fitted physical inputs and select fixed counts from the joint error budget.
/-- All three subsolves in the fitted mixed right PCD application can
be chosen as stationary polynomials. Under the physical small-wind
threshold, the number of Oseen corrections and pressure mass steps
are uniform over the family. The viscous velocity and free pressure
diffusion counts can depend on the assembled mesh matrices. -/
theorem fittedMixedPCD_inexact_outerGMRES_stationary
    (R : PoissonRectangle) (side : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (side + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (side + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R side upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      0 < (1 - √(1 - min 1 (β ^ 2) / 2)) / (8 * (Cv + 3 * Cp)) ∧
      ∃ kv km : ℕ, ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_ref : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (fit : FittedPCDOutlet M Γ), ∀ {ν : ℝ}, 0 < ν →
        ∀ w : Lp V ⊤ μ[R],
        let s := min 1 (β ^ 2)
        let δ := (Cv + 3 * Cp) * ‖w‖ / ν
        δ ≤ (1 - √(1 - s / 2)) / 8 →
        let sys := fittedOutletTaylorHoodMatrices M Γᶜ
        let F₀ := ν • sys.velocity
        let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
        let P₀ := ν⁻¹ • sys.pressureMass
        let diff := fittedMixedPCDLaplacian fit
        let mass := fittedMixedPCDMass fit
        let low := (4 * Cp ^ 2)⁻¹
        let L := pcdDiffusionRichardsonUpper diff mass low
        let q := pcdVelocityDiffusionRate sys.velocity
        let j := ⌈Real.log 3 / (1 - q)⌉₊
        let kd := ⌈(L / low) * Real.log (3 / (s / 768))⌉₊
        PCDInexactOuterGMRESBound (navierStokesSystemMatrix F sys.divergence 0)
          (pcdOuterNumericalRangeScaling F₀ P₀ s)
          (pcdInexactTriangularApply sys.divergence
            (pcdVelocityRichardsonInverse sys.velocity F ν j kv)
            (fittedMixedPCDInexactPressureApply fit ν w
              (pcdDiffusionRichardsonInverse diff mass L⁻¹ kd)
              (pcdMassJacobiInverse sys.pressureMass km)))
          (√(1 - s ^ 2 / 4096)) := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, _, hp, htol, hmesh⟩ :=
    fittedMixedPCDOseenOuterInputs R side upper ha hab hb hρ
  let s := min 1 (β ^ 2)
  have hs : 0 < s := lt_min zero_lt_one (sq_pos_of_pos hβ)
  let c := 16 + 192 / s
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨kv, hkv⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < s / 32 by positivity) hc)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let ev := (1 / 2 : ℝ) ^ kv
  let ed := s / 768
  have hed : 0 < ed := by positivity
  have hv : c * ev < s / 32 := by
    simpa only [mul_comm] using (lt_div_iff₀ hc).mp hkv
  have hroom : c * (2 * ev) + 48 * ed < s / 8 := by
    dsimp only [ed]
    linarith only [hv]
  obtain ⟨km, hkm⟩ := fittedMixedPCD_massJacobi_steps_admissible hed.le hroom
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, htol, kv, km, ?_⟩
  intro I _ _ M ref hshape hess hsize fit ν hν w s' δ hw sys F₀ F P₀ diff mass low L q j kd
  have hout := hmesh M ref hshape hess hsize fit hν w hw
  have hA := velocityDiffusion_posDef_of_viscous hν hout.viscous_posDef
  have hj := pcdVelocityDiffusionRate_pow_le_third le_rfl
    (pcdVelocityDiffusionRate_lt_one hA) j (Nat.le_ceil _)
  have hvel := fittedMixedPCD_velocityRichardson_residual_le_of_inputs fit hν w j kv hout hj
  exact fittedMixedPCD_inexact_outerGMRES_stationaryPressure_of_inputs fit hν w hCp hp
    (pcdVelocityRichardsonInverse sys.velocity F ν j kv) kd km hout hvel hed (Nat.le_ceil _) hkm

end Fitted

end
end ElmanSilvesterWathen.Chapter09
