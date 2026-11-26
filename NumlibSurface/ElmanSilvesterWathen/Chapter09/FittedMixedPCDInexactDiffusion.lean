/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDInexactMass

/-!
# A stationary free diffusion application for fitted mixed PCD

Use the free pressure mass diagonal to scale Richardson's update on the
physical outlet-Dirichlet pressure Laplacian. A row-sum bound on the
scaled stiffness fixes the step size. The outlet Poincaré inequality
gives a mesh-independent lower Rayleigh bound. The stopping count can
depend on the mesh through the assembled row sums.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Set SobolevMultiIndex
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ENNReal

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Richardson

variable {j : Type*} [Fintype j] [DecidableEq j]

/-- The inverse application given by a fixed number of Richardson steps
from zero, using the diagonal of the supplied pressure mass. -/
def pcdDiffusionRichardsonInverse (A Q : Matrix j j ℝ) (ω : ℝ) : ℕ → Matrix j j ℝ
  | 0 => 0
  | k + 1 =>
    let X := pcdDiffusionRichardsonInverse A Q ω k
    X + (ω • diagonal (fun i => (Q i i)⁻¹)) * (1 - A * X)

/-- With a fixed number of steps, application to a right-hand side
requires only stiffness products, diagonal scaling and vector addition. -/
theorem pcdDiffusionRichardsonInverse_mulVec_succ (A Q : Matrix j j ℝ) (ω : ℝ)
    (k : ℕ) (b : j → ℝ) :
    let x := pcdDiffusionRichardsonInverse A Q ω k *ᵥ b
    (pcdDiffusionRichardsonInverse A Q ω (k + 1)) *ᵥ b =
      x + ω • (diagonal (fun i => (Q i i)⁻¹) *ᵥ (b - A *ᵥ x)) := by
  simp only [pcdDiffusionRichardsonInverse, add_mulVec, ← mulVec_mulVec, smul_mulVec,
    sub_mulVec, one_mulVec]

private theorem richardson_defect_pow (A Q : Matrix j j ℝ) (ω : ℝ) (k : ℕ) :
    1 - pcdDiffusionRichardsonInverse A Q ω k * A =
      (1 - ω • (diagonal (fun i => (Q i i)⁻¹) * A)) ^ k := by
  induction k with
  | zero => simp [pcdDiffusionRichardsonInverse]
  | succ k ih =>
    rw [pcdDiffusionRichardsonInverse, pow_succ', ← ih]
    rw [← smul_mul_assoc]
    let X := pcdDiffusionRichardsonInverse A Q ω k
    let P := ω • diagonal (fun i => (Q i i)⁻¹)
    change 1 - (X + P * (1 - A * X)) * A = (1 - P * A) * (1 - X * A)
    noncomm_ring

private def inverseMassDiagonalSqrt (Q : Matrix j j ℝ) : Matrix j j ℝ :=
  diagonal (fun i => (Real.sqrt (Q i i))⁻¹)

set_option maxHeartbeats 1200000 in
-- Identify the matrix functional calculus square root with its diagonal entries.
private theorem inverseMassDiagonalSqrt_eq {Q : Matrix j j ℝ} (hQ : Q.PosDef) :
    inverseMassDiagonalSqrt Q = (CFC.sqrt (diagonal Q.diag))⁻¹ := by
  let R := diagonal (fun i => Real.sqrt (Q i i))
  have hR : CFC.sqrt (diagonal Q.diag) = R := by
    rw [CFC.sqrt_eq_iff _ _ (nonneg_iff_posSemidef.mpr
      (posSemidef_diagonal_iff.mpr fun _ => hQ.diag_pos.le))
      (nonneg_iff_posSemidef.mpr (posSemidef_diagonal_iff.mpr fun _ => Real.sqrt_nonneg _))]
    dsimp only [R]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt hQ.diag_pos.le
  rw [hR, eq_comm]
  apply Matrix.inv_eq_right_inv
  change diagonal (fun i => Real.sqrt (Q i i)) * diagonal (fun i => (Real.sqrt (Q i i))⁻¹) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (Real.sqrt_pos_of_pos hQ.diag_pos).ne'

/-- The Richardson damping is the reciprocal of the maximum of the
given lower Rayleigh bound and the largest absolute row sum of the
diagonally scaled stiffness. -/
def pcdDiffusionRichardsonUpper (A Q : Matrix j j ℝ) (low : ℝ) : ℝ :=
  max low (lpOpNorm ⊤ (inverseMassDiagonalSqrt Q * A * inverseMassDiagonalSqrt Q))

/-- The damping bound can be evaluated by scaling stiffness entries and
summing the absolute values in each row. The supremum of empty rows is zero. -/
theorem pcdDiffusionRichardsonUpper_eq (A Q : Matrix j j ℝ) (low : ℝ) :
    pcdDiffusionRichardsonUpper A Q low =
      max low (↑(Finset.univ.sup fun i : j =>
        ∑ t : j, ‖(√(Q i i))⁻¹ * A i t * (√(Q t t))⁻¹‖₊) : ℝ) := by
  rw [pcdDiffusionRichardsonUpper, lpOpNorm_top, linfty_opNorm_def]
  simp only [inverseMassDiagonalSqrt, mul_diagonal, diagonal_mul]

private theorem symmetric_norm_le_of_quadratic {E : Matrix j j ℝ} (hE : E.IsHermitian)
    {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ x : j → ℝ, -q * (x ⬝ᵥ x) ≤ energy E x ∧ energy E x ≤ q * (x ⬝ᵥ x)) :
    ‖E‖ ≤ q := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy hq
  have hq' (z : EuclideanSpace ℝ j) :
      -q * ‖z‖ ^ 2 ≤ inner ℝ (E.toEuclideanLin z) z ∧
        inner ℝ (E.toEuclideanLin z) z ≤ q * ‖z‖ ^ 2 := by
    obtain ⟨x, rfl⟩ := (WithLp.linearEquiv 2 ℝ (j → ℝ)).symm.surjective z
    let z : EuclideanSpace ℝ j := WithLp.toLp 2 x
    have hn : ‖z‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq]
      exact EuclideanSpace.inner_toLp_toLp_real x x
    have hi : inner ℝ (E.toEuclideanLin z) z = energy E x := by
      dsimp only [z]
      rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
    change -q * ‖z‖ ^ 2 ≤ inner ℝ (E.toEuclideanLin z) z ∧
      inner ℝ (E.toEuclideanLin z) z ≤ q * ‖z‖ ^ 2
    simpa only [hn, hi] using h x
  exact ⟨isSymmetric_toEuclideanLin_iff.mpr hE, fun z => (hq' z).1, fun z => (hq' z).2⟩

private theorem diagonal_energy_comparison {Q : Matrix j j ℝ}
    (hQ : Q.PosDef) (hq : MassDiagonalBounds (1 / 4) (9 / 4) Q) (x : j → ℝ) :
    let D := diagonal Q.diag
    Real.sqrt (energy D x) ≤ 2 * Real.sqrt (energy Q x) ∧
      Real.sqrt (energy Q x) ≤ (3 / 2) * Real.sqrt (energy D x) := by
  intro D
  have hD : D.PosDef := posDef_diagonal_iff.mpr fun _ => hQ.diag_pos
  have hxD : 0 ≤ energy D x := by simpa using hD.posSemidef.dotProduct_mulVec_nonneg x
  have hxQ : 0 ≤ energy Q x := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hxD, Real.sq_sqrt hxQ]
    linarith only [(hq x).1]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hxD, Real.sq_sqrt hxQ]
    linarith only [(hq x).2]

set_option maxHeartbeats 2200000 in
-- Transfer the finite-dimensional symmetric spectral bound between two mass weights.
private theorem richardson_defect_le {A Q : Matrix j j ℝ}
    (hA : A.IsHermitian) (hQ : Q.PosDef) (hq : MassDiagonalBounds (1 / 4) (9 / 4) Q)
    {low : ℝ} (hlo : 0 < low)
    (hloA : ∀ x : j → ℝ, low * energy (diagonal Q.diag) x ≤ energy A x) (k : ℕ) :
    let L := pcdDiffusionRichardsonUpper A Q low
    let S := CFC.sqrt Q
    ‖S * (pcdDiffusionRichardsonInverse A Q L⁻¹ k * A - 1) * S⁻¹‖ ≤
      3 * (1 - low / L) ^ k := by
  intro L S
  let D := diagonal Q.diag
  let T := CFC.sqrt D
  let H := T⁻¹ * A * T⁻¹
  let q := 1 - low / L
  let E := 1 - L⁻¹ • H
  let B := 1 - L⁻¹ • (D⁻¹ * A)
  let X := pcdDiffusionRichardsonInverse A Q L⁻¹ k
  have hD : D.PosDef := posDef_diagonal_iff.mpr fun _ => hQ.diag_pos
  obtain ⟨hT, hTt, _⟩ := pcdOuterSqrt_spec hD
  obtain ⟨_, hWt, hWD, hW₂⟩ := pcdOuterInverseSqrt_spec hD
  have hTd := (isUnit_iff_isUnit_det T).mp hT
  have hH : H.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    change (T⁻¹ * A * T⁻¹)ᵀ = _
    rw [transpose_mul, transpose_mul, hWt, hA.isSymm.eq, ← Matrix.mul_assoc]
  have hlowL : low ≤ L := le_max_left _ _
  have hL : 0 < L := hlo.trans_le hlowL
  have hq₀ : 0 ≤ q := sub_nonneg.mpr ((div_le_one hL).mpr hlowL)
  have hHnorm : ‖H‖ ≤ L := by
    change ‖H‖ ≤ max low _
    rw [inverseMassDiagonalSqrt_eq hQ]
    exact (hH.l2_opNorm_le_linfty_opNorm).trans (le_max_right _ _)
  have hcongr (C : Matrix j j ℝ) (x : j → ℝ) :
      energy (T⁻¹ * C * T⁻¹) x = energy C (T⁻¹ *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hr := (dotProduct_transpose_mulVec T⁻¹ x (C *ᵥ (T⁻¹ *ᵥ x))).trans
      (dotProduct_comm _ _)
    rwa [hWt] at hr
  have hloH (x : j → ℝ) : low * (x ⬝ᵥ x) ≤ energy H x := by
    have h := hloA (T⁻¹ *ᵥ x)
    rw [← hcongr A, ← hcongr D, hWD, one_mulVec] at h
    exact h
  have hhiH (x : j → ℝ) : energy H x ≤ L * (x ⬝ᵥ x) := by
    let z : EuclideanSpace ℝ j := WithLp.toLp 2 x
    have hz : ‖z‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq]
      exact EuclideanSpace.inner_toLp_toLp_real x x
    have hi : inner ℝ (H.toEuclideanLin z) z = energy H x := by
      dsimp only [z]
      rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
    rw [← hi, ← hz]
    calc
      _ ≤ ‖H.toEuclideanLin z‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖z‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right ((norm_toEuclideanLin_apply_le H z).trans
          (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg z))) (norm_nonneg z)
      _ = _ := by ring
  have hEnorm : ‖E‖ ≤ q := by
    have hEh : E.IsHermitian := isHermitian_one.sub (hH.smul (star_trivial _))
    apply symmetric_norm_le_of_quadratic hEh hq₀
    intro x
    have h₁ := mul_le_mul_of_nonneg_left (hloH x) (inv_nonneg.mpr hL.le)
    have h₂ := mul_le_mul_of_nonneg_left (hhiH x) (inv_nonneg.mpr hL.le)
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simpa only [dotProduct, ← pow_two] using Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    have hδ := mul_nonneg hq₀ hxx
    change -q * (x ⬝ᵥ x) ≤ energy (1 - L⁻¹ • H) x ∧ _
    rw [sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h₂
    dsimp only [q] at *
    rw [div_eq_mul_inv]
    constructor <;> nlinarith only [h₁, h₂, hδ]
  have hsim : T * B * T⁻¹ = E := by
    dsimp only [B, E, H]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv T hTd,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc T D⁻¹, ← hW₂,
      ← Matrix.mul_assoc T T⁻¹ T⁻¹, mul_nonsing_inv T hTd, Matrix.one_mul]
  have hp (l : ℕ) : T * B ^ l * T⁻¹ = E ^ l := by
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, mul_nonsing_inv T hTd]
    | succ l ih =>
      rw [pow_succ', pow_succ', ← ih, ← hsim]
      simp only [← Matrix.mul_assoc]
      rw [nonsing_inv_mul_cancel_right T (T * B) hTd]
  have hDinv : D⁻¹ = diagonal (fun i => (Q i i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [D]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ hQ.diag_pos.ne'
  have hdef : 1 - X * A = B ^ k := by
    dsimp only [X, B]
    rw [hDinv]
    exact richardson_defect_pow A Q L⁻¹ k
  have heq : T * (X * A - 1) * T⁻¹ = -(E ^ k) := by
    rw [← hp, ← hdef]
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
  have hnorm : ‖T * (X * A - 1) * T⁻¹‖ ≤ q ^ k := by
    rw [heq, norm_neg]
    exact (lpOpNorm_pow_le 2 E k).trans
      (pow_le_pow_left₀ (lpOpNorm_nonneg 2 E) hEnorm k)
  apply pcdOuterNormalizedTransport_norm_le hQ (X * A - 1) (by positivity)
  intro x
  let Y := X * A - 1
  have hx := (norm_toEuclideanLin_apply_le (T * Y * T⁻¹) (WithLp.toLp 2 (T *ᵥ x))).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [toEuclideanLin_toLp, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    nonsing_inv_mulVec_mulVec hT, pcdOuterSqrt_norm_mulVec hD, pcdOuterSqrt_norm_mulVec hD] at hx
  calc
    _ ≤ (3 / 2) * Real.sqrt (energy D (Y *ᵥ x)) :=
      (diagonal_energy_comparison hQ hq _).2
    _ ≤ (3 / 2) * (q ^ k * Real.sqrt (energy D x)) :=
      mul_le_mul_of_nonneg_left hx (by norm_num)
    _ ≤ (3 / 2) * (q ^ k * (2 * Real.sqrt (energy Q x))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (diagonal_energy_comparison hQ hq x).1 (by positivity))
        (by norm_num)
    _ = _ := by ring

end Richardson

section Fitted

local notation "V" => FlowSpace 2
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedDiffusionVertexDecEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

local instance fittedDiffusionFreeDecidable {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V) :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

local instance fittedDiffusionFiniteMeasure (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V} (hfit : FittedPCDOutlet M Γ)

local notation "K" => fittedOutletTaylorHoodMatrices M Γᶜ
local notation "Q" => fittedMixedPCDMass hfit
local notation "A" => fittedMixedPCDLaplacian hfit
local notation "n" => Fin (Module.finrank ℝ (stokesRectangleQ2MixedTestSpace M T[R] Γᶜ))
local notation "Vel[" M "," R "," Γ "]" =>
  Fin (Module.finrank ℝ (stokesRectangleQ2MixedTestSpace M T[R] Γᶜ))
local notation "J" => fittedMixedPCDFreeVertex M Γ

private theorem energy_submatrix {i j : Type*} [Fintype i] [Fintype j]
    (Q₀ : Matrix i i ℝ) (e : j → i) (he : Function.Injective e) (x : j → ℝ) :
    energy (Q₀.submatrix e e) x = energy Q₀ (Function.extend e x 0) := by
  rw [submatrix_mulVec_eq_comp_mulVec_extend Q₀ e he]
  unfold dotProduct
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro i hi
    rw [Function.extend_apply' _ _ _ (by simpa using hi), Pi.zero_apply, zero_mul]
  · intro j
    simp only [Function.comp_apply, he.extend_apply]

private theorem freeMass_diagonalBounds : MassDiagonalBounds (1 / 4) (9 / 4) Q := by
  let Q₀ := poissonMassMatrix (poissonQ1MassBasis M)
  have hmass : Q = Q₀.submatrix Subtype.val Subtype.val := by
    rw [fittedMixedPCDMass_eq_submatrix hfit]
    change (stokesFittedTaylorHoodFullMatrices M).pressureMass.submatrix _ _ = _
    rw [← fittedPCD_pressure_mass_eq_stokes M, pcdPressureMass_eq_poissonMassMatrix]
  have hQ₀ : MassDiagonalBounds (1 / 4) (9 / 4) Q₀ := by
    have heq : fittedDiffusionVertexDecEq M =
        (fun a b : M.Vertex => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
    exact heq.symm ▸ fittedFullNodalMass_diagonalBounds M
  intro x
  rw [hmass, diag_submatrix,
    ← submatrix_diagonal Q₀.diag Subtype.val Subtype.val_injective,
    energy_submatrix Q₀ _ Subtype.val_injective,
    energy_submatrix (diagonal Q₀.diag) _ Subtype.val_injective]
  exact hQ₀ (Function.extend Subtype.val x 0)

/-- Any Poincaré constant for the fixed outlet supplies the lower
Rayleigh bound for the actual free pressure diffusion against the
diagonal of its physical mass. -/
theorem fittedMixedPCD_diffusion_mass_lower {C : ℝ}
    (hC : 0 < C) (hP : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (x : J → ℝ) :
    (4 * C ^ 2)⁻¹ * energy (diagonal (Q).diag) x ≤ energy A x := by
  let φ := fittedMixedPCDPressureBasis M Γ hfit
  have h : energy Q x ≤ C ^ 2 * energy A x := by
    exact poissonMass_le_stiffness φ
      (fun u => (norm_fnL_apply_le (u : SobolevEuclidean 2 1 2 R.cell)).trans
        (hP u u.property.2)) x
  have hd := (freeMass_diagonalBounds hfit x).1
  rw [inv_mul_eq_div, div_le_iff₀ (show 0 < 4 * C ^ 2 by positivity)]
  nlinarith only [hd, h]

/-- The fixed free pressure diffusion solve has the stated left defect
in the consistent pressure mass coordinates required by outer PCD. -/
theorem fittedMixedPCD_diffusionRichardson_defect_le {C : ℝ}
    (hC : 0 < C) (hP : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (k : ℕ) :
    let low := (4 * C ^ 2)⁻¹
    let L := pcdDiffusionRichardsonUpper A Q low
    let S := CFC.sqrt Q
    ‖S * (pcdDiffusionRichardsonInverse A Q L⁻¹ k * A - 1) * S⁻¹‖ ≤
      3 * (1 - low / L) ^ k :=
  richardson_defect_le (fittedMixedPCDLaplacian_posDef hfit).isHermitian
    (poissonMassMatrix_posDef (fittedMixedPCDPressureBasis M Γ hfit))
    (freeMass_diagonalBounds hfit) (by positivity)
    (fittedMixedPCD_diffusion_mass_lower hfit hC hP) k

/-- A sufficient fixed step count for free diffusion at tolerance
`tol` is the nonnegative integer ceiling of
`(L / low) * Real.log (3 / tol)`. -/
theorem fittedMixedPCD_diffusionRichardson_steps {C tol : ℝ}
    (hC : 0 < C) (hP : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (htol : 0 < tol) (k : ℕ) :
    let low := (4 * C ^ 2)⁻¹
    let L := pcdDiffusionRichardsonUpper A Q low
    let S := CFC.sqrt Q
    (L / low) * Real.log (3 / tol) ≤ (k : ℝ) →
      ‖S * (pcdDiffusionRichardsonInverse A Q L⁻¹ k * A - 1) * S⁻¹‖ ≤ tol := by
  intro low L S hsteps
  have hlo : 0 < low := by positivity
  have hlowL : low ≤ L := le_max_left _ _
  have hL : 0 < L := hlo.trans_le hlowL
  have hq : 0 ≤ 1 - low / L := sub_nonneg.mpr ((div_le_one hL).mpr hlowL)
  have he : 1 - low / L ≤ Real.exp (-(low / L)) := by
    simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(low / L))
  have hlog : Real.log (3 / tol) ≤ k * (low / L) := by
    have h := mul_le_mul_of_nonneg_right hsteps (div_nonneg hlo.le hL.le)
    have hcancel : (L / low) * (low / L) = 1 := by field_simp
    rwa [mul_right_comm, hcancel, one_mul] at h
  have hexp : Real.exp (-(low / L)) ^ k ≤ tol / 3 := by
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have h := Real.exp_le_exp.mpr hlog
    simpa only [Real.exp_log (by positivity : 0 < 3 / tol), inv_div] using h
  calc
    _ ≤ 3 * (1 - low / L) ^ k := fittedMixedPCD_diffusionRichardson_defect_le hfit hC hP k
    _ ≤ 3 * (tol / 3) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hq he k).trans hexp) (by norm_num)
    _ = tol := by ring

/-- The actual mixed saddle operator with fixed diffusion Richardson and
full mass Jacobi counts has the weighted outer GMRES rate. The momentum
solve still enters through its quantitative defect. -/
theorem fittedMixedPCD_inexact_outerGMRES_stationaryPressure_of_inputs
    {ν a δ C : ℝ} (hν : 0 < ν) (w : Lp V ⊤ μ[R])
    (hC : 0 < C) (hP : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (X : Matrix n n ℝ) (kd km : ℕ) {ev ed : ℝ} :
    let F₀ := ν • (K).velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • (K).pressureMass
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    let U := CFC.sqrt F₀
    let low := (4 * C ^ 2)⁻¹
    let L := pcdDiffusionRichardsonUpper A Q low
    let Xf := pcdDiffusionRichardsonInverse A Q L⁻¹ kd
    let em := (4 / 5 : ℝ) ^ km
    PCDOseenOuterInputs F₀ F (K).divergence P₀ P a δ →
    ‖U⁻¹ * (F * X - 1) * U‖ ≤ ev →
    0 < ed → (L / low) * Real.log (3 / ed) ≤ (kd : ℝ) →
    (16 + 192 / a) * (2 * ev) + 16 * (3 * ed + em + (3 * ed) * em) ≤ a / 8 →
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F (K).divergence 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a)
      (pcdInexactTriangularApply (K).divergence X
        (fittedMixedPCDInexactPressureApply hfit ν w Xf
          (pcdMassJacobiInverse (K).pressureMass km)))
      (√(1 - a ^ 2 / 4096)) := by
  intro F₀ F P₀ P U low L Xf em hout hv hed hkd hbudget
  exact fittedMixedPCD_inexact_outerGMRES_massJacobi_of_inputs M Γ hfit hν w X Xf km hout hv
    (fittedMixedPCD_diffusionRichardson_steps hfit hC hP hed kd hkd) hbudget

set_option maxHeartbeats 3600000 in
-- Insert the uniform Taylor–Hood inputs and select both fixed pressure counts.
/-- On the sufficiently fine fitted rectangular outlet families, the
momentum defect can use any strict portion of the outer error budget.
The two stationary pressure counts can then be chosen for the actual
matrix, with an outer rate independent of the mesh and viscosity. -/
theorem fittedMixedPCD_inexact_outerGMRES_stationaryPressure
    (R : PoissonRectangle) (side : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (side + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (side + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R side upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      0 < (1 - √(1 - min 1 (β ^ 2) / 2)) / (8 * (Cv + 3 * Cp)) ∧
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_ref : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ), ∀ {ν : ℝ}, 0 < ν →
        ∀ w : Lp V ⊤ μ[R],
        let s := min 1 (β ^ 2)
        let δ := (Cv + 3 * Cp) * ‖w‖ / ν
        δ ≤ (1 - √(1 - s / 2)) / 8 →
        let sys := fittedOutletTaylorHoodMatrices M Γᶜ
        let F₀ := ν • sys.velocity
        let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
        let P₀ := ν⁻¹ • sys.pressureMass
        let U := CFC.sqrt F₀
        let diff := fittedMixedPCDLaplacian hfit
        let mass := fittedMixedPCDMass hfit
        let low := (4 * Cp ^ 2)⁻¹
        let L := pcdDiffusionRichardsonUpper diff mass low
        ∀ (X : Matrix (Vel[M,R,Γ]) (Vel[M,R,Γ]) ℝ) {ev : ℝ},
          ‖U⁻¹ * (F * X - 1) * U‖ ≤ ev →
          (16 + 192 / s) * (2 * ev) < s / 8 →
          ∃ kd km : ℕ,
            PCDInexactOuterGMRESBound (navierStokesSystemMatrix F sys.divergence 0)
              (pcdOuterNumericalRangeScaling F₀ P₀ s)
              (pcdInexactTriangularApply sys.divergence X
                (fittedMixedPCDInexactPressureApply hfit ν w
                  (pcdDiffusionRichardsonInverse diff mass L⁻¹ kd)
                  (pcdMassJacobiInverse sys.pressureMass km)))
              (√(1 - s ^ 2 / 4096)) := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, _, hp, htol, hmesh⟩ :=
    fittedMixedPCDOseenOuterInputs R side upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, htol, ?_⟩
  intro I _ _ M ref hshape hess hsize fit ν hν w s δ hw sys F₀ F P₀ U diff mass low L X ev hv hroom
  let cost := (16 + 192 / s) * (2 * ev)
  let ed := (s / 8 - cost) / 96
  have hed : 0 < ed := div_pos (sub_pos.mpr hroom) (by norm_num)
  have hbudget : cost + 48 * ed < s / 8 := by
    dsimp only [ed] at hed ⊢
    linarith only [hed]
  obtain ⟨km, hkm⟩ := fittedMixedPCD_massJacobi_steps_admissible hed.le hbudget
  let kd := ⌈(L / low) * Real.log (3 / ed)⌉₊
  refine ⟨kd, km, ?_⟩
  exact fittedMixedPCD_inexact_outerGMRES_stationaryPressure_of_inputs fit hν w hCp hp X kd km
    (hmesh M ref hshape hess hsize fit hν w hw) hv hed (Nat.le_ceil _) hkm

end Fitted

end
end ElmanSilvesterWathen.Chapter09
