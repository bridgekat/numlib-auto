/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import Numlib.Eigen.Pencil
import Numlib.LinearAlgebra.Matrix.SchurComplement
import Numlib.Analysis.InnerProductSpace.Coercive

/-!
# Elman, Silvester and Wathen, Section 3.5: Matrix properties

The discrete velocity stiffness and pressure mass define the two weights in the
Stokes singular-value and inf–sup calculations. This section derives the Schur
Rayleigh identities and gives the stabilization bounds on a specified pressure
test space.

## Deviations from the source

* Equations (3.162) and (3.164) use a specified pressure subspace. Enclosed flow
  requires a pressure gauge that removes the hydrostatic line. Orthogonality to the full
  algebraic Schur kernel controls the nonzero spectrum. Stability for the physical gauge
  also requires identification of that kernel with the hydrostatic line.
* The sum-of-roots constant in (3.185) gives a squared Schur lower bound with
  factor one half. The converse uses the square root of the Schur lower bound,
  so the two optimal constants satisfy inequalities.

## Not formalized

* Whitening and multiplicities for the weighted coupling spectrum, the best
  inf–sup constant, mesh-uniform estimates, and identification of the
  algebraic kernel for the physical pressure gauge remain pending.
-/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix InnerProductSpace

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

section MatrixForms

open Module TopologicalSpace

variable {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
variable {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}

/-- The assembled stiffness, divergence, pressure mass, and supplied stabilization. -/
structure StokesMatrixForms (v p : Type*) where
  velocity : Matrix v v ℝ
  divergence : Matrix p v ℝ
  pressureMass : Matrix p p ℝ
  stabilization : Matrix p p ℝ

/-- The Galerkin data of (3.151)–(3.156), using the pressure mass of §3.4. -/
noncomputable def stokesMatrixForms (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ) :
    StokesMatrixForms v p :=
  ⟨mixedStokesStiffness Ω φ, mixedStokesDivergence Ω φ ψ,
    stokesPressureMass (fun i => (ψ i : StokesPressure Ω)), C⟩

private theorem coe_stokesBasisSum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} (φ : Basis ι ℝ W) (x : ι → ℝ) :
    (φ.equivFun.symm x : E) = ∑ i, x i • (φ i : E) := by
  change W.subtype (φ.equivFun.symm x) = _
  rw [φ.equivFun_symm_apply, map_sum]
  simp

omit [DecidableEq v] [DecidableEq p] in
/-- Equations (3.152) and (3.153) identify the coefficient weights with the
viscous energy and the squared pressure $L^2$ norm. -/
theorem stokesMatrixForms_quadratic (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (C : Matrix p p ℝ) (x : v → ℝ) (q : p → ℝ) :
    x ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).velocity *ᵥ x) =
      stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x) ∧
    q ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).pressureMass *ᵥ q) =
      ‖(ψ.equivFun.symm q : StokesPressure Ω)‖ ^ 2 := by
  constructor
  · rw [coe_stokesBasisSum]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real (stokesVelocityForm Ω)
      (fun i => (φ i : StokesVelocity Ω)) x x
  · have hmass : (stokesMatrixForms Ω φ ψ C).pressureMass =
        SesqForm.gramMatrix (innerSL ℝ : SesqForm ℝ (StokesPressure Ω))
          (fun i => (ψ i : StokesPressure Ω)) := by
      ext i j
      exact real_inner_comm (ψ j : StokesPressure Ω) (ψ i : StokesPressure Ω)
    rw [hmass,
      SesqForm.dotProduct_gramMatrix_mulVec_real (innerSL ℝ : SesqForm ℝ (StokesPressure Ω)),
      ← coe_stokesBasisSum ψ q, innerSL_apply_apply, real_inner_self_eq_norm_sq]

omit [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p] in
/-- A discrete pressure basis gives a positive definite $L^2$ mass. -/
theorem stokesMatrixForms_pressureMass_posDef [Finite v] [Finite p]
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (C : Matrix p p ℝ) : (stokesMatrixForms Ω φ ψ C).pressureMass.PosDef := by
  let _ := Fintype.ofFinite v
  let _ := Fintype.ofFinite p
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    exact real_inner_comm (ψ i : StokesPressure Ω) (ψ j : StokesPressure Ω)
  · intro q hq
    have hψ : (ψ.equivFun.symm q : StokesPressure Ω) ≠ 0 := by
      intro h
      apply hq
      apply ψ.equivFun.symm.injective
      exact Subtype.ext (by simpa using h)
    change 0 < q ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).pressureMass *ᵥ q)
    rw [(stokesMatrixForms_quadratic Ω φ ψ C 0 q).2]
    exact pow_pos (norm_pos_iff.mpr hψ) 2

end MatrixForms

/-- The ordinary pressure Schur operator $BA^{-1}B^T$. -/
noncomputable def stokesPressureSchur (A : Matrix v v ℝ) (B : Matrix p v ℝ) : Matrix p p ℝ :=
  B * A⁻¹ * Bᵀ

/-- The velocity-side Schur operator $B^TQ^{-1}B$. -/
noncomputable def stokesVelocitySchur (B : Matrix p v ℝ) (Q : Matrix p p ℝ) : Matrix v v ℝ :=
  Bᵀ * Q⁻¹ * B

/-- The positive-sign pressure Schur operator in the stabilized equations (3.177). -/
noncomputable def stokesStabilizedSchur (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (C : Matrix p p ℝ) : Matrix p p ℝ :=
  stokesPressureSchur A B + C

omit [DecidableEq v] [DecidableEq p] in
private theorem dotProduct_mulVec_eq_transpose_dot (B : Matrix p v ℝ) (q : p → ℝ) (x : v → ℝ) :
    q ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ q) ⬝ᵥ x := by
  rw [dotProduct_mulVec]
  conv_lhs => rw [← show Bᵀᵀ = B from transpose_transpose B, vecMul_transpose]

omit [Fintype p] [DecidableEq p] in
/-- The negative of the conventional Schur complement of the velocity block. -/
theorem stokesStabilizedSchur_eq_neg_schurComplement (A : Matrix v v ℝ)
    (B : Matrix p v ℝ) (C : Matrix p p ℝ) :
    stokesStabilizedSchur A B C =
      -(fromBlocks A Bᵀ B (-C)).schurComplement := by
  rw [schurComplement_fromBlocks, stokesStabilizedSchur, stokesPressureSchur]
  abel

omit [DecidableEq p] in
/-- The pressure Schur form is a Gram form in the inverse stiffness metric. -/
theorem stokesPressureSchur_quadratic (A : Matrix v v ℝ) (B : Matrix p v ℝ) (q : p → ℝ) :
    q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) =
      (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
  simp only [stokesPressureSchur, ← mulVec_mulVec]
  exact dotProduct_mulVec_eq_transpose_dot B q _

omit [Fintype p] [DecidableEq p] in
/-- The ordinary pressure Schur form is nonnegative for SPD velocity stiffness. -/
theorem stokesPressureSchur_posSemidef [Finite p] {A : Matrix v v ℝ}
    (hA : A.PosDef) (B : Matrix p v ℝ) :
    (stokesPressureSchur A B).PosSemidef := by
  let _ := Fintype.ofFinite p
  simpa [stokesPressureSchur] using hA.inv.posSemidef.conjTranspose_mul_mul_same Bᵀ

set_option maxHeartbeats 400000 in
-- Elaborating the change between matrix and Euclidean-space energies needs more heartbeats.
private theorem stokesWeightedAbsBound {A : Matrix v v ℝ} (hA : A.PosDef)
    (g x : v → ℝ) :
    |g ⬝ᵥ x| ≤ Real.sqrt (g ⬝ᵥ (A⁻¹ *ᵥ g)) * Real.sqrt (x ⬝ᵥ (A *ᵥ x)) := by
  let y := A⁻¹ *ᵥ g
  have hy : A *ᵥ y = g := by
    dsimp [y]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hc := hA.isSymmetricCoercive_toEuclideanLin.abs_energyInner_le
    (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  have he : y ⬝ᵥ g = g ⬝ᵥ (A⁻¹ *ᵥ g) := dotProduct_comm _ _
  simpa [energyInner, energyNorm, EuclideanSpace.inner_toLp_toLp,
    star_trivial, Real.norm_eq_abs, hy, he, dotProduct_comm x] using hc

omit [DecidableEq p] in
/-- The velocity maximization in (3.161)–(3.162). The maximum of the
stiffness-normalized divergence pairing is the square root of the pressure Schur form.
The quotient at the zero velocity is defined to be zero. -/
theorem stokesPressureSchur_isGreatest {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) (q : p → ℝ) :
    IsGreatest (Set.range fun x : v → ℝ => |q ⬝ᵥ (B *ᵥ x)| / Real.sqrt (x ⬝ᵥ (A *ᵥ x)))
      (Real.sqrt (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q))) := by
  rw [stokesPressureSchur_quadratic]
  let g := Bᵀ *ᵥ q
  let y := A⁻¹ *ᵥ g
  have hy : A *ᵥ y = g := by
    dsimp [y]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  change IsGreatest _ (Real.sqrt (g ⬝ᵥ y))
  constructor
  · refine ⟨y, ?_⟩
    change |q ⬝ᵥ (B *ᵥ y)| / Real.sqrt (y ⬝ᵥ (A *ᵥ y)) = Real.sqrt (g ⬝ᵥ y)
    rw [dotProduct_mulVec_eq_transpose_dot B q y, hy, dotProduct_comm y g]
    have hgy : 0 ≤ g ⬝ᵥ y := by
      rw [← hy, dotProduct_comm]
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg y
    change |g ⬝ᵥ y| / Real.sqrt (g ⬝ᵥ y) = Real.sqrt (g ⬝ᵥ y)
    rw [abs_of_nonneg hgy]
    by_cases hz : Real.sqrt (g ⬝ᵥ y) = 0
    · simp [hz]
    · apply (div_eq_iff hz).2
      exact (Real.mul_self_sqrt hgy).symm
  · rintro _ ⟨x, rfl⟩
    change |q ⬝ᵥ (B *ᵥ x)| / Real.sqrt (x ⬝ᵥ (A *ᵥ x)) ≤ Real.sqrt (g ⬝ᵥ y)
    rw [dotProduct_mulVec_eq_transpose_dot B q x]
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
      exact (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2 (stokesWeightedAbsBound hA g x)

/-- The weighted inf–sup quotient at a fixed pressure vector. Positive pressure
mass supplies the denominator when the pressure vector is nonzero. -/
noncomputable def stokesWeightedInfSup (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (Q : Matrix p p ℝ) (q : p → ℝ) : ℝ :=
  (⨆ x : v → ℝ, |q ⬝ᵥ (B *ᵥ x)| / Real.sqrt (x ⬝ᵥ (A *ᵥ x))) /
    Real.sqrt (q ⬝ᵥ (Q *ᵥ q))

omit [DecidableEq p] in
/-- The fixed-pressure inf–sup quotient equals the square root of the Schur form
divided by the pressure mass norm, as in (3.162). -/
theorem stokesWeightedInfSup_eq {A : Matrix v v ℝ} (hA : A.PosDef) (B : Matrix p v ℝ)
    (Q : Matrix p p ℝ) (q : p → ℝ) :
    stokesWeightedInfSup A B Q q =
      Real.sqrt (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) / Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) := by
  unfold stokesWeightedInfSup
  rw [iSup, (stokesPressureSchur_isGreatest hA B q).csSup_eq]

private theorem nonneg_le_sqrt_div_iff {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hγ : 0 ≤ γ) : γ ≤ Real.sqrt a / Real.sqrt b ↔ γ ^ 2 * b ≤ a := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hb)]
  have h₁ : 0 ≤ γ * Real.sqrt b := mul_nonneg hγ (Real.sqrt_nonneg b)
  rw [← sq_le_sq₀ h₁ (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ha]

omit [DecidableEq p] in
/-- A discrete inf–sup bound on the chosen pressure test space is equivalent to
the corresponding quadratic-form bound. No pressure gauge is built into the matrices. -/
theorem stokesInfSup_iff_schurLowerBound {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {Q : Matrix p p ℝ} (hQ : Q.PosDef)
    (P : Submodule ℝ (p → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ q ∈ P, q ≠ 0 → γ ≤ stokesWeightedInfSup A B Q q) ↔
      ∀ q ∈ P, γ ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) := by
  have hq (q : p → ℝ) (hq : q ≠ 0) :
      γ ≤ stokesWeightedInfSup A B Q q ↔
        γ ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) := by
    rw [stokesWeightedInfSup_eq hA]
    exact nonneg_le_sqrt_div_iff
      (by simpa using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q)
      (by simpa using hQ.dotProduct_mulVec_pos hq) hγ
  exact ⟨fun h q hqP => if hq₀ : q = 0 then by simp [hq₀] else (hq q hq₀).mp (h q hqP hq₀),
    fun h q hqP hq₀ => (hq q hq₀).mpr (h q hqP)⟩

/-- The off-diagonal coupling matrix of the weighted singular-value pencil (3.158). -/
abbrev stokesCouplingMatrix (B : Matrix p v ℝ) : Matrix (v ⊕ p) (v ⊕ p) ℝ :=
  fromBlocks 0 Bᵀ B 0

/-- The weight matrix of the pencil (3.158). -/
abbrev stokesWeightMatrix (A : Matrix v v ℝ) (Q : Matrix p p ℝ) :
    Matrix (v ⊕ p) (v ⊕ p) ℝ := fromBlocks A 0 0 Q

omit [DecidableEq v] [DecidableEq p] in
private theorem stokesPencil_components (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (Q : Matrix p p ℝ) (σ : ℝ) (x : v → ℝ) (q : p → ℝ) :
    HasPencilEigenvector (stokesCouplingMatrix B) (stokesWeightMatrix A Q) σ (Sum.elim x q) ↔
      Sum.elim x q ≠ 0 ∧ Bᵀ *ᵥ q = σ • (A *ᵥ x) ∧ B *ᵥ x = σ • (Q *ᵥ q) := by
  have hs : σ • Sum.elim (A *ᵥ x) (Q *ᵥ q) =
      Sum.elim (σ • (A *ᵥ x)) (σ • (Q *ᵥ q)) := by
    funext i
    cases i <;> rfl
  simp [HasPencilEigenvector, stokesCouplingMatrix, stokesWeightMatrix,
    fromBlocks_mulVec, hs, Sum.elim_eq_iff]

omit [DecidableEq p] in
/-- Away from zero, the pressure equation of (3.158) is equivalent to the
pressure Schur pencil at $\sigma^2$. The velocity is uniquely reconstructed. -/
theorem stokesWeightedEigenvector_iff {A : Matrix v v ℝ} (hA : IsUnit A)
    (B : Matrix p v ℝ) (Q : Matrix p p ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : v → ℝ) (q : p → ℝ) :
    HasPencilEigenvector (stokesCouplingMatrix B) (stokesWeightMatrix A Q) σ (Sum.elim x q) ↔
      x = σ⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) ∧
      HasPencilEigenvector (stokesPressureSchur A B) Q (σ ^ 2) q := by
  have hdet := (isUnit_iff_isUnit_det A).mp hA
  have hS : stokesPressureSchur A B *ᵥ q = B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
    simp only [stokesPressureSchur, ← mulVec_mulVec]
  have hx : Bᵀ *ᵥ q = σ • (A *ᵥ x) ↔ x = σ⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
    constructor
    · intro h
      rw [h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, inv_smul_smul₀ hσ]
    · intro h
      rw [h, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, smul_inv_smul₀ hσ]
  rw [stokesPencil_components, hx, HasPencilEigenvector]
  constructor
  · rintro ⟨hn, hx, hq⟩
    refine ⟨hx, fun he => hn (by simp [hx, he]), ?_⟩
    have he := congrArg (σ • ·) hq
    rw [hx, mulVec_smul, smul_inv_smul₀ hσ, smul_smul, ← pow_two] at he
    exact hS.trans he
  · rintro ⟨hx, hn, hq⟩
    refine ⟨fun he => hn (funext fun i => congrFun he (Sum.inr i)), hx, ?_⟩
    rw [hx, mulVec_smul, ← hS, hq, pow_two, mul_smul, inv_smul_smul₀ hσ]

omit [DecidableEq v] [DecidableEq p] in
private theorem stokesWeightedEigenvector_swap (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (Q : Matrix p p ℝ) {σ : ℝ} {x : v → ℝ} {q : p → ℝ}
    (h : HasPencilEigenvector (stokesCouplingMatrix B) (stokesWeightMatrix A Q) σ (Sum.elim x q)) :
    HasPencilEigenvector (stokesCouplingMatrix Bᵀ) (stokesWeightMatrix Q A) σ (Sum.elim q x) := by
  rw [stokesPencil_components] at h ⊢
  refine ⟨fun hzero => h.1 ?_, by simpa only [transpose_transpose] using h.2.2, h.2.1⟩
  funext i
  cases i with
  | inl i => exact congrFun hzero (Sum.inr i)
  | inr i => exact congrFun hzero (Sum.inl i)

/-- The nonzero weighted coupling eigenvalues are the positive and negative
square roots of the positive pressure Schur eigenvalues. Their squares are also
the nonzero eigenvalues of the velocity-side Schur pencil. -/
theorem stokesWeightedSingularValues {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : IsUnit A) (hQ : IsUnit Q) (B : Matrix p v ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    σ ∈ pencilSpectrum (stokesCouplingMatrix B) (stokesWeightMatrix A Q) ↔
      σ ^ 2 ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧
      σ ^ 2 ∈ pencilSpectrum (stokesVelocitySchur B Q) A := by
  simp only [mem_pencilSpectrum_iff_exists]
  constructor
  · rintro ⟨z, hz⟩
    rw [← Sum.elim_comp_inl_inr z] at hz
    have hp := (stokesWeightedEigenvector_iff hA B Q hσ _ _).mp hz
    have hv := (stokesWeightedEigenvector_iff hQ Bᵀ A hσ _ _).mp
      (stokesWeightedEigenvector_swap A B Q hz)
    exact ⟨⟨_, hp.2⟩, ⟨_, by simpa only [stokesPressureSchur, stokesVelocitySchur,
      transpose_transpose] using hv.2⟩⟩
  · rintro ⟨⟨q, hq⟩, -⟩
    exact ⟨_, (stokesWeightedEigenvector_iff hA B Q hσ _ _).mpr ⟨rfl, hq⟩⟩

/-- The two Rayleigh quotients in (3.160) for a nonzero weighted singular mode. -/
theorem stokesWeightedEigenvector_rayleigh {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {x : v → ℝ} {q : p → ℝ}
    (h : HasPencilEigenvector (stokesCouplingMatrix B) (stokesWeightMatrix A Q) σ (Sum.elim x q)) :
    (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q)) = σ ^ 2 ∧
      (x ⬝ᵥ (stokesVelocitySchur B Q *ᵥ x)) / (x ⬝ᵥ (A *ᵥ x)) = σ ^ 2 := by
  have hq := ((stokesWeightedEigenvector_iff hA.isUnit B Q hσ x q).mp h).2
  have hx := ((stokesWeightedEigenvector_iff hQ.isUnit Bᵀ A hσ q x).mp
    (stokesWeightedEigenvector_swap A B Q h)).2
  have hx' : HasPencilEigenvector (stokesVelocitySchur B Q) A (σ ^ 2) x := by
    simpa only [stokesPressureSchur, stokesVelocitySchur, transpose_transpose] using hx
  constructor
  · have hp : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq.1
    apply (div_eq_iff hp.ne').2
    rw [hq.2, dotProduct_smul, smul_eq_mul]
  · have hp : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx'.1
    apply (div_eq_iff hp.ne').2
    rw [hx'.2, dotProduct_smul, smul_eq_mul]

/-- The algebraic sum-of-roots functional in (3.180) and (3.185). Mesh-uniform
stability would require a single lower bound for a family of such functionals. -/
noncomputable def stokesStabilizedInfSup (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (C : Matrix p p ℝ) (q : p → ℝ) : ℝ :=
  Real.sqrt (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) + Real.sqrt (q ⬝ᵥ (C *ᵥ q))

omit [DecidableEq p] in
private theorem stokesStabilizedSchur_quadratic (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (C : Matrix p p ℝ) (q : p → ℝ) :
    q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q) =
      q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) + q ⬝ᵥ (C *ᵥ q) := by
  rw [stokesStabilizedSchur, add_mulVec, dotProduct_add]

omit [DecidableEq p] in
/-- Pointwise comparison of the squared sum-of-roots functional and the stabilized
Rayleigh numerator. The factor two is an upper bound for the square, as in the
argument preceding (3.186). -/
theorem stabilizedSchurRayleigh {A : Matrix v v ℝ} (hA : A.PosDef) (B : Matrix p v ℝ)
    {C : Matrix p p ℝ} (hC : C.PosSemidef) (q : p → ℝ) :
    q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q) ≤ stokesStabilizedInfSup A B C q ^ 2 ∧
      stokesStabilizedInfSup A B C q ^ 2 ≤ 2 * (q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q)) := by
  rw [stokesStabilizedSchur_quadratic, stokesStabilizedInfSup]
  let a := q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)
  let b := q ⬝ᵥ (C *ᵥ q)
  change a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 ∧
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b)
  have ha : 0 ≤ a := by
    simpa [a] using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
  have hb : 0 ≤ b := by simpa [b] using hC.dotProduct_mulVec_nonneg q
  constructor
  · nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  · nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]

omit [DecidableEq p] in
/-- Equation (3.186) with the factor one half for a given sum-of-roots bound. -/
theorem stokesStabilizedSchur_lower_of_infSup {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {C Q : Matrix p p ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    {δ : ℝ} (hδ : 0 ≤ δ) (q : p → ℝ)
    (h : δ * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) ≤ stokesStabilizedInfSup A B C q) :
    (δ ^ 2 / 2) * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q) := by
  have hpos : 0 ≤ q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_nonneg q
  have hsq := pow_le_pow_left₀ (mul_nonneg hδ (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt hpos] at hsq
  linarith only [hsq.trans (stabilizedSchurRayleigh hA B hC q).2]

omit [DecidableEq p] in
/-- A squared Schur lower bound with constant $d^2$ gives the sum-of-roots
lower bound with constant $d$, without an extra factor. -/
theorem stokesStabilizedInfSup_lower_of_schur {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {C Q : Matrix p p ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    (d : ℝ) (q : p → ℝ)
    (h : d ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q)) :
    d * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) ≤ stokesStabilizedInfSup A B C q := by
  have hpos : 0 ≤ q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_nonneg q
  have hs : 0 ≤ stokesStabilizedInfSup A B C q :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_of_abs_le ?_
  rw [← sq_le_sq₀ (abs_nonneg _) hs, sq_abs, mul_pow, Real.sq_sqrt hpos]
  exact h.trans (stabilizedSchurRayleigh hA B hC q).1

omit [DecidableEq p] in
/-- The quadratic bounds behind (3.190)–(3.191), given the ordinary Schur
upper bound and a separate relative bound for stabilization. -/
theorem stokesStabilizedSchur_bounds {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {C Q : Matrix p p ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    {δ β Υ : ℝ} (hδ : 0 ≤ δ) (q : p → ℝ)
    (hlo : δ * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) ≤ stokesStabilizedInfSup A B C q)
    (hS : q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) ≤ β * (q ⬝ᵥ (Q *ᵥ q)))
    (hCU : q ⬝ᵥ (C *ᵥ q) ≤ Υ * (q ⬝ᵥ (Q *ᵥ q))) :
    (δ ^ 2 / 2) * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q) ∧
      q ⬝ᵥ (stokesStabilizedSchur A B C *ᵥ q) ≤ (β + Υ) * (q ⬝ᵥ (Q *ᵥ q)) := by
  refine ⟨stokesStabilizedSchur_lower_of_infSup hA B hC hQ hδ q hlo, ?_⟩
  rw [stokesStabilizedSchur_quadratic, add_mul]
  exact add_le_add hS hCU

omit [DecidableEq p] in
/-- The algebraic pressure gauge is the $Q$-orthogonal complement of the entire
Schur kernel. -/
def stokesSchurGauge (S Q : Matrix p p ℝ) : Submodule ℝ (p → ℝ) :=
  ⨅ k : LinearMap.ker S.mulVecLin,
    LinearMap.ker ((dotProductBilin ℝ ℝ (k : p → ℝ)).comp Q.mulVecLin)

omit [DecidableEq p] in
theorem mem_stokesSchurGauge (S Q : Matrix p p ℝ) (q : p → ℝ) :
    q ∈ stokesSchurGauge S Q ↔
      ∀ k : p → ℝ, S *ᵥ k = 0 → k ⬝ᵥ (Q *ᵥ q) = 0 := by
  rw [stokesSchurGauge, Submodule.mem_iInf]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.property⟩

omit [DecidableEq p] in
/-- A nonzero eigenvalue of a symmetric Schur pencil has its eigenvectors in the
full algebraic pressure gauge. -/
theorem stokesEigenvector_mem_schurGauge {S Q : Matrix p p ℝ} (hS : S.IsSymm) {μ : ℝ}
    (hμ : μ ≠ 0) {q : p → ℝ} (hq : HasPencilEigenvector S Q μ q) :
    q ∈ stokesSchurGauge S Q := by
  refine (mem_stokesSchurGauge S Q q).mpr fun k hk => ?_
  have hz : k ⬝ᵥ (S *ᵥ q) = 0 := by
    rw [dotProduct_mulVec_eq_transpose_dot, hS.eq, hk, zero_dotProduct]
  rw [hq.2, dotProduct_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hμ

/-- Quadratic bounds on the full algebraic gauge bound every nonzero eigenvalue
of the symmetric Schur pencil with a positive definite pressure mass. -/
theorem stokesSchur_pencilSpectrum_bounds {S Q : Matrix p p ℝ}
    (hS : S.IsSymm) (hQ : Q.PosDef) {a b μ : ℝ} (hμ : μ ≠ 0)
    (h : μ ∈ pencilSpectrum S Q)
    (hbounds : ∀ q ∈ stokesSchurGauge S Q,
      a * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
        q ⬝ᵥ (S *ᵥ q) ≤ b * (q ⬝ᵥ (Q *ᵥ q))) :
    a ≤ μ ∧ μ ≤ b := by
  obtain ⟨q, hq⟩ := (mem_pencilSpectrum_iff_exists S Q μ).mp h
  have hpos : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq.1
  obtain ⟨hlo, hhi⟩ := hbounds q (stokesEigenvector_mem_schurGauge hS hμ hq)
  rw [hq.2, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hpos, le_of_mul_le_mul_right hhi hpos⟩

/-- A sum-of-roots lower bound and two mass-relative upper bounds give an
interval containing every nonzero stabilized pressure eigenvalue. -/
theorem stokesStabilized_pencilSpectrum_bounds {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {C Q : Matrix p p ℝ} (hC : C.PosSemidef) (hQ : Q.PosDef)
    {δ β Υ μ : ℝ} (hδ : 0 ≤ δ) (hμ : μ ≠ 0)
    (h : μ ∈ pencilSpectrum (stokesStabilizedSchur A B C) Q)
    (hlo : ∀ q ∈ stokesSchurGauge (stokesStabilizedSchur A B C) Q,
      δ * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) ≤ stokesStabilizedInfSup A B C q)
    (hS : ∀ q, q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) ≤ β * (q ⬝ᵥ (Q *ᵥ q)))
    (hCU : ∀ q, q ⬝ᵥ (C *ᵥ q) ≤ Υ * (q ⬝ᵥ (Q *ᵥ q))) :
    δ ^ 2 / 2 ≤ μ ∧ μ ≤ β + Υ := by
  have hsymm : (stokesStabilizedSchur A B C).IsSymm :=
    ((stokesPressureSchur_posSemidef hA B).add hC).1.isSymm
  exact stokesSchur_pencilSpectrum_bounds hsymm hQ hμ h fun q hq =>
    stokesStabilizedSchur_bounds hA B hC hQ.posSemidef hδ q (hlo q hq) (hS q) (hCU q)

end ElmanSilvesterWathen.Chapter03
