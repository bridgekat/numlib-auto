/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import Numlib.LinearAlgebra.Eigenspace.SymmetricPencil
import Numlib.Analysis.Matrix.SingularValues
import Numlib.LinearAlgebra.Matrix.Block.SchurComplement
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.Sobolev.Inequality.Korn

/-!
# Elman, Silvester and Wathen, Section 3.5: Matrix properties

The discrete velocity stiffness and pressure mass define the two weights in the Stokes
singular-value and inf–sup calculations. This section derives the Schur Rayleigh identities and
gives the stabilization bounds on a specified pressure test space.

The inverse-square-root whitening of (3.158) identifies the entire pencil root multiset with that of
an ordinary Hermitian dilation. The full pressure gauge gives the attained positive Rayleigh minimum
and the optimal inf–sup constant. Planar Sobolev divergence bounds give the assembled Schur upper
bounds, and pressure mass estimates imply the effective condition-number bound. This material
accompanies Chapter 3 of [elman2014finite].

## Deviations from the source

* Equations (3.162) and (3.164) use a specified pressure subspace. Enclosed flow requires a pressure
  gauge that removes the hydrostatic line. Orthogonality to the full algebraic Schur kernel controls
  the nonzero spectrum. Stability for the physical gauge also requires identification of that kernel
  with the hydrostatic line.
* The sum-of-roots constant in (3.185) gives a squared Schur lower bound with factor one half. The
  converse uses the square root of the Schur lower bound, so the two optimal constants satisfy
  inequalities.

The physical nodal stiffness bounds are in `Chapter03.PlanarStokesStiffness`.
`Chapter03.StokesDirichletSchurBounds` proves the assembled Dirichlet bounds in arbitrary dimension
and the mixed-boundary bounds from discrete stability. `Chapter03.StokesPressurePoisson` identifies
the velocity mass and conforming pressure Laplacian, relates them to the consistent pressure-Poisson
operator, and proves the upper bound using the vanishing normal velocity trace.

## Not formalized

* **Remark 3.31, spectral rates for fitted outlets.** The mesh-dependent pressure eigenvalue
  estimates require physical divergence-kernel and pressure-chain bounds.
* **Section 3.5, polynomial-degree-uniform stability.** The high-order mixed pairs require
  divergence lifts with bounds independent of degree.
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
    exact SesqForm.dotProduct_gramMatrix_mulVec_real (W := StokesVelocity Ω) (stokesVelocityForm Ω)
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
/-- A vector belongs to the Schur gauge exactly when it is $Q$-orthogonal to every vector in the
kernel of $S$. -/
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

section Whitening

open scoped MatrixOrder

private theorem stokesInvSqrt_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    let W := (CFC.sqrt M)⁻¹
    IsUnit W ∧ Wᵀ = W ∧ W * M * W = 1 ∧ W * W = M⁻¹ := by
  let R := CFC.sqrt M
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M
    (nonneg_iff_posSemidef.mpr hM.posSemidef)
  have hR : IsUnit R := isUnit_of_mul_isUnit_left (hRR ▸ hM.isUnit)
  have hRt : Rᵀ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isSymm.eq
  have hd := (isUnit_iff_isUnit_det R).mp hR
  change IsUnit R⁻¹ ∧ (R⁻¹)ᵀ = R⁻¹ ∧ R⁻¹ * M * R⁻¹ = 1 ∧ R⁻¹ * R⁻¹ = M⁻¹
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det R hd), ?_, ?_, ?_⟩
  · rw [transpose_nonsing_inv, hRt]
  · rw [← hRR, ← Matrix.mul_assoc R⁻¹ R R, nonsing_inv_mul _ hd, Matrix.one_mul,
      mul_nonsing_inv _ hd]
  · rw [← hRR, Matrix.mul_inv_rev]

/-- The ordinary divergence matrix after whitening the velocity stiffness
and pressure mass, with their positive definite inverse square roots. -/
noncomputable def stokesWhitenedDivergence (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (Q : Matrix p p ℝ) : Matrix p v ℝ :=
  (CFC.sqrt Q)⁻¹ * B * (CFC.sqrt A)⁻¹

omit [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p] in
/-- The weights in (3.158) form a positive definite block matrix. -/
theorem stokesWeightMatrix_posDef [Finite v] [Finite p] {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) : (stokesWeightMatrix A Q).PosDef := by
  let _ := Fintype.ofFinite v
  let _ := Fintype.ofFinite p
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hQ.1) ?_
  intro z hz
  let x := z ∘ Sum.inl
  let q := z ∘ Sum.inr
  have heq : z = Sum.elim x q := (Sum.elim_comp_inl_inr z).symm
  have hf : star z ⬝ᵥ (stokesWeightMatrix A Q *ᵥ z) =
      x ⬝ᵥ (A *ᵥ x) + q ⬝ᵥ (Q *ᵥ q) := by
    conv_lhs => rw [heq]
    simp [stokesWeightMatrix, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hf]
  by_cases hx : x = 0
  · have hq : q ≠ 0 := fun h => hz (by simp [heq, hx, h])
    have hp : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
    simpa [hx] using hp
  · have hp : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
    exact add_pos_of_pos_of_nonneg hp (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg q)

/-- Whiten the two blocks of (3.158) by one congruence. The transformed
coupling is the Hermitian dilation of the whitened divergence. -/
theorem stokesCoupling_whitened {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) :
    let W := stokesWeightMatrix (CFC.sqrt A)⁻¹ (CFC.sqrt Q)⁻¹
    star W * stokesWeightMatrix A Q * W = 1 ∧
      star W * stokesCouplingMatrix B * W = (stokesWhitenedDivergence A B Q).hermitianDilation := by
  obtain ⟨_, hAt, hAw, _⟩ := stokesInvSqrt_spec hA
  obtain ⟨_, hQt, hQw, _⟩ := stokesInvSqrt_spec hQ
  dsimp only at hAt hAw hQt hQw ⊢
  have hW : star (stokesWeightMatrix (CFC.sqrt A)⁻¹ (CFC.sqrt Q)⁻¹) =
      stokesWeightMatrix (CFC.sqrt A)⁻¹ (CFC.sqrt Q)⁻¹ := by
    rw [star_eq_conjTranspose]
    simp [stokesWeightMatrix, fromBlocks_transpose, hAt, hQt]
  rw [hW]
  constructor
  · simp [stokesWeightMatrix, fromBlocks_multiply, hAw, hQw, fromBlocks_one]
  · simp [stokesWeightMatrix, stokesCouplingMatrix, stokesWhitenedDivergence, hermitianDilation,
      fromBlocks_multiply, transpose_mul, hAt, hQt, Matrix.mul_assoc]

/-- The signed, ordered generalized eigenvalues of (3.158) are the ordinary
singular values of the whitened divergence and their negatives, padded
with zeros. The index accounts for repeated singular values and zeros. -/
theorem stokesWhitenedSingularValues {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) (i : Fin (Fintype.card (v ⊕ p))) :
    pencilEigenvalues (isHermitian_hermitianDilation B :
      (stokesCouplingMatrix B).IsHermitian) (stokesWeightMatrix_posDef hA hQ) i =
      (stokesWhitenedDivergence A B Q).sortedSingularValues i -
        (stokesWhitenedDivergence A B Q).sortedSingularValues (Fintype.card (v ⊕ p) - 1 - i) := by
  let W := stokesWeightMatrix (CFC.sqrt A)⁻¹ (CFC.sqrt Q)⁻¹
  obtain ⟨hweight, hcoupling⟩ := stokesCoupling_whitened hA hQ B
  have hW := pencilEigenvalues_eq_of_conj_eq_one
    (isHermitian_hermitianDilation B : (stokesCouplingMatrix B).IsHermitian)
    (stokesWeightMatrix_posDef hA hQ) (W := W) hweight
  rw [← hW]
  generalize_proofs h
  revert h
  rw [show star W * B.hermitianDilation * W =
      (stokesWhitenedDivergence A B Q).hermitianDilation from hcoupling]
  intro h
  exact h.eigenvalues₀_hermitianDilation i

/-- The ordinary pressure Gram matrix of the whitened divergence is the
whitened pressure Schur complement. -/
theorem stokesPressureSchur_whitened {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) :
    (CFC.sqrt Q)⁻¹ * stokesPressureSchur A B * (CFC.sqrt Q)⁻¹ =
      stokesWhitenedDivergence A B Q * (stokesWhitenedDivergence A B Q)ᵀ := by
  obtain ⟨_, hAt, _, hAs⟩ := stokesInvSqrt_spec hA
  obtain ⟨_, hQt, _, _⟩ := stokesInvSqrt_spec hQ
  rw [stokesWhitenedDivergence, transpose_mul, transpose_mul, hAt, hQt,
    stokesPressureSchur, ← hAs]
  simp only [Matrix.mul_assoc]

/-- Invertible whitening preserves rank. In particular the number of
positive and the number of negative modes in (3.158) are each the rank of
the original divergence matrix. -/
theorem stokesWhitenedDivergence_rank {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) :
    (stokesWhitenedDivergence A B Q).rank = B.rank := by
  obtain ⟨hAu, _, _, _⟩ := stokesInvSqrt_spec hA
  obtain ⟨hQu, _, _, _⟩ := stokesInvSqrt_spec hQ
  rw [stokesWhitenedDivergence,
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hAu),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hQu)]

/-- The sorted weighted coupling eigenvalue is positive in the first
`rank B` positions and negative in the last `rank B` positions. All middle
positions are zero, including when the divergence is the zero matrix. -/
theorem stokesWeightedEigenvalue_signs {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) (i : Fin (Fintype.card (v ⊕ p))) :
    let σ := pencilEigenvalues (isHermitian_hermitianDilation B :
      (stokesCouplingMatrix B).IsHermitian) (stokesWeightMatrix_posDef hA hQ) i
    (0 < σ ↔ (i : ℕ) < B.rank) ∧
      (σ < 0 ↔ Fintype.card (v ⊕ p) - 1 - (i : ℕ) < B.rank) := by
  dsimp only
  rw [stokesWhitenedSingularValues hA hQ]
  let D := stokesWhitenedDivergence A B Q
  let j := Fintype.card (v ⊕ p) - 1 - (i : ℕ)
  have hr := stokesWhitenedDivergence_rank hA hQ B
  have hsize : 2 * B.rank ≤ Fintype.card (v ⊕ p) := by
    rw [Fintype.card_sum]
    have hp := B.rank_le_card_height
    have hv := B.rank_le_card_width
    omega
  have hi := i.isLt
  have hzero (k : ℕ) : D.sortedSingularValues k = 0 ↔ B.rank ≤ k := by
    rw [D.sortedSingularValues_eq_zero_iff_rank_le, hr]
  have hpos (k : ℕ) : 0 < D.sortedSingularValues k ↔ k < B.rank := by
    rw [lt_iff_le_and_ne, and_iff_right (D.sortedSingularValues_nonneg k), ne_comm, ne_eq, hzero,
      not_le]
  change (0 < D.sortedSingularValues i - D.sortedSingularValues j ↔ (i : ℕ) < B.rank) ∧
    (D.sortedSingularValues i - D.sortedSingularValues j < 0 ↔ j < B.rank)
  constructor
  · constructor
    · intro h
      exact (hpos _).mp ((D.sortedSingularValues_nonneg j).trans_lt (sub_pos.mp h))
    · intro h
      have hj : B.rank ≤ j := by dsimp only [j]; omega
      rw [(hzero j).mpr hj, sub_zero]
      exact (hpos _).mpr h
  · constructor
    · intro h
      exact (hpos _).mp ((D.sortedSingularValues_nonneg i).trans_lt (sub_neg.mp h))
    · intro h
      have hj : B.rank ≤ (i : ℕ) := by dsimp only [j] at h; omega
      rw [(hzero _).mpr hj, zero_sub, neg_lt_zero]
      exact (hpos _).mpr h

end Whitening

section PressureModes

omit [DecidableEq p] in
private theorem stokesCongruence_dot {M H : Matrix p p ℝ} (x y : p → ℝ) :
    (M *ᵥ x) ⬝ᵥ (H *ᵥ (M *ᵥ y)) = x ⬝ᵥ ((Mᵀ * H * M) *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec_eq_transpose_dot Mᵀ, transpose_transpose]

private theorem stokesSchurGauge_lower {S Q : Matrix p p ℝ} (hS : S.PosSemidef) (hQ : Q.PosDef)
    {μ : ℝ} (hmin : ∀ t ∈ pencilSpectrum S Q, 0 < t → μ ≤ t)
    (q : p → ℝ) (hq : q ∈ stokesSchurGauge S Q) :
    μ * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
  obtain ⟨M, d, hM, hMQ, hMS, hd⟩ := exists_simultaneous_diagonalization hS.1 hQ
  have hcol (i : p) : HasPencilEigenvector S Q (d i) (M.col i) :=
    hasPencilEigenvector_col_of_conj_eq_diagonal hM hMQ hMS i
  have hMQ' : Mᵀ * Q * M = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hMQ
  have hMS' : Mᵀ * S * M = diagonal d := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq] using hMS
  let x := M⁻¹ *ᵥ q
  have hqx : q = M *ᵥ x := by
    rw [show M *ᵥ x = (M * M⁻¹) *ᵥ q from mulVec_mulVec _ _ _,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec]
  have hcoord (i : p) (hi : d i = 0) : x i = 0 := by
    have hk : S *ᵥ M.col i = 0 := by simpa [hi] using (hcol i).2
    have horth := (mem_stokesSchurGauge S Q q).mp hq (M.col i) hk
    have hx : Mᵀ *ᵥ (Q *ᵥ q) = x := by
      rw [hqx, mulVec_mulVec, mulVec_mulVec, hMQ', one_mulVec]
    have hi' := congrFun hx i
    change (M.col i) ⬝ᵥ (Q *ᵥ q) = x i at hi'
    exact hi'.symm.trans horth
  have hn (i : p) : 0 ≤ d i := by
    have hs : 0 ≤ M.col i ⬝ᵥ (S *ᵥ M.col i) := by
      simpa using hS.dotProduct_mulVec_nonneg (M.col i)
    have hp : 0 < M.col i ⬝ᵥ (Q *ᵥ M.col i) := by
      simpa using hQ.dotProduct_mulVec_pos (hcol i).1
    rw [(hcol i).2, dotProduct_smul, smul_eq_mul] at hs
    exact nonneg_of_mul_nonneg_left hs hp
  have hmass : q ⬝ᵥ (Q *ᵥ q) = ∑ i, x i ^ 2 := by
    rw [hqx, stokesCongruence_dot, hMQ', one_mulVec]
    simp [dotProduct, pow_two]
  have hschur : q ⬝ᵥ (S *ᵥ q) = ∑ i, d i * x i ^ 2 := by
    rw [hqx, stokesCongruence_dot, hMS']
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  rw [hmass, hschur, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : d i = 0
  · simp [hcoord i hz]
  · exact mul_le_mul_of_nonneg_right
      (hmin (d i) (by rw [hd]; exact ⟨i, rfl⟩) (lt_of_le_of_ne (hn i) (Ne.symm hz)))
      (sq_nonneg _)

/-- If the pressure Schur pencil has a positive mode, its least positive
eigenvalue is attained by a Rayleigh quotient on the entire pressure gauge. -/
theorem stokesSchurGauge_leastPositive {S Q : Matrix p p ℝ} (hS : S.PosSemidef) (hQ : Q.PosDef)
    (hpos : {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t}.Nonempty) :
    ∃ μ : ℝ, IsLeast {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t} μ ∧
      IsLeast {t : ℝ | ∃ q ∈ stokesSchurGauge S Q, q ≠ 0 ∧
        t = (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q))} μ := by
  obtain ⟨M, d, _, _, _, hd⟩ := exists_simultaneous_diagonalization hS.1 hQ
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
  let I := Finset.univ.filter fun i => 0 < d i
  have hI : I.Nonempty := by
    obtain ⟨t, ht, htpos⟩ := hpos
    rw [hd] at ht
    obtain ⟨i, rfl⟩ := ht
    exact ⟨i, by simp [I, htpos]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image I d hI
  have hi' : 0 < d i := (Finset.mem_filter.mp hi).2
  have hispec : d i ∈ pencilSpectrum S Q := by rw [hd]; exact ⟨i, rfl⟩
  have hleast : ∀ t ∈ pencilSpectrum S Q, 0 < t → d i ≤ t := by
    intro t ht htpos
    rw [hd] at ht
    obtain ⟨j, rfl⟩ := ht
    exact hmin j (by simp [I, htpos])
  obtain ⟨q, hq⟩ := (mem_pencilSpectrum_iff_exists S Q (d i)).mp hispec
  have hmass : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq.1
  refine ⟨d i, ⟨⟨hispec, hi'⟩, fun t ht => hleast t ht.1 ht.2⟩, ?_, ?_⟩
  · refine ⟨q, stokesEigenvector_mem_schurGauge hS.isSymm hi'.ne' hq, hq.1, ?_⟩
    rw [hq.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hmass.ne']
  · rintro _ ⟨z, hz, hz₀, rfl⟩
    have hden : 0 < z ⬝ᵥ (Q *ᵥ z) := by simpa using hQ.dotProduct_mulVec_pos hz₀
    exact (le_div_iff₀ hden).mpr (stokesSchurGauge_lower hS hQ hleast z hz)

/-- The least positive pressure Schur eigenvalue is the square of the
optimal inf–sup constant on the full pressure gauge. This assertion
requires a positive Schur mode, so the pressure minimization is nonempty. -/
theorem stokesSchurGauge_optimalInfSup {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {Q : Matrix p p ℝ} (hQ : Q.PosDef)
    (hpos : {t : ℝ | t ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < t}.Nonempty) :
    ∃ μ : ℝ, IsLeast {t : ℝ | t ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < t} μ ∧
      IsLeast {g : ℝ | ∃ q ∈ stokesSchurGauge (stokesPressureSchur A B) Q,
        q ≠ 0 ∧ g = stokesWeightedInfSup A B Q q} (Real.sqrt μ) := by
  obtain ⟨μ, hμ, hray⟩ := stokesSchurGauge_leastPositive
    (stokesPressureSchur_posSemidef hA B) hQ hpos
  refine ⟨μ, hμ, ?_, ?_⟩
  · obtain ⟨q, hq, hq₀, hqr⟩ := hray.1
    have hn := (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
    exact ⟨q, hq, hq₀, by rw [hqr, Real.sqrt_div (by simpa using hn), stokesWeightedInfSup_eq hA]⟩
  · rintro _ ⟨q, hq, hq₀, rfl⟩
    have hn := (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
    have hr := hray.2 ⟨q, hq, hq₀, rfl⟩
    have hs := Real.sqrt_le_sqrt hr
    rwa [Real.sqrt_div (by simpa using hn), ← stokesWeightedInfSup_eq hA] at hs

end PressureModes

section ComponentScaling

open Module TopologicalSpace

omit [Fintype v] [DecidableEq v] in
/-- **Equation (3.156)** of [elman2014finite]. In a planar component basis
made from the same scalar shapes in both components, the velocity stiffness
has two identical scalar Dirichlet blocks. -/
theorem stokesComponentStiffness (Ω : Opens (FlowSpace 2))
    {X : Submodule ℝ (StokesVelocity Ω)} (φ : Basis (v ⊕ v) ℝ X)
    (ψ : v → SobolevEuclidean 2 1 2 Ω)
    (h₀ : ∀ i, (φ (Sum.inl i) : StokesVelocity Ω) = PiLp.single 2 0 (ψ i))
    (h₁ : ∀ i, (φ (Sum.inr i) : StokesVelocity Ω) = PiLp.single 2 1 (ψ i)) :
    mixedStokesStiffness Ω φ =
      fromBlocks (fun i j => Elliptic.dirichletForm Ω (ψ j) (ψ i)) 0 0
        (fun i j => Elliptic.dirichletForm Ω (ψ j) (ψ i)) := by
  ext i j
  cases i <;> cases j <;>
    simp [mixedStokesStiffness, stokesVelocityForm_apply, h₀, h₁, Fin.sum_univ_two,
      PiLp.single_apply, Matrix.fromBlocks]

omit [DecidableEq v] in
/-- The coefficient bound in (3.157) passes from the scalar stiffness to
the repeated component block with the same constants. The scalar mesh
estimates are inputs. -/
theorem stokesComponentStiffness_scaling (K : Matrix v v ℝ) {a b : ℝ}
    (hlo : ∀ x : v → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (K *ᵥ x))
    (hhi : ∀ x : v → ℝ, x ⬝ᵥ (K *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (z : v ⊕ v → ℝ) :
    a * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((fromBlocks K 0 0 K) *ᵥ z) ∧
      z ⬝ᵥ ((fromBlocks K 0 0 K) *ᵥ z) ≤ b * (z ⬝ᵥ z) := by
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
  have hnorm : z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y := by
    conv_lhs => rw [hz]
    simp [dotProduct, Fintype.sum_sum_type]
  have hf : z ⬝ᵥ ((fromBlocks K 0 0 K) *ᵥ z) = x ⬝ᵥ (K *ᵥ x) + y ⬝ᵥ (K *ᵥ y) := by
    conv_lhs => rw [hz]
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hnorm, hf, mul_add, mul_add]
  exact ⟨add_le_add (hlo x) (hlo y), add_le_add (hhi x) (hhi y)⟩

end ComponentScaling

section SchurBounds

omit [DecidableEq p] in
/-- The divergence pairing estimate in (3.166)–(3.168) transfers to a
Schur upper bound, with the divergence bound squared. -/
theorem stokesPressureSchur_upper_of_coupling_bound {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {Q : Matrix p p ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ (x : v → ℝ) (q : p → ℝ),
      |q ⬝ᵥ (B *ᵥ x)| ≤ β * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) * Real.sqrt (x ⬝ᵥ (A *ᵥ x)))
    (q : p → ℝ) (hq : 0 ≤ q ⬝ᵥ (Q *ᵥ q)) :
    q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) ≤ β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) := by
  obtain ⟨x, hx⟩ := (stokesPressureSchur_isGreatest hA B q).1
  have hs : Real.sqrt (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) ≤
      β * Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) := by
    rw [← hx]
    by_cases hx₀ : x = 0
    · simp only [hx₀, mulVec_zero, dotProduct_zero, abs_zero, zero_div]
      exact mul_nonneg hβ (Real.sqrt_nonneg _)
    · have hp : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx₀
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr (hB x q)
  have hs' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hS : 0 ≤ q ⬝ᵥ (stokesPressureSchur A B *ᵥ q) := by
    simpa using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
  rwa [Real.sq_sqrt hS, mul_pow, Real.sq_sqrt hq] at hs'

omit [DecidableEq p] in
/-- **Equation (3.164)** of [elman2014finite], as a matrix implication.
The discrete inf–sup lower bound and a unit divergence pairing bound
give the gauged Schur Rayleigh interval. -/
theorem stokesSchurRayleigh_of_divergence_bound {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {Q : Matrix p p ℝ} (hQ : Q.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlo : ∀ q ∈ stokesSchurGauge (stokesPressureSchur A B) Q,
      q ≠ 0 → γ ≤ stokesWeightedInfSup A B Q q)
    (hdiv : ∀ (x : v → ℝ) (q : p → ℝ),
      |q ⬝ᵥ (B *ᵥ x)| ≤ Real.sqrt (q ⬝ᵥ (Q *ᵥ q)) * Real.sqrt (x ⬝ᵥ (A *ᵥ x)))
    (q : p → ℝ) (hq : q ∈ stokesSchurGauge (stokesPressureSchur A B) Q) (hq₀ : q ≠ 0) :
    γ ^ 2 ≤ (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q)) ∧
      (q ⬝ᵥ (stokesPressureSchur A B *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q)) ≤ 1 := by
  have hmass : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq₀
  refine ⟨(le_div_iff₀ hmass).mpr ?_, (div_le_iff₀ hmass).mpr ?_⟩
  · exact (stokesInfSup_iff_schurLowerBound hA B hQ _ hγ).mp hlo q hq
  · simpa using stokesPressureSchur_upper_of_coupling_bound hA B
      (β := 1) zero_le_one (fun x z => by simpa using hdiv x z) q hmass.le

end SchurBounds

section EffectiveSpectrum

omit [DecidableEq p] in
/-- The pressure Schur kernel is the transpose-divergence kernel. This
characterizes the algebraic kernel before identifying physical constants. -/
theorem stokesPressureSchur_mulVec_eq_zero_iff {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) (q : p → ℝ) :
    stokesPressureSchur A B *ᵥ q = 0 ↔ Bᵀ *ᵥ q = 0 := by
  constructor
  · intro h
    have hzero := stokesPressureSchur_quadratic A B q
    rw [h, dotProduct_zero] at hzero
    by_contra hg
    have hp : 0 < (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
      simpa using (hA.inv.dotProduct_mulVec_pos hg)
    exact hp.ne' hzero.symm
  · intro h
    simp only [stokesPressureSchur, ← mulVec_mulVec, h, mulVec_zero]

omit [DecidableEq v] in
/-- The velocity Schur kernel is the divergence kernel in the minimum
principle of (3.163). -/
theorem stokesVelocitySchur_mulVec_eq_zero_iff {Q : Matrix p p ℝ} (hQ : Q.PosDef)
    (B : Matrix p v ℝ) (x : v → ℝ) :
    stokesVelocitySchur B Q *ᵥ x = 0 ↔ B *ᵥ x = 0 := by
  simpa only [stokesPressureSchur, stokesVelocitySchur, transpose_transpose] using
    stokesPressureSchur_mulVec_eq_zero_iff hQ Bᵀ x

omit [DecidableEq p] in
/-- Every pressure has a representative in the full mass-orthogonal gauge
that differs from it by a Schur-kernel vector. -/
theorem stokesSchurGauge_exists_representative {S Q : Matrix p p ℝ}
    (hS : S.IsHermitian) (hQ : Q.PosDef) (q : p → ℝ) :
    ∃ z ∈ stokesSchurGauge S Q, S *ᵥ (q - z) = 0 := by
  classical
  obtain ⟨M, d, hM, hMQ, hMS, _⟩ := exists_simultaneous_diagonalization hS hQ
  have hMQ' : Mᵀ * Q * M = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hMQ
  have hMS' : Mᵀ * S * M = diagonal d := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq] using hMS
  have hMdet := (isUnit_iff_isUnit_det _).mp hM
  have hMt : Function.Injective (Mᵀ).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (by rwa [det_transpose]))
  have hexp (w : p → ℝ) : M *ᵥ (M⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hMdet, one_mulVec]
  have hcoord (w : p → ℝ) : Mᵀ *ᵥ (S *ᵥ (M *ᵥ w)) = diagonal d *ᵥ w := by
    rw [mulVec_mulVec, mulVec_mulVec, hMS']
  let x := M⁻¹ *ᵥ q
  let y : p → ℝ := fun i => if d i = 0 then 0 else x i
  refine ⟨M *ᵥ y, (mem_stokesSchurGauge S Q _).mpr ?_, ?_⟩
  · intro k hk
    let t := M⁻¹ *ᵥ k
    have ht : diagonal d *ᵥ t = 0 := by rw [← hcoord, show M *ᵥ t = k from hexp k, hk, mulVec_zero]
    rw [← show M *ᵥ t = k from hexp k, stokesCongruence_dot, hMQ', one_mulVec]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    have ht' : d i * t i = 0 := by simpa only [mulVec_diagonal, Pi.zero_apply] using congrFun ht i
    by_cases hi : d i = 0
    · simp [y, hi]
    · simp [mul_eq_zero.mp ht' |>.resolve_left hi]
  · apply hMt
    rw [mulVec_zero, ← show M *ᵥ x = q from hexp q, ← mulVec_sub, hcoord]
    ext i
    rw [mulVec_diagonal, Pi.sub_apply, Pi.zero_apply]
    by_cases hi : d i = 0 <;> simp [y, hi]

/-- The algebraic effective-spectrum estimate in Theorem 3.22.
A mass-orthogonal gauge representative has at least the Euclidean norm
of a nonzero Euclidean eigenvector with the same Schur image, so the
mass-relative bounds imply Euclidean eigenvalue bounds. -/
theorem stokesSchur_effectiveSpectrum_bounds {S Q : Matrix p p ℝ}
    (hS : S.IsHermitian) (hQ : Q.PosDef) {a b γ : ℝ}
    (ha : 0 ≤ a)
    (hlo : ∀ z ∈ stokesSchurGauge S Q, γ ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) ≤ z ⬝ᵥ (S *ᵥ z))
    (hhi : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQlo : ∀ z, a * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQhi : ∀ z, z ⬝ᵥ (Q *ᵥ z) ≤ b * (z ⬝ᵥ z))
    {μ : ℝ} (hμ : μ ≠ 0) (hm : μ ∈ pencilSpectrum S 1) :
    γ ^ 2 * a ≤ μ ∧ μ ≤ b := by
  obtain ⟨q, hq⟩ := (mem_pencilSpectrum_iff_exists S 1 μ).mp hm
  have hSq : S *ᵥ q = μ • q := by simpa only [one_mulVec] using hq.2
  have hn : 0 < q ⬝ᵥ q := by simpa using (PosDef.one.dotProduct_mulVec_pos hq.1)
  obtain ⟨z, hz, hker⟩ := stokesSchurGauge_exists_representative hS hQ q
  have horth := (mem_stokesSchurGauge S 1 q).mp
    (stokesEigenvector_mem_schurGauge hS.isSymm hμ hq) (q - z) hker
  rw [one_mulVec, sub_dotProduct] at horth
  have hqz : S *ᵥ q = S *ᵥ z := by rwa [mulVec_sub, sub_eq_zero] at hker
  have hform : z ⬝ᵥ (S *ᵥ z) = μ * (q ⬝ᵥ q) := by
    rw [← hqz, hSq, dotProduct_smul, smul_eq_mul]
    congr 1
    linarith only [horth]
  have hnorm : q ⬝ᵥ q ≤ z ⬝ᵥ z := by
    have hh : 0 ≤ (q - z) ⬝ᵥ (q - z) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg ((q - z) i)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q z] at hh
    linarith only [hh, horth]
  constructor
  · refine le_of_mul_le_mul_right ?_ hn
    calc
      (γ ^ 2 * a) * (q ⬝ᵥ q) ≤ (γ ^ 2 * a) * (z ⬝ᵥ z) :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg _) ha)
      _ = γ ^ 2 * (a * (z ⬝ᵥ z)) := mul_assoc _ _ _
      _ ≤ γ ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := mul_le_mul_of_nonneg_left (hQlo z) (sq_nonneg _)
      _ ≤ z ⬝ᵥ (S *ᵥ z) := hlo z hz
      _ = μ * (q ⬝ᵥ q) := hform
  · apply le_of_mul_le_mul_right _ hn
    have h := (hhi q).trans (hQhi q)
    rwa [hSq, dotProduct_smul, smul_eq_mul] at h

/-- With the planar mass scaling (3.165), the ratio of any two nonzero
Euclidean Schur eigenvalues is bounded by the effective condition-number
bound in Theorem 3.22. The denominator eigenvalue is positive by stability. -/
theorem stokesSchur_effectiveCondition_le {S Q : Matrix p p ℝ}
    (hS : S.IsHermitian) (hQ : Q.PosDef) {c C γ h : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hh : 0 < h)
    (hlo : ∀ z ∈ stokesSchurGauge S Q, γ ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) ≤ z ⬝ᵥ (S *ᵥ z))
    (hhi : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQlo : ∀ z, (c * h ^ 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQhi : ∀ z, z ⬝ᵥ (Q *ᵥ z) ≤ (C * h ^ 2) * (z ⬝ᵥ z))
    {μ₁ μ₂ : ℝ} (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0)
    (hm₁ : μ₁ ∈ pencilSpectrum S 1) (hm₂ : μ₂ ∈ pencilSpectrum S 1) :
    μ₂ / μ₁ ≤ C / (c * γ ^ 2) := by
  have ha : 0 < c * h ^ 2 := mul_pos hc (sq_pos_of_pos hh)
  have hg : 0 < γ ^ 2 * (c * h ^ 2) := mul_pos (sq_pos_of_pos hγ) ha
  have hb₁ := (stokesSchur_effectiveSpectrum_bounds hS hQ ha.le hlo hhi hQlo hQhi h₁ hm₁).1
  have hb₂ := (stokesSchur_effectiveSpectrum_bounds hS hQ ha.le hlo hhi hQlo hQhi h₂ hm₂).2
  have hm₁pos := hg.trans_le hb₁
  have hm₂pos := hg.trans_le
    (stokesSchur_effectiveSpectrum_bounds hS hQ ha.le hlo hhi hQlo hQhi h₂ hm₂).1
  calc
    μ₂ / μ₁ ≤ (C * h ^ 2) / (γ ^ 2 * (c * h ^ 2)) :=
      div_le_div₀ (hm₂pos.le.trans hb₂) hb₂ hg hb₁
    _ = C / (c * γ ^ 2) := by
      field_simp

end EffectiveSpectrum

section DivergenceEnergy

open TopologicalSpace
open SobolevMultiIndex

/-- The scalar weak curl of a planar velocity field. -/
noncomputable def stokesPlanarCurl (Ω : Opens (FlowSpace 2)) (u : StokesVelocity Ω) :
    StokesPressure Ω :=
  weakDeriv (u 1) (MultiIndexLE.single 0) - weakDeriv (u 0) (MultiIndexLE.single 1)

/-- **Equation (3.167)** of [elman2014finite]. On the componentwise
$H^1_0$ space the gradient pairing splits into divergence and curl pairings.
The cross terms cancel by weak integration by parts. -/
theorem stokesDirichlet_divergence_curl (Ω : Opens (FlowSpace 2)) (u w : StokesVelocity Ω)
    (hu : ∀ i, u i ∈ SobolevEuclideanZero 2 1 2 Ω)
    (hw : ∀ i, w i ∈ SobolevEuclideanZero 2 1 2 Ω) :
    stokesVelocityForm Ω u w =
      ⟪stokesDivergence Ω u, stokesDivergence Ω w⟫_ℝ +
        ⟪stokesPlanarCurl Ω u, stokesPlanarCurl Ω w⟫_ℝ := by
  have h₀ := SobolevEuclideanZero.inner_weakDeriv_single_comm (hu 0) (hw 1) 0 1
  have h₁ := SobolevEuclideanZero.inner_weakDeriv_single_comm (hu 1) (hw 0) 1 0
  simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_apply_inner, stokesDivergence_apply,
    stokesPlanarCurl, Fin.sum_univ_two, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  linarith only [h₀, h₁]

/-- **Equation (3.168)** of [elman2014finite]. The full homogeneous
Dirichlet condition yields the upper divergence constant one. -/
theorem stokesDirichlet_divergence_energy (Ω : Opens (FlowSpace 2)) (u : StokesVelocity Ω)
    (hu : ∀ i, u i ∈ SobolevEuclideanZero 2 1 2 Ω) :
    ‖stokesDivergence Ω u‖ ^ 2 ≤ stokesVelocityForm Ω u u := by
  rw [stokesDirichlet_divergence_curl Ω u u hu hu, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The planar squared divergence has the upper bound two times the
gradient energy without any boundary restriction, as used in (3.169). -/
theorem stokesDivergenceEnergyBounds (Ω : Opens (FlowSpace 2)) (u : StokesVelocity Ω) :
    ‖stokesDivergence Ω u‖ ^ 2 ≤ 2 * stokesVelocityForm Ω u u := by
  let a := weakDeriv (u 0) (MultiIndexLE.single 0)
  let d := weakDeriv (u 1) (MultiIndexLE.single 1)
  simp only [stokesDivergence_apply, stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq,
    Fin.sum_univ_two]
  have hnorm : ‖a + d‖ ^ 2 ≤ (‖a‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hcross : (‖a‖ + ‖d‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖d‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖a‖ - ‖d‖)]
  exact (hnorm.trans hcross).trans (by
    dsimp only [a, d]
    nlinarith only [sq_nonneg ‖weakDeriv (u 0) (MultiIndexLE.single 1)‖,
      sq_nonneg ‖weakDeriv (u 1) (MultiIndexLE.single 0)‖])

end DivergenceEnergy

section PencilRoots

open scoped MatrixOrder

private theorem stokesPencil_congruence_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K M Z : Matrix ι ι ℝ) (hZ : IsUnit Z) :
    (pencilPoly (star Z * K * Z) (star Z * M * Z)).roots = (pencilPoly K M).roots := by
  have hpoly : pencilPoly (star Z * K * Z) (star Z * M * Z) =
      Polynomial.C ((star Z).det * Z.det) * pencilPoly K M := by
    apply Polynomial.funext
    intro t
    rw [pencilPoly_eval, Polynomial.eval_mul, Polynomial.eval_C, pencilPoly_eval]
    have h : star Z * K * Z - t • (star Z * M * Z) = star Z * (K - t • M) * Z := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]
    rw [h, det_mul, det_mul]
    ring
  rw [hpoly, Polynomial.roots_C_mul]
  exact mul_ne_zero ((isUnit_iff_isUnit_det _).mp hZ.star).ne_zero
    ((isUnit_iff_isUnit_det _).mp hZ).ne_zero

/-- The characteristic polynomial of the weighted pencil has the same
root multiset as the ordinary dilation. Thus the ordered formula for the
whitened singular spectrum preserves algebraic multiplicity. -/
theorem stokesWeightedPencil_roots {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) :
    (pencilPoly (stokesCouplingMatrix B) (stokesWeightMatrix A Q)).roots =
      (stokesWhitenedDivergence A B Q).hermitianDilation.charpoly.roots := by
  let Z := stokesWeightMatrix (CFC.sqrt A)⁻¹ (CFC.sqrt Q)⁻¹
  obtain ⟨hweight, hcoupling⟩ := stokesCoupling_whitened hA hQ B
  have hZ : IsUnit Z := isUnit_of_mul_isUnit_right (hweight ▸ isUnit_one)
  rw [← stokesPencil_congruence_roots _ _ Z hZ, hweight, hcoupling, pencilPoly_one]
  have hs : (-1 : Polynomial ℝ) ^ Fintype.card (v ⊕ p) =
      Polynomial.C ((-1 : ℝ) ^ Fintype.card (v ⊕ p)) := by simp
  rw [hs, Polynomial.roots_C_mul]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end PencilRoots

/-- The positive spectra of the two weighted Schur pencils in (3.160)
coincide. The zero modes are governed by their respective kernels. -/
theorem stokesPositiveSchurSpectra_eq {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ) :
    {t : ℝ | t ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < t} =
      {t : ℝ | t ∈ pencilSpectrum (stokesVelocitySchur B Q) A ∧ 0 < t} := by
  ext μ
  change (μ ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < μ) ↔
    (μ ∈ pencilSpectrum (stokesVelocitySchur B Q) A ∧ 0 < μ)
  have transfer {Av : Matrix v v ℝ} {Qp : Matrix p p ℝ}
      (hAv : IsUnit Av) (hQp : IsUnit Qp) (D : Matrix p v ℝ) (hμ : 0 < μ)
      (hp : μ ∈ pencilSpectrum (stokesPressureSchur Av D) Qp) :
      μ ∈ pencilSpectrum (stokesVelocitySchur D Qp) Av := by
    have hs := (Real.sqrt_pos.mpr hμ).ne'
    have he := Real.sq_sqrt hμ.le
    obtain ⟨q, hq⟩ := (mem_pencilSpectrum_iff_exists _ _ μ).mp hp
    rw [← he] at hq
    have hz := (stokesWeightedEigenvector_iff hAv D Qp hs _ _).mpr ⟨rfl, hq⟩
    have hm : Real.sqrt μ ∈ pencilSpectrum (stokesCouplingMatrix D) (stokesWeightMatrix Av Qp) :=
      (mem_pencilSpectrum_iff_exists _ _ _).mpr ⟨_, hz⟩
    simpa only [he] using ((stokesWeightedSingularValues hAv hQp D hs).mp hm).2
  constructor
  · exact fun h => ⟨transfer hA.isUnit hQ.isUnit B h.2 h.1, h.2⟩
  · rintro ⟨h, hμ⟩
    have hs := (Real.sqrt_pos.mpr hμ).ne'
    have he := Real.sq_sqrt hμ.le
    obtain ⟨x, hx⟩ := (mem_pencilSpectrum_iff_exists _ _ μ).mp h
    have hx' : HasPencilEigenvector (stokesPressureSchur Q Bᵀ) A (Real.sqrt μ ^ 2) x := by
      simpa only [he, stokesPressureSchur, stokesVelocitySchur, transpose_transpose] using hx
    have hz := (stokesWeightedEigenvector_iff hQ.isUnit Bᵀ A hs _ _).mpr ⟨rfl, hx'⟩
    have hm : Real.sqrt μ ∈ pencilSpectrum (stokesCouplingMatrix Bᵀ) (stokesWeightMatrix Q A) :=
      (mem_pencilSpectrum_iff_exists _ _ _).mpr ⟨_, hz⟩
    exact ⟨by simpa only [he, stokesPressureSchur, stokesVelocitySchur, transpose_transpose] using
      ((stokesWeightedSingularValues hQ.isUnit hA.isUnit Bᵀ hs).mp hm).2, hμ⟩

section DivergenceAssembly

open Module TopologicalSpace

omit [DecidableEq v] [DecidableEq p] in
/-- The coefficient divergence pairing is the negative weak divergence
pairing of the represented velocity and pressure fields. -/
theorem stokesMatrixForms_divergence_pairing {n : ℕ} (Ω : Opens (FlowSpace n))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ) (x : v → ℝ) (q : p → ℝ) :
    q ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).divergence *ᵥ x) =
      -stokesPressureForm Ω (ψ.equivFun.symm q) (φ.equivFun.symm x) := by
  rw [coe_stokesBasisSum ψ, coe_stokesBasisSum φ]
  simp only [stokesMatrixForms, mixedStokesDivergence, dotProduct, mulVec, map_sum,
    map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 400000 in
-- The coefficient vectors are expanded in the velocity and pressure Sobolev subspaces.
omit [DecidableEq v] [DecidableEq p] in
/-- The velocity divergence estimate gives the coefficient bound used in
the Schur proof. Its multiplier is the square root of the energy constant. -/
theorem stokesMatrixForms_divergence_bound {n : ℕ} (Ω : Opens (FlowSpace n))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hdiv : ∀ u : X, ‖stokesDivergence Ω u‖ ^ 2 ≤ β ^ 2 * stokesVelocityForm Ω u u)
    (x : v → ℝ) (q : p → ℝ) :
    let M := stokesMatrixForms Ω φ ψ C
    |q ⬝ᵥ (M.divergence *ᵥ x)| ≤
      β * Real.sqrt (q ⬝ᵥ (M.pressureMass *ᵥ q)) * Real.sqrt (x ⬝ᵥ (M.velocity *ᵥ x)) := by
  dsimp only
  rw [stokesMatrixForms_divergence_pairing, abs_neg,
    (stokesMatrixForms_quadratic Ω φ ψ C x q).1, (stokesMatrixForms_quadratic Ω φ ψ C x q).2,
    Real.sqrt_sq (norm_nonneg (ψ.equivFun.symm q : StokesPressure Ω))]
  have hu : 0 ≤ stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x) :=
    stokesVelocityForm_self_nonneg Ω _
  have hb : ‖stokesDivergence Ω (φ.equivFun.symm x)‖ ≤
      β * Real.sqrt (stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hu]
    exact hdiv _
  calc
    _ ≤ ‖(ψ.equivFun.symm q : StokesPressure Ω)‖ * ‖stokesDivergence Ω (φ.equivFun.symm x)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖(ψ.equivFun.symm q : StokesPressure Ω)‖ *
        (β * Real.sqrt (stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x))) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

omit [DecidableEq p] in
/-- The planar full-Dirichlet upper bound of Theorem 3.22 for the assembled
matrices on a supplied conforming pair. -/
theorem stokesMatrixForms_schur_upper_dirichlet (Ω : Opens (FlowSpace 2))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 2 1 2 Ω)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef) (q : p → ℝ) :
    let M := stokesMatrixForms Ω φ ψ C
    q ⬝ᵥ (stokesPressureSchur M.velocity M.divergence *ᵥ q) ≤ q ⬝ᵥ (M.pressureMass *ᵥ q) := by
  let M := stokesMatrixForms Ω φ ψ C
  have hf := stokesMatrixForms_divergence_bound Ω φ ψ C (β := 1) zero_le_one
    (fun u => by simpa using stokesDirichlet_divergence_energy Ω u (hX u))
  have hq : 0 ≤ q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    rw [(stokesMatrixForms_quadratic Ω φ ψ C 0 q).2]
    positivity
  simpa using stokesPressureSchur_upper_of_coupling_bound hA M.divergence zero_le_one hf q hq

omit [DecidableEq p] in
/-- The planar Schur upper bound in Proposition 3.24 follows for assembled
matrices without a full Dirichlet hypothesis. -/
theorem stokesMatrixForms_schur_upper_planar (Ω : Opens (FlowSpace 2))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef) (q : p → ℝ) :
    let M := stokesMatrixForms Ω φ ψ C
    q ⬝ᵥ (stokesPressureSchur M.velocity M.divergence *ᵥ q) ≤ 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) := by
  let M := stokesMatrixForms Ω φ ψ C
  have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf := stokesMatrixForms_divergence_bound Ω φ ψ C (β := Real.sqrt 2) (Real.sqrt_nonneg _)
    (fun u => by simpa only [ht] using stokesDivergenceEnergyBounds Ω u)
  have hq : 0 ≤ q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    rw [(stokesMatrixForms_quadratic Ω φ ψ C 0 q).2]
    positivity
  simpa only [ht] using
    stokesPressureSchur_upper_of_coupling_bound hA M.divergence (Real.sqrt_nonneg _) hf q hq

omit [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p] in
/-- On a bounded planar domain the assembled componentwise homogeneous
Dirichlet stiffness is positive definite. -/
theorem stokesMatrixForms_velocity_posDef_of_zeroTrace [Finite v] [Finite p]
    (Ω : Opens (FlowSpace 2))
    (hΩ : Bornology.IsBounded (Ω : Set (FlowSpace 2)))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 2 1 2 Ω) :
    (stokesMatrixForms Ω φ ψ C).velocity.PosDef := by
  let _ := Fintype.ofFinite v
  let _ := Fintype.ofFinite p
  obtain ⟨a, ha, hcoer⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents (d := 1) hΩ X hX
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · ext i j
    exact stokesVelocityForm_symmetric Ω (φ i) (φ j)
  · intro x hx
    change 0 < x ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).velocity *ᵥ x)
    rw [(stokesMatrixForms_quadratic Ω φ ψ C x 0).1]
    have hx' : φ.equivFun.symm x ≠ 0 := by
      intro ht
      apply hx
      exact φ.equivFun.symm.injective (by simpa using ht)
    exact (mul_pos ha (pow_pos (norm_pos_iff.mpr hx') 2)).trans_le (hcoer _)

omit [DecidableEq p] in
/-- Theorem 3.22 on a supplied bounded-domain Dirichlet Galerkin pair.
The lower bound is the assumed discrete inf–sup on the Schur gauge. -/
theorem stokesMatrixForms_schurRayleigh_dirichlet (Ω : Opens (FlowSpace 2))
    (hΩ : Bornology.IsBounded (Ω : Set (FlowSpace 2)))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 2 1 2 Ω)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hlo : let M := stokesMatrixForms Ω φ ψ C
      ∀ q ∈ stokesSchurGauge (stokesPressureSchur M.velocity M.divergence) M.pressureMass,
        q ≠ 0 → γ ≤ stokesWeightedInfSup M.velocity M.divergence M.pressureMass q) :
    let M := stokesMatrixForms Ω φ ψ C
    ∀ q ∈ stokesSchurGauge (stokesPressureSchur M.velocity M.divergence) M.pressureMass,
      q ≠ 0 →
      γ ^ 2 ≤ (q ⬝ᵥ (stokesPressureSchur M.velocity M.divergence *ᵥ q)) /
      (q ⬝ᵥ (M.pressureMass *ᵥ q)) ∧
        (q ⬝ᵥ (stokesPressureSchur M.velocity M.divergence *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤
        1 := by
  let M := stokesMatrixForms Ω φ ψ C
  have hA := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hΩ φ ψ C hX
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ C
  refine stokesSchurRayleigh_of_divergence_bound hA M.divergence hQ hγ hlo ?_
  intro x q
  simpa using stokesMatrixForms_divergence_bound Ω φ ψ C (β := 1) zero_le_one
    (fun u => by simpa using stokesDirichlet_divergence_energy Ω u (hX u)) x q

end DivergenceAssembly

omit [DecidableEq p] in
/-- If the discrete divergence kills the supplied constant-pressure vector
and inf–sup is positive on its mass-orthogonal complement, the full
pressure Schur kernel is exactly the line spanned by that vector. -/
theorem stokesPressureSchur_kernel_eq_line {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) {Q : Matrix p p ℝ} (hQ : Q.PosDef)
    {c : p → ℝ} (hc : c ≠ 0) (hconst : Bᵀ *ᵥ c = 0)
    (hinfsup : ∀ q : p → ℝ, c ⬝ᵥ (Q *ᵥ q) = 0 → q ≠ 0 → 0 < stokesWeightedInfSup A B Q q)
    (q : p → ℝ) :
    stokesPressureSchur A B *ᵥ q = 0 ↔ ∃ a : ℝ, q = a • c := by
  have hSc := (stokesPressureSchur_mulVec_eq_zero_iff hA B c).mpr hconst
  constructor
  · intro hq
    have hp : 0 < c ⬝ᵥ (Q *ᵥ c) := by simpa using hQ.dotProduct_mulVec_pos hc
    let a := (c ⬝ᵥ (Q *ᵥ q)) / (c ⬝ᵥ (Q *ᵥ c))
    let r := q - a • c
    have hSr : stokesPressureSchur A B *ᵥ r = 0 := by
      simp only [r, mulVec_sub, mulVec_smul, hq, hSc, smul_zero, sub_zero]
    have horth : c ⬝ᵥ (Q *ᵥ r) = 0 := by
      simp only [r, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, a]
      rw [div_mul_cancel₀ _ hp.ne', sub_self]
    by_cases hr : r = 0
    · exact ⟨a, sub_eq_zero.mp hr⟩
    · have h := hinfsup r horth hr
      rw [stokesWeightedInfSup_eq hA, hSr, dotProduct_zero, Real.sqrt_zero, zero_div] at h
      exact False.elim ((lt_irrefl 0) h)
  · rintro ⟨a, rfl⟩
    rw [mulVec_smul, hSc, smul_zero]

omit [DecidableEq v] [DecidableEq p] in
/-- **Equation (3.159)** of [elman2014finite]. A nonzero weighted coupling
mode has equal velocity energy and pressure mass. -/
theorem stokesWeightedEigenvector_energy_eq
    (A : Matrix v v ℝ) (B : Matrix p v ℝ) (Q : Matrix p p ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {x : v → ℝ} {q : p → ℝ}
    (h : HasPencilEigenvector (stokesCouplingMatrix B) (stokesWeightMatrix A Q) σ (Sum.elim x q)) :
    x ⬝ᵥ (A *ᵥ x) = q ⬝ᵥ (Q *ᵥ q) := by
  obtain ⟨_, hx, hq⟩ := (stokesPencil_components A B Q σ x q).mp h
  have hb := dotProduct_mulVec_eq_transpose_dot B q x
  rw [hq, hx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (A *ᵥ x) x] at hb
  exact (mul_left_cancel₀ hσ hb).symm

/-- **Equation (3.163)** of [elman2014finite]. The velocity Rayleigh
minimum on the stiffness-orthogonal gauge equals the least positive
pressure Schur eigenvalue. -/
theorem stokesVelocitySchur_leastPositive {A : Matrix v v ℝ} {Q : Matrix p p ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix p v ℝ)
    (hpos : {t : ℝ | t ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < t}.Nonempty) :
    ∃ μ : ℝ, IsLeast {t : ℝ | t ∈ pencilSpectrum (stokesPressureSchur A B) Q ∧ 0 < t} μ ∧
      IsLeast {t : ℝ | ∃ x ∈ stokesSchurGauge (stokesVelocitySchur B Q) A, x ≠ 0 ∧
        t = (x ⬝ᵥ (stokesVelocitySchur B Q *ᵥ x)) / (x ⬝ᵥ (A *ᵥ x))} μ := by
  have hsame := stokesPositiveSchurSpectra_eq hA hQ B
  rw [hsame] at hpos ⊢
  have hS : (stokesVelocitySchur B Q).PosSemidef := by
    simpa only [stokesPressureSchur, stokesVelocitySchur, transpose_transpose] using
      stokesPressureSchur_posSemidef hQ Bᵀ
  exact stokesSchurGauge_leastPositive hS hA hpos

end ElmanSilvesterWathen.Chapter03
