/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1ProjectionMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03

/-!
# Enclosed fitted equal-order Oseen and Newton systems

The physical cell-average projection gives the pressure block of (8.50)
of [elman2014finite]. For an accretive velocity block, Proposition 8.1
identifies the full null vectors as constant pressure modes. Imposing zero
volume mean on the pressure gives a unique solution for each gauged load.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I n m : Type*} [Fintype I] [Fintype n] [Fintype m]
variable (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
variable (hI : M.triangulation.InteriorEdgesSubset)

local notation "X" => stokesRectangleQ1VelocityTestSpace M R hI
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

variable (E : NavierStokesL4Embedding Ω)
variable (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))

/-- The physical fitted version of (8.50), using a frozen wind in the
transport term and a second wind in the Newton derivative. -/
def stokesFittedQ1Q1Linearization {presSpace : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ presSpace) (z w : U) (ν : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let K := stokesFittedQ1Q1Matrices M φ ψ
  stabilizedNewtonMatrix ν K.velocity (vectorConvectionMatrix Ω E φ z)
    (newtonDerivativeMatrix Ω E φ w) K.divergence K.stabilization

omit [Fintype n] [Fintype m] in
/-- With a zero second wind, the physical linearization is the fitted
Oseen matrix in (8.50). -/
theorem stokesFittedQ1Q1Linearization_zeroSecondWind
    {presSpace : Submodule ℝ (StokesPressure Ω)} (ψ : Basis m ℝ presSpace) (z : U) (ν : ℝ) :
    let K := stokesFittedQ1Q1Matrices M φ ψ
    stokesFittedQ1Q1Linearization M R hI E φ ψ z 0 ν =
      stabilizedOseenMatrix ν K.velocity (vectorConvectionMatrix Ω E φ z)
        K.divergence K.stabilization := by
  have hw : newtonDerivativeMatrix Ω E φ (0 : U) = 0 := by
    ext i j
    change navierStokesConvection Ω E (φ j) 0 (φ i) = 0
    simp
  simp only [stokesFittedQ1Q1Linearization, stabilizedNewtonMatrix, hw, add_zero]

/-- With zero winds, rescaling pressure and momentum load by the viscosity
gives exactly the fitted pressure-projected Stokes system (3.95). -/
theorem stokesFittedQ1Q1Linearization_zeroWind_stokes
    {presSpace : Submodule ℝ (StokesPressure Ω)} (ψ : Basis m ℝ presSpace)
    {ν : ℝ} (hν : ν ≠ 0) (u f : n → ℝ) (q g : m → ℝ) :
    let K := stokesFittedQ1Q1Matrices M φ ψ
    stokesFittedQ1Q1Linearization M R hI E φ ψ 0 0 ν *ᵥ Sum.elim u (ν • q) =
      Sum.elim (ν • f) g ↔
      fromBlocks K.velocity K.divergenceᵀ K.divergence (-K.stabilization) *ᵥ
        Sum.elim u q = Sum.elim f g := by
  intro K
  have hN : vectorConvectionMatrix Ω E φ (0 : U) = 0 := by
    ext i j
    change navierStokesConvection Ω E 0 (φ j) (φ i) = 0
    simp
  rw [stokesFittedQ1Q1Linearization_zeroSecondWind, hN]
  exact stabilizedOseen_zeroWind_stokes hν K.velocity K.divergence K.stabilization u f q g

private theorem accretive_block_null_iff (F : Matrix n n ℝ) (B : Matrix m n ℝ)
    {C : Matrix m m ℝ} (hC : C.PosSemidef)
    (hF : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x)) (u : n → ℝ) (q : m → ℝ) :
    fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim u q = 0 ↔
      u = 0 ∧ C *ᵥ q = 0 ∧ Bᵀ *ᵥ q = 0 := by
  classical
  have h0 : Sum.elim (0 : n → ℝ) (0 : m → ℝ) = 0 := by
    funext i
    cases i <;> rfl
  have hrows :
      fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim u q = 0 ↔
        F *ᵥ u + Bᵀ *ᵥ q = 0 ∧ B *ᵥ u + -(C *ᵥ q) = 0 := by
    rw [← h0]
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_eq_iff, neg_mulVec]
  constructor
  · intro h
    have hu := ((proposition_8_1 F B hC hF u q).mp h).1
    obtain ⟨hm, hp⟩ := hrows.mp h
    simp only [hu, mulVec_zero, zero_add, neg_eq_zero] at hm hp
    exact ⟨hu, hp, hm⟩
  · rintro ⟨hu, hp, hm⟩
    exact hrows.mpr (by simp [hu, hp, hm])

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

omit [Fintype n] in
private theorem constantPressure_divergence_transpose [Finite n]
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R))
    (ψ : Basis m ℝ (stokesRectangleQ1PressureSpace M)) {q : m → ℝ} {t : ℝ}
    (hq : (ψ.equivFun.symm q : P) = t • stokesConstantPressure Ω) :
    (stokesFittedQ1Q1Matrices M φ ψ).divergenceᵀ *ᵥ q = 0 := by
  let K := stokesFittedQ1Q1Matrices M φ ψ
  let := Fintype.ofFinite n
  apply dotProduct_eq_zero
  intro x
  rw [dotProduct_comm, dotProduct_transpose_mulVec]
  change q ⬝ᵥ ((stokesMatrixForms Ω φ ψ K.stabilization).divergence *ᵥ x) = 0
  rw [stokesMatrixForms_divergence_pairing, hq, map_smul, smul_apply]
  let v := φ.equivFun.symm x
  have hv := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover v.property
  have hd := stokesDivergence_mem_meanZero_of_zeroBoundary ⟨(v : U), hv⟩
  have hz : stokesPressureForm Ω (stokesConstantPressure Ω) (v : U) = 0 :=
    (mem_stokesMeanZeroPressure_iff_inner Ω _).mp hd
  change -(t * stokesPressureForm Ω (stokesConstantPressure Ω) (v : U)) = 0
  rw [hz, mul_zero, neg_zero]

/-- Proposition 8.1 for the enclosed fitted equal-order pair. The full
homogeneous solution has zero velocity and an arbitrary physical constant
pressure when the velocity block is strictly accretive. -/
theorem stokesFittedQ1Q1Linearization_kernel (hΩ : IsConnected (Ω : Set V))
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R))
    (ψ : Basis m ℝ (stokesRectangleQ1PressureSpace M)) (z w : U) {ν : ℝ} (hν : 0 < ν)
    (hF : ∀ x : n → ℝ, x ≠ 0 →
      let A := (stokesFittedQ1Q1Matrices M φ ψ).velocity
      0 < x ⬝ᵥ ((ν • A + (vectorConvectionMatrix Ω E φ z +
        newtonDerivativeMatrix Ω E φ w)) *ᵥ x))
    (u : n → ℝ) (q : m → ℝ) :
    stokesFittedQ1Q1Linearization M R hI E φ ψ z w ν *ᵥ Sum.elim u q = 0 ↔
      u = 0 ∧ ∃ t : ℝ, (ψ.equivFun.symm q : P) = t • stokesConstantPressure Ω := by
  let K := stokesFittedQ1Q1Matrices M φ ψ
  let F := ν • K.velocity + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)
  have hC : (ν⁻¹ • K.stabilization).PosSemidef :=
    (stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ).smul (inv_nonneg.mpr hν.le)
  change fromBlocks F K.divergenceᵀ K.divergence (-(ν⁻¹ • K.stabilization)) *ᵥ
    Sum.elim u q = 0 ↔ _
  rw [accretive_block_null_iff F K.divergence hC hF, smul_mulVec,
    smul_eq_zero_iff_right (inv_ne_zero hν.ne')]
  change (u = 0 ∧ stokesFittedQ1Q1ProjectionMatrix M ψ *ᵥ q = 0 ∧
    K.divergenceᵀ *ᵥ q = 0) ↔ _
  rw [stokesFittedQ1Q1ProjectionMatrix_mulVec_eq_zero_iff M hΩ]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hu, t, ht⟩
    exact ⟨hu, ⟨t, ht⟩, constantPressure_divergence_transpose M R hI φ hcover ψ ht⟩

variable [DecidableEq n] [DecidableEq m]

/-- After imposing zero volume mean on pressure, strict velocity accretivity
makes the assembled fitted matrix invertible. -/
theorem stokesFittedQ1Q1Linearization_isUnit (hΩ : IsConnected (Ω : Set V))
    (ψ : Basis m ℝ (stokesRectangleQ1MeanZero M)) (z w : U) {ν : ℝ} (hν : 0 < ν)
    (hF : ∀ x : n → ℝ, x ≠ 0 →
      let A := (stokesFittedQ1Q1Matrices M φ ψ).velocity
      0 < x ⬝ᵥ ((ν • A + (vectorConvectionMatrix Ω E φ z +
        newtonDerivativeMatrix Ω E φ w)) *ᵥ x)) :
    IsUnit (stokesFittedQ1Q1Linearization M R hI E φ ψ z w ν) := by
  let K := stokesFittedQ1Q1Matrices M φ ψ
  let F := ν • K.velocity + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)
  let C := ν⁻¹ • K.stabilization
  have hC : C.PosDef :=
    (stokesFittedQ1Q1ProjectionMatrix_posDef M hΩ ψ).smul (inv_pos.mpr hν)
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective (fromBlocks F K.divergenceᵀ K.divergence (-C)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  let u := x ∘ Sum.inl
  let q := x ∘ Sum.inr
  have he : x = Sum.elim u q := by funext i; cases i <;> rfl
  change fromBlocks F K.divergenceᵀ K.divergence (-C) *ᵥ x = 0 at hx
  rw [he] at hx
  obtain ⟨hu, hp, _⟩ := (accretive_block_null_iff F K.divergence hC.posSemidef hF u q).mp hx
  have hq : q = 0 := hC.mulVec_injective (hp.trans (mulVec_zero C).symm)
  rw [he, hu, hq]
  funext i
  cases i <;> rfl

omit [DecidableEq n] [DecidableEq m] in
/-- Every right-hand side in the homogeneous velocity and volume-mean-zero
pressure test coordinates has a unique solution. -/
theorem stokesFittedQ1Q1Linearization_existsUnique (hΩ : IsConnected (Ω : Set V))
    (ψ : Basis m ℝ (stokesRectangleQ1MeanZero M)) (z w : U) {ν : ℝ} (hν : 0 < ν)
    (hF : ∀ x : n → ℝ, x ≠ 0 →
      let A := (stokesFittedQ1Q1Matrices M φ ψ).velocity
      0 < x ⬝ᵥ ((ν • A + (vectorConvectionMatrix Ω E φ z +
        newtonDerivativeMatrix Ω E φ w)) *ᵥ x))
    (rhs : n ⊕ m → ℝ) :
    ∃! x, stokesFittedQ1Q1Linearization M R hI E φ ψ z w ν *ᵥ x = rhs := by
  classical
  have h := stokesFittedQ1Q1Linearization_isUnit M R hI E φ hΩ ψ z w hν hF
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr h rhs
  exact ⟨x, hx, fun _ hy => mulVec_injective_iff_isUnit.mpr h (hy.trans hx.symm)⟩

end
end ElmanSilvesterWathen.Chapter08
