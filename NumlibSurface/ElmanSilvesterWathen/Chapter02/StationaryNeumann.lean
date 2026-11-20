/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section03
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Stationary iteration on a Neumann system

The fixed space of the iteration is the null space of the stiffness matrix.
Stability on its quotient gives an invariant complementary space. The
characteristic polynomial records the fixed modes separately, and an SPD
splitting gives the weighted orthogonal complement.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Module

section StableComplement

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The fixed space of a stationary linear iteration. -/
def stationaryFixedSpace (G : Module.End ℝ V) : Submodule ℝ V :=
  LinearMap.ker (1 - G)

/-- The iteration induced on the quotient by its fixed space. -/
def stationaryFixedQuotient (G : Module.End ℝ V) :
    Module.End ℝ (V ⧸ stationaryFixedSpace G) :=
  let K := stationaryFixedSpace G
  K.mapQ K G (by
    intro x hx
    change (1 - G) x = 0 at hx
    have he : x = G x := sub_eq_zero.mp hx
    change (1 - G) (G x) = 0
    simpa only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] using congrArg G he)

/-- Applying the quotient iteration to a class is the class of the original
iterate. -/
@[simp] theorem stationaryFixedQuotient_mkQ (G : Module.End ℝ V) (x : V) :
    stationaryFixedQuotient G ((stationaryFixedSpace G).mkQ x) =
      (stationaryFixedSpace G).mkQ (G x) := rfl

private theorem range_one_sub_invariant (G : Module.End ℝ V) :
    ∀ x ∈ LinearMap.range (1 - G), G x ∈ LinearMap.range (1 - G) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨G x, ?_⟩
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]

/-- If eigenvalue one is absent on the quotient by the fixed space, the
range of $I-G$ is an invariant complement to the fixed space. -/
theorem stationaryFixedSpace_isCompl_range [FiniteDimensional ℝ V] (G : Module.End ℝ V)
    (hfix : ∀ x, stationaryFixedQuotient G x = x → x = 0) :
    IsCompl (stationaryFixedSpace G) (LinearMap.range (1 - G)) := by
  let K := stationaryFixedSpace G
  have hD : Disjoint K (LinearMap.range (1 - G)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hz ⟨x, rfl⟩
    have he : K.mkQ (G x) = K.mkQ x := by
      have hh : K.mkQ ((1 - G) x) = 0 := by
        apply LinearMap.mem_ker.mp
        rwa [K.ker_mkQ]
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero] at hh
      exact hh.symm
    have hq : K.mkQ x = 0 := hfix (K.mkQ x) (show K.mkQ (G x) = K.mkQ x from he)
    have hx : x ∈ K := by
      rw [← K.ker_mkQ]
      exact LinearMap.mem_ker.mpr hq
    exact LinearMap.mem_ker.mp hx
  apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr hD
  exact ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker (1 - G))).ge

private theorem quotientEquiv_intertwines (G : Module.End ℝ V)
    (h : IsCompl (stationaryFixedSpace G) (LinearMap.range (1 - G)))
    (x : V ⧸ stationaryFixedSpace G) :
    let K := stationaryFixedSpace G
    let S := LinearMap.range (1 - G)
    let e := K.quotientEquivOfIsCompl S h
    G (e x : V) = (e (stationaryFixedQuotient G x) : V) := by
  let K := stationaryFixedSpace G
  let S := LinearMap.range (1 - G)
  let e := K.quotientEquivOfIsCompl S h
  change G (e x : V) = (e (stationaryFixedQuotient G x) : V)
  let y : S := ⟨G (e x : V), range_one_sub_invariant G _ (e x).property⟩
  suffices he : y = e (stationaryFixedQuotient G x) by
    exact congrArg Subtype.val he
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change K.mkQ (G (e x : V)) = _
  rw [← stationaryFixedQuotient_mkQ]
  exact congrArg (stationaryFixedQuotient G) (e.symm_apply_apply x)

open Polynomial in
/-- The full characteristic polynomial factors into the fixed modes and
the quotient characteristic polynomial, even when the fixed modes are
part of a nontrivial Jordan chain. -/
theorem stationaryFixedQuotient_charpoly [FiniteDimensional ℝ V] (G : Module.End ℝ V) :
    G.charpoly = (X - 1) ^ finrank ℝ (stationaryFixedSpace G) *
      (stationaryFixedQuotient G).charpoly := by
  classical
  let K := stationaryFixedSpace G
  let Q := stationaryFixedQuotient G
  obtain ⟨S, hs⟩ := Submodule.exists_isCompl K
  let qEquiv := K.quotientEquivOfIsCompl S hs
  let e : (K × (V ⧸ K)) ≃ₗ[ℝ] V :=
    ((LinearEquiv.refl ℝ K).prodCongr qEquiv).trans (K.prodEquivOfIsCompl S hs)
  let F := e.symm.conj G
  have he (p : K × (V ⧸ K)) : e p = (p.1 : V) + (qEquiv p.2 : V) := rfl
  have hq (p : K × (V ⧸ K)) : K.mkQ (e p) = p.2 := by
    have hz : K.mkQ (p.1 : V) = 0 := LinearMap.mem_ker.mp (by
      rw [K.ker_mkQ]
      exact p.1.property)
    rw [he, map_add, hz, zero_add]
    exact Submodule.mk_quotientEquivOfIsCompl_apply hs p.2
  have hF (p : K × (V ⧸ K)) : e (F p) = G (e p) := by
    rw [show F p = e.symm (G (e p)) from rfl, LinearEquiv.apply_symm_apply]
  have hfixed (z : K) : F (z, 0) = (z, 0) := by
    apply e.injective
    rw [hF, he, map_zero, Submodule.coe_zero, add_zero]
    have hz := LinearMap.mem_ker.mp (show (z : V) ∈ LinearMap.ker (1 - G) from z.property)
    simpa only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] using (sub_eq_zero.mp hz).symm
  have hquotient (p : K × (V ⧸ K)) : (F p).2 = Q p.2 := by
    rw [← hq (F p), hF, ← hq p]
    rfl
  let bK := Module.finBasis ℝ K
  let bQ := Module.finBasis ℝ (V ⧸ K)
  let b := bK.prod bQ
  let M := LinearMap.toMatrix b b F
  let C := Matrix.of (fun (i : Fin (finrank ℝ K)) (j : Fin (finrank ℝ (V ⧸ K))) =>
    M (Sum.inl i) (Sum.inr j))
  have hM : M = fromBlocks 1 C 0 (LinearMap.toMatrix bQ bQ Q) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, b, LinearMap.toMatrix_apply, hfixed, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · rfl
    · simp [M, b, LinearMap.toMatrix_apply, hfixed]
    · simp [M, b, LinearMap.toMatrix_apply, hquotient]
  calc
    G.charpoly = F.charpoly := (e.symm.charpoly_conj G).symm
    _ = M.charpoly := (LinearMap.charpoly_toMatrix F b).symm
    _ = (X - 1) ^ finrank ℝ K * Q.charpoly := by
      rw [hM, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one, Fintype.card_fin,
        LinearMap.charpoly_toMatrix]

end StableComplement

section NeumannStationary

variable {n m : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private theorem one_sub_iteration_apply {A : Mat} (s : Stationary.Splitting A) (x : Vec) :
    (1 - toLin' s.iterationOperator : Module.End ℝ Vec) x = s.m⁻¹ *ᵥ (A *ᵥ x) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, Matrix.toLin'_apply,
    Stationary.Splitting.iterationOperator, ← Matrix.nonsing_inv_eq_ringInverse,
    sub_mulVec, one_mulVec, sub_sub_cancel, ← Matrix.mulVec_mulVec]

/-- The fixed space of the iteration is the physical null space of the
discrete Neumann operator. -/
theorem neumannStationary_fixedSpace {A : Mat} (s : Stationary.Splitting A) :
    stationaryFixedSpace (toLin' s.iterationOperator) = LinearMap.ker (toLin' A) := by
  ext x
  rw [stationaryFixedSpace, LinearMap.mem_ker, LinearMap.mem_ker, one_sub_iteration_apply]
  change s.m⁻¹ *ᵥ (A *ᵥ x) = 0 ↔ A *ᵥ x = 0
  have hm := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr s.isUnit)
  constructor
  · intro h
    exact hm (h.trans (Matrix.mulVec_zero s.m⁻¹).symm)
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- **Section 2.3** of [elman2014finite]. The spectral radius condition
on the quotient produces the stable invariant complement used by
`neumannStationary_converges`. The columns of $J$ span the range of
$I-G$, and the chosen quotient coordinates give its iteration matrix. -/
theorem neumannStationary_stableComplement_of_quotient_spectrum {A : Mat}
    (s : Stationary.Splitting A)
    (basis : Basis (Fin m) ℝ ((Fin n → ℝ) ⧸ stationaryFixedSpace (toLin' s.iterationOperator)))
    (hρ : let G := toLin' s.iterationOperator
      Matrix.complexSpectralRadius (LinearMap.toMatrix basis basis (stationaryFixedQuotient G)) < 1) :
    let G := toLin' s.iterationOperator
    let T := LinearMap.toMatrix basis basis (stationaryFixedQuotient G)
    ∃ J : Matrix (Fin n) (Fin m) ℝ, s.iterationOperator * J = J * T ∧
      LinearMap.range (toLin' J) = LinearMap.range (1 - G) ∧
      ∀ x : Vec, ∃ z : Vec, ∃ y : Fin m → ℝ, A *ᵥ z = 0 ∧ x = z + J *ᵥ y := by
  let G := toLin' s.iterationOperator
  let K := stationaryFixedSpace G
  let S := LinearMap.range (1 - G)
  let Q := stationaryFixedQuotient G
  let T := LinearMap.toMatrix basis basis Q
  change ∃ J : Matrix (Fin n) (Fin m) ℝ, s.iterationOperator * J = J * T ∧
    LinearMap.range (toLin' J) = S ∧
    ∀ x : Vec, ∃ z : Vec, ∃ y : Fin m → ℝ, A *ᵥ z = 0 ∧ x = z + J *ᵥ y
  have hT (x : Vec ⧸ K) : T *ᵥ basis.equivFun x = basis.equivFun (Q x) :=
    LinearMap.toMatrix_mulVec_repr basis basis Q x
  have hn : ∀ x, Q x = x → x = 0 := by
    intro x hx
    have hU := Matrix.isUnit_one_sub_of_complexSpectralRadius_lt_one hρ
    have hi := Matrix.mulVec_injective_iff_isUnit.mpr hU
    apply basis.equivFun.injective
    apply hi
    rw [map_zero, Matrix.mulVec_zero, sub_mulVec, one_mulVec, hT, hx, sub_self]
  have hc := stationaryFixedSpace_isCompl_range G hn
  let e := K.quotientEquivOfIsCompl S hc
  let Jₗ : (Fin m → ℝ) →ₗ[ℝ] Vec :=
    S.subtype.comp (e.toLinearMap.comp basis.equivFun.symm.toLinearMap)
  let J := LinearMap.toMatrix' Jₗ
  have hJ (y : Fin m → ℝ) : J *ᵥ y = (e (basis.equivFun.symm y) : Vec) :=
    LinearMap.toMatrix'_mulVec Jₗ y
  have he (x : Vec ⧸ K) : G (e x : Vec) = (e (Q x) : Vec) :=
    quotientEquiv_intertwines G hc x
  refine ⟨J, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hJ, hJ]
    change G (e (basis.equivFun.symm y) : Vec) = _
    have ht : T *ᵥ y = basis.equivFun (Q (basis.equivFun.symm y)) := by
      simpa only [LinearEquiv.apply_symm_apply] using hT (basis.equivFun.symm y)
    rw [he, ht, LinearEquiv.symm_apply_apply]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change J *ᵥ y ∈ S
      rw [hJ]
      exact (e _).property
    · intro hx
      let x' : S := ⟨x, hx⟩
      refine ⟨basis.equivFun (e.symm x'), ?_⟩
      change J *ᵥ _ = x
      rw [hJ, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  · intro x
    have hx : x ∈ K ⊔ S := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hx
    let w' : S := ⟨w, hw⟩
    refine ⟨z, basis.equivFun (e.symm w'), ?_, ?_⟩
    · change z ∈ LinearMap.ker (toLin' A)
      rwa [← neumannStationary_fixedSpace s]
    · rw [hJ, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      exact hzw.symm

/-- The quotient spectral-radius criterion gives convergence from any
start for compatible data, including a singular Neumann system. -/
theorem neumannStationary_converges_of_quotient_spectrum {A : Mat}
    (s : Stationary.Splitting A)
    (basis : Basis (Fin m) ℝ (Vec ⧸ stationaryFixedSpace (toLin' s.iterationOperator)))
    (hρ : Matrix.complexSpectralRadius
      (LinearMap.toMatrix basis basis (stationaryFixedQuotient (toLin' s.iterationOperator))) < 1)
    {f : Vec} (hf : ∃ u, A *ᵥ u = f) (u₀ : Vec) :
    ∃ u, A *ᵥ u = f ∧
      Filter.Tendsto (fun k => poissonStationaryIteration s f u₀ k) Filter.atTop (nhds u) := by
  obtain ⟨J, hJ, _, hcover⟩ := neumannStationary_stableComplement_of_quotient_spectrum s basis hρ
  exact neumannStationary_converges_of_stable_complement s hf J _ hJ hρ hcover u₀

open scoped RealInnerProductSpace in
/-- For a symmetric Neumann operator and an SPD splitting matrix $M$,
the stationary complement is the $M$-orthogonal complement of the kernel. -/
theorem neumannStationary_range_eq_weightedOrthogonal {A : Mat}
    (s : Stationary.Splitting A) (hA : A.IsSymm) (hM : s.m.PosDef) (x : Vec) :
    x ∈ LinearMap.range (1 - toLin' s.iterationOperator) ↔
      ∀ z : Vec, A *ᵥ z = 0 → z ⬝ᵥ (s.m *ᵥ x) = 0 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det s.m).mp hM.isUnit
  constructor
  · rintro ⟨y, rfl⟩ z hz
    rw [one_sub_iteration_apply, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
    rw [← hA.eq, dotProduct_transpose_mulVec, hz, dotProduct_zero]
  · intro horth
    let Aℓ := Matrix.toEuclideanLin A
    have hAℓ : Aℓ.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hA)
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (s.m *ᵥ x)
    have hv : v ∈ LinearMap.range Aℓ := by
      rw [singularSymmetric_range_eq_orthogonalKer Aℓ hAℓ]
      apply (Submodule.mem_orthogonal _ _).mpr
      intro z hz
      rw [← WithLp.toLp_ofLp 2 z, EuclideanSpace.inner_toLp_toLp_real]
      exact horth (WithLp.ofLp z) (WithLp.toLp_injective 2 (LinearMap.mem_ker.mp hz))
    obtain ⟨y, hy⟩ := hv
    refine ⟨WithLp.ofLp y, ?_⟩
    have h : A *ᵥ WithLp.ofLp y = s.m *ᵥ x := WithLp.toLp_injective 2 hy
    rw [one_sub_iteration_apply, h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]

open Polynomial in
/-- With one null mode, quotient stability is equivalent to algebraic
simplicity of eigenvalue one and strict stability of every other mode. -/
theorem neumannStationary_quotient_stable_iff {A : Mat} (s : Stationary.Splitting A)
    (hnull : finrank ℝ (LinearMap.ker (toLin' A)) = 1)
    (basis : Basis (Fin m) ℝ (Vec ⧸ stationaryFixedSpace (toLin' s.iterationOperator))) :
    let T := LinearMap.toMatrix basis basis (stationaryFixedQuotient (toLin' s.iterationOperator))
    Matrix.complexSpectralRadius T < 1 ↔
      s.iterationOperator.charpoly.rootMultiplicity 1 = 1 ∧
        ∀ μ : ℂ, μ ∈ spectrum ℂ (Matrix.complexify s.iterationOperator) → μ ≠ 1 → ‖μ‖ < 1 := by
  let G := toLin' s.iterationOperator
  let T := LinearMap.toMatrix basis basis (stationaryFixedQuotient G)
  have hK : finrank ℝ (stationaryFixedSpace G) = 1 := by
    have he := congrArg (fun K : Submodule ℝ Vec => finrank ℝ K) (neumannStationary_fixedSpace s)
    exact he.trans hnull
  have hchar : s.iterationOperator.charpoly = (X - 1) * T.charpoly := by
    rw [← Matrix.charpoly_toLin', stationaryFixedQuotient_charpoly, hK, pow_one,
      LinearMap.charpoly_toMatrix]
  have hT0 : T.charpoly ≠ 0 := T.charpoly_monic.ne_zero
  have hX : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have hmult : s.iterationOperator.charpoly.rootMultiplicity 1 =
      1 + T.charpoly.rootMultiplicity 1 := by
    rw [hchar, rootMultiplicity_mul (mul_ne_zero hX hT0)]
    simpa only [C_1] using
      congrArg (· + T.charpoly.rootMultiplicity 1) (rootMultiplicity_X_sub_C_self (x := (1 : ℝ)))
  have hT1 : (1 : ℂ) ∈ spectrum ℂ (Matrix.complexify T) ↔ IsRoot T.charpoly 1 := by
    rw [← Complex.ofReal_one, Matrix.ofReal_mem_spectrum_complexify_iff,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hsimple : s.iterationOperator.charpoly.rootMultiplicity 1 = 1 ↔
      (1 : ℂ) ∉ spectrum ℂ (Matrix.complexify T) := by
    rw [hmult, hT1]
    constructor
    · intro h hroot
      have hm : T.charpoly.rootMultiplicity 1 = 0 := by omega
      exact hT0 (rootMultiplicity_eq_zero_iff.mp hm hroot)
    · intro h
      rw [rootMultiplicity_eq_zero h, add_zero]
  have hs (μ : ℂ) (hμ : μ ≠ 1) :
      μ ∈ spectrum ℂ (Matrix.complexify s.iterationOperator) ↔
        μ ∈ spectrum ℂ (Matrix.complexify T) := by
    rw [Matrix.mem_spectrum_complexify_iff, Matrix.mem_spectrum_complexify_iff, hchar]
    simp [Polynomial.IsRoot.def, sub_ne_zero.mpr hμ]
  constructor
  · intro hρ
    have hη (μ : ℂ) (hμ : μ ∈ spectrum ℂ (Matrix.complexify T)) : ‖μ‖ < 1 := by
      have hn := (Matrix.nnnorm_le_complexSpectralRadius hμ).trans_lt hρ
      have hn' : ‖μ‖₊ < 1 := ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_one] using hn)
      exact_mod_cast hn'
    refine ⟨hsimple.mpr fun h => ?_, fun μ h hμ => hη μ ((hs μ hμ).mp h)⟩
    simpa only [norm_one, lt_self_iff_false] using hη 1 h
  · rintro ⟨h1, h⟩
    cases m with
    | zero =>
      have he : T = 0 := Subsingleton.elim _ _
      change Matrix.complexSpectralRadius T < 1
      simp [he]
    | succ m =>
      change Matrix.complexSpectralRadius T < 1
      rw [Matrix.complexSpectralRadius_lt_one_iff_forall_norm_lt]
      intro μ hμ
      have hn : μ ≠ 1 := fun he => (hsimple.mp h1) (he ▸ hμ)
      exact h μ ((hs μ hn).mpr hμ) hn

end NeumannStationary

end ElmanSilvesterWathen.Chapter02
