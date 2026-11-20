/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02

/-!
# Elman, Silvester and Wathen, Section 3.3: Mixed Stokes Galerkin approximation

The discrete velocity is an essential lift plus a linear combination of homogeneous
velocity functions. Pressure is expanded in the chosen discrete pressure space.
With the negative divergence matrix the two off-diagonal blocks are transposes
[elman2014finite].

## Not formalized

* Concrete mesh pairs, macroelement tests, and stabilization results remain pending.
-/

namespace ElmanSilvesterWathen.Chapter03

open Matrix MeasureTheory Module TopologicalSpace
open scoped InnerProductSpace

variable {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}

/-- **Equations (3.29)–(3.32)** of [elman2014finite]. The physical velocity is
$u_{\mathrm{lift}}+u$ and the tests lie in the homogeneous discrete space $X$.
The chosen discrete pressure subspace supplies both the pressure and its tests. -/
def mixedStokesGalerkin (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω)
    (u : X) (p : Q) : Prop :=
  (∀ v : X, stokesVelocityForm Ω (lift + u) v - stokesPressureForm Ω p v = ℓ v) ∧
    ∀ q : Q, stokesPressureForm Ω q (lift + u) = 0

/-- The trace of a discrete velocity is the trace of its lift whenever the free
space has homogeneous essential trace. -/
theorem mixedStokes_velocity_trace {σD : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (hX : X ≤ traceD.ker) (lift : StokesVelocity Ω) (u : X) :
    traceD (lift + u) = traceD lift := by
  rw [map_add, show traceD u = 0 from hX u.property, add_zero]

/-- The viscous block in (3.33)–(3.42). -/
noncomputable def mixedStokesStiffness (φ : Basis ι ℝ X) : Matrix ι ι ℝ :=
  fun i j => stokesVelocityForm Ω (φ j) (φ i)

/-- The discrete negative divergence block in (3.33)–(3.42). -/
noncomputable def mixedStokesDivergence (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q) :
    Matrix κ ι ℝ :=
  fun i j => -stokesPressureForm Ω (ψ i) (φ j)

/-- The load after the essential velocity lift has been moved to the right-hand side. -/
noncomputable def mixedStokesLoad (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => ℓ (φ i) - stokesVelocityForm Ω lift (φ i))
    (fun i => stokesPressureForm Ω (ψ i) lift)

omit [Fintype ι] [Fintype κ] in
private theorem mixedStokesGalerkin_iff_basis (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) (u : X) (p : Q) :
    mixedStokesGalerkin Ω ℓ lift u p ↔
      (∀ i, stokesVelocityForm Ω (lift + u) (φ i) - stokesPressureForm Ω p (φ i) = ℓ (φ i)) ∧
        ∀ j, stokesPressureForm Ω (ψ j) (lift + u) = 0 := by
  refine ⟨fun h => ⟨fun i => h.1 _, fun j => h.2 _⟩, ?_⟩
  rintro ⟨hv, hq⟩
  let A : X →ₗ[ℝ] ℝ := ((stokesVelocityForm Ω (lift + u) - stokesPressureForm Ω p).comp
    X.subtypeL).toLinearMap
  let F : X →ₗ[ℝ] ℝ := (ℓ.comp X.subtypeL).toLinearMap
  let B : Q →ₗ[ℝ] ℝ := (((stokesPressureForm Ω).flip (lift + u)).comp Q.subtypeL).toLinearMap
  have hA : A = F := φ.ext hv
  have hB : B = 0 := ψ.ext hq
  exact ⟨fun v => DFunLike.congr_fun hA v, fun q => DFunLike.congr_fun hB q⟩

private theorem coe_basis_equivFun_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} (φ : Basis ι ℝ W) (U : ι → ℝ) :
    (φ.equivFun.symm U : E) = ∑ i, U i • (φ i : E) := by
  change W.subtype (φ.equivFun.symm U) = _
  rw [φ.equivFun_symm_apply, map_sum]
  simp

private theorem mixedStokesStiffness_mulVec (φ : Basis ι ℝ X) (U : ι → ℝ) (i : ι) :
    (mixedStokesStiffness Ω φ *ᵥ U) i = stokesVelocityForm Ω (φ.equivFun.symm U) (φ i) := by
  rw [coe_basis_equivFun_symm]
  simp only [mixedStokesStiffness, mulVec, dotProduct, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype κ] in
private theorem mixedStokesDivergence_mulVec (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (U : ι → ℝ) (j : κ) : (mixedStokesDivergence Ω φ ψ *ᵥ U) j =
      -stokesPressureForm Ω (ψ j) (φ.equivFun.symm U) := by
  rw [coe_basis_equivFun_symm]
  simp only [mixedStokesDivergence, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_neg_distrib, neg_mul]
  exact Finset.sum_congr rfl fun _ _ => congrArg Neg.neg (mul_comm _ _)

omit [Fintype ι] in
private theorem transposeMixedStokesDivergence_mulVec (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (P : κ → ℝ) (i : ι) : ((mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ P) i =
      -stokesPressureForm Ω (ψ.equivFun.symm P) (φ i) := by
  rw [coe_basis_equivFun_symm]
  simp only [mixedStokesDivergence, mulVec, dotProduct, transpose_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib, neg_mul]
  exact Finset.sum_congr rfl fun _ _ => congrArg Neg.neg (mul_comm _ _)

private theorem mixedStokes_block_rows (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (U : ι → ℝ) (P : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    (fromBlocks A Bᵀ B 0) *ᵥ Sum.elim U P = Sum.elim f g ↔
      (∀ i, (A *ᵥ U + Bᵀ *ᵥ P) i = f i) ∧ ∀ j, (B *ᵥ U) j = g j := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    Sum.elim_eq_iff]
  exact and_congr funext_iff funext_iff

/-- **Equations (3.33)–(3.42)** of [elman2014finite]. The Galerkin equations in finite
bases are the symmetric saddle system with the corrected load in both rows. -/
theorem mixedStokesIffBlockMatrix (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) (U : ι → ℝ) (P : κ → ℝ) :
    let A := mixedStokesStiffness Ω φ
    let B := mixedStokesDivergence Ω φ ψ
    mixedStokesGalerkin Ω ℓ lift (φ.equivFun.symm U) (ψ.equivFun.symm P) ↔
      (fromBlocks A Bᵀ B 0) *ᵥ Sum.elim U P = mixedStokesLoad Ω φ ψ ℓ lift := by
  intro A B
  let f := fun i => ℓ (φ i) - stokesVelocityForm Ω lift (φ i)
  let g := fun j => stokesPressureForm Ω (ψ j) lift
  have huAlg (a b c d : ℝ) : a + b - c = d ↔ b + -c = d - a := by
    constructor <;> intro h <;> linarith
  have hpAlg (a b : ℝ) : a + b = 0 ↔ -b = a := by
    constructor <;> intro h <;> linarith
  have hleft (i : ι) :
      stokesVelocityForm Ω (lift + (φ.equivFun.symm U : StokesVelocity Ω)) (φ i) -
          stokesPressureForm Ω (ψ.equivFun.symm P) (φ i) = ℓ (φ i) ↔
        (A *ᵥ U + Bᵀ *ᵥ P) i = f i := by
    have hA : (A *ᵥ U) i = stokesVelocityForm Ω (φ.equivFun.symm U) (φ i) :=
      mixedStokesStiffness_mulVec Ω φ U i
    have hB : (Bᵀ *ᵥ P) i = -stokesPressureForm Ω (ψ.equivFun.symm P) (φ i) :=
      transposeMixedStokesDivergence_mulVec Ω φ ψ P i
    have hsum := ContinuousLinearMap.map_add₂ (stokesVelocityForm Ω)
      lift (φ.equivFun.symm U : StokesVelocity Ω) (φ i : StokesVelocity Ω)
    simpa only [Pi.add_apply, hA, hB, hsum, f] using huAlg
      (stokesVelocityForm Ω lift (φ i)) (stokesVelocityForm Ω (φ.equivFun.symm U) (φ i))
      (stokesPressureForm Ω (ψ.equivFun.symm P) (φ i)) (ℓ (φ i))
  have hright (j : κ) :
      stokesPressureForm Ω (ψ j) (lift + (φ.equivFun.symm U : StokesVelocity Ω)) = 0 ↔
        (B *ᵥ U) j = g j := by
    have hB : (B *ᵥ U) j = -stokesPressureForm Ω (ψ j) (φ.equivFun.symm U) :=
      mixedStokesDivergence_mulVec Ω φ ψ U j
    simpa only [map_add, hB, g] using hpAlg
      (stokesPressureForm Ω (ψ j) lift) (stokesPressureForm Ω (ψ j) (φ.equivFun.symm U))
  exact (mixedStokesGalerkin_iff_basis Ω φ ψ ℓ lift _ _).trans
    ((and_congr (forall_congr' hleft) (forall_congr' hright)).trans
      (mixedStokes_block_rows A B U P f g).symm)

/-- The viscous block formed from copies of a scalar basis has identical diagonal
blocks and zero off-diagonal blocks, as in (3.36). -/
theorem stokesVelocityForm_single (i j : Fin n) (u v : SobolevEuclidean n 1 2 Ω) :
    stokesVelocityForm Ω (PiLp.single 2 i u) (PiLp.single 2 j v) =
      if i = j then Elliptic.dirichletForm Ω u v else 0 := by
  rw [stokesVelocityForm_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
    split_ifs with h
    · subst j
      rw [PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne 2 h, map_zero]
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk, map_zero, zero_apply]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- A velocity with a single nonzero component contributes only that component's
partial derivative to the corresponding block of the discrete divergence. -/
theorem stokesDivergence_single (i : Fin n) (u : SobolevEuclidean n 1 2 Ω) :
    stokesDivergence Ω (PiLp.single 2 i u) =
      SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) := by
  simp only [stokesDivergence, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same, SobolevMultiIndex.weakDerivL_apply]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, map_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

omit [Fintype ι] in
/-- The assembled viscous block is positive definite when the viscous energy
is positive on nonzero homogeneous discrete velocities. -/
theorem mixedStokesStiffness_posDef [Finite ι] (φ : Basis ι ℝ X)
    (hpos : ∀ u : X, u ≠ 0 → 0 < stokesVelocityForm Ω u u) :
    (mixedStokesStiffness Ω φ).PosDef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [mixedStokesStiffness, conjTranspose_apply, star_trivial]
    exact stokesVelocityForm_symmetric Ω _ _
  · intro U hU
    let u := φ.equivFun.symm U
    have hu : u ≠ 0 := fun hu => hU (φ.equivFun.symm.injective (hu.trans (map_zero _).symm))
    have henergy : star U ⬝ᵥ (mixedStokesStiffness Ω φ *ᵥ U) =
        stokesVelocityForm Ω u u := by
      calc
        _ = ∑ i, U i * stokesVelocityForm Ω u (φ i) := by
          unfold dotProduct
          simp only [star_trivial, u, mixedStokesStiffness_mulVec]
        _ = stokesVelocityForm Ω u u := by
          have hsum := coe_basis_equivFun_symm φ U
          change (u : StokesVelocity Ω) = _ at hsum
          rw [hsum, map_sum]
          simp
    exact henergy ▸ hpos u hu

/-- The discrete pressure nullspace of (3.43)–(3.48). Its members pair to zero
with the divergence of every discrete homogeneous velocity. -/
noncomputable def discretePressureKernel (X : Submodule ℝ (StokesVelocity Ω))
    (Q : Submodule ℝ (StokesPressure Ω)) : Submodule ℝ Q :=
  ((stokesPressureForm Ω).bilinearComp Q.subtypeL X.subtypeL).ker

theorem mem_discretePressureKernel_iff (p : Q) :
    p ∈ discretePressureKernel Ω X Q ↔ ∀ v : X, stokesPressureForm Ω p v = 0 := by
  change ((stokesPressureForm Ω).bilinearComp Q.subtypeL X.subtypeL) p = 0 ↔ _
  refine ⟨fun h v => DFunLike.congr_fun h v, fun h => ?_⟩
  ext1 v
  exact h v

omit [Fintype ι] in
/-- The coefficient description of the discrete pressure nullspace is $\ker B^T$. -/
theorem discretePressureKernel_iff_transpose_mulVec (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (P : κ → ℝ) : ψ.equivFun.symm P ∈ discretePressureKernel Ω X Q ↔
      (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ P = 0 := by
  rw [mem_discretePressureKernel_iff]
  have ht := transposeMixedStokesDivergence_mulVec Ω φ ψ P
  constructor
  · intro h
    funext i
    rw [ht, h (φ i), neg_zero]
    rfl
  · intro h
    let b := ((stokesPressureForm Ω (ψ.equivFun.symm P)).comp X.subtypeL).toLinearMap
    have hz : b = 0 := φ.ext fun i => by
      have hi := congrFun h i
      rw [ht] at hi
      exact neg_eq_zero.mp hi
    exact fun v => DFunLike.congr_fun hz v

/-- In an enclosed discrete flow with a constant pressure mode, an inf–sup bound
on the orthogonal pressure subspace makes the constant mode the entire nullspace. -/
theorem discretePressureKernel_eq_span_constant (one : Q) (hne : one ≠ 0)
    (hone : one ∈ discretePressureKernel Ω X Q) {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ q : Q, ⟪one, q⟫_ℝ = 0 → q ≠ 0 →
      γ ≤ ⨆ v : X, |stokesPressureForm Ω q v| / (‖q‖ * ‖v‖)) :
    discretePressureKernel Ω X Q = ℝ ∙ one := by
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem one _).mpr hone)
  intro q hq
  let α := ⟪one, q⟫_ℝ / ‖one‖ ^ 2
  let r := q - α • one
  have hr : r ∈ discretePressureKernel Ω X Q :=
    Submodule.sub_mem _ hq (Submodule.smul_mem _ α hone)
  have hortho : ⟪one, r⟫_ℝ = 0 := by
    have hden : ‖one‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    dsimp only [r, α]
    rw [inner_sub_right, real_inner_smul_right one one, real_inner_self_eq_norm_sq one,
      div_mul_cancel₀ _ hden, sub_self]
  have hzero (v : X) : stokesPressureForm Ω r v = 0 :=
    (mem_discretePressureKernel_iff Ω r).mp hr v
  have hr0 : r = 0 := by
    by_contra hne
    have h := hbound r hortho hne
    simp only [hzero, abs_zero, zero_div, ciSup_const] at h
    exact (not_le_of_gt hγ) h
  exact Submodule.mem_span_singleton.mpr ⟨α, (sub_eq_zero.mp hr0).symm⟩

/-- The homogeneous symmetric saddle system has zero velocity and a pressure in the
transpose kernel, provided the velocity block is positive definite. -/
theorem mixedStokes_homogeneousKernel {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (B : Matrix κ ι ℝ) (U : ι → ℝ) (P : κ → ℝ) :
    (fromBlocks A Bᵀ B 0) *ᵥ Sum.elim U P = 0 ↔ U = 0 ∧ Bᵀ *ᵥ P = 0 := by
  have hzero : (0 : ι ⊕ κ → ℝ) = Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) := by
    funext i
    cases i <;> rfl
  rw [fromBlocks_mulVec, hzero, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    Sum.elim_eq_iff]
  constructor
  · rintro ⟨hU, hP⟩
    have hf := congrArg (fun z => U ⬝ᵥ z) hU
    rw [dotProduct_add, dotProduct_mulVec U Bᵀ, vecMul_transpose, hP, zero_dotProduct,
      add_zero, dotProduct_zero] at hf
    have hU₀ : U = 0 := by
      by_contra h
      exact (ne_of_gt (hA.dotProduct_mulVec_pos h)) (by simpa only [star_trivial] using hf)
    refine ⟨hU₀, ?_⟩
    simpa only [hU₀, mulVec_zero, zero_add] using hU
  · rintro ⟨rfl, h⟩
    simp [h]

/-- Testing with a pressure in the discrete nullspace gives a compatibility
condition on the essential lift. For a constant pressure the paired lift divergence
is the interpolated net flux. -/
theorem discreteFluxCompatibility (ℓ : StokesVelocity Ω →L[ℝ] ℝ) {lift : StokesVelocity Ω}
    {u : X} {p q : Q} (h : mixedStokesGalerkin Ω ℓ lift u p)
    (hq : q ∈ discretePressureKernel Ω X Q) :
    stokesPressureForm Ω q lift = 0 := by
  have hdiv := h.2 q
  rw [map_add, (mem_discretePressureKernel_iff Ω q).mp hq u, add_zero] at hdiv
  exact hdiv

/-- The total outward flux of a Sobolev velocity, written as the sum of the
boundary integrals of its component traces against the normal components. -/
noncomputable def stokesBoundaryFlux (B : BoundaryData Ω) (T : B.TraceFamily)
    (v : StokesVelocity Ω) : ℝ :=
  ∑ i, ∫ x, (T.traceL 2 ENNReal.ofNat_ne_top (v i)) x * B.ν x i ∂B.σ

/-- The pressure test represented by the constant one gives exactly the net
outward flux, by Green's formula for the component Sobolev derivatives. -/
theorem stokesPressureForm_one_eq_boundaryFlux (B : BoundaryData Ω) (T : B.TraceFamily)
    (p : StokesPressure Ω)
    (hp : (p : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ => 1)
    (v : StokesVelocity Ω) : stokesPressureForm Ω p v = stokesBoundaryFlux Ω B T v := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hreg : ContDiffOnClosure ℝ 1 (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiff_const.contDiffOn.contDiffOnClosure Ω.isOpen
  have hmem := hreg.memSobolevMultiIndex_of_isBounded Ω B.isBounded 2
  obtain ⟨one, hone⟩ := hmem.exists_sobolevMultiIndex
  have htrace := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top one (fun _ => 1) hone continuousOn_const
  change ⟪p, stokesDivergence Ω v⟫_ℝ = _
  simp only [stokesDivergence, sum_apply, ContinuousLinearMap.comp_apply,
    SobolevMultiIndex.weakDerivL_apply, PiLp.proj_apply, inner_sum, stokesBoundaryFlux]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := SobolevMultiIndex.weakDeriv (v i) (MultiIndexLE.single i)
  let t := T.traceL 2 ENNReal.ofNat_ne_top (v i)
  have hg := T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top (v i) one i
  have hd : (∫ x, d x * SobolevMultiIndex.fn one x ∂μ) = ∫ x, d x ∂μ :=
    integral_congr_ae (hone.mono fun x hx => by simp only [hx, mul_one])
  have hD := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hone i
  have hv : (∫ x, SobolevMultiIndex.fn (v i) x *
      SobolevMultiIndex.weakDeriv one (MultiIndexLE.single i) x ∂μ) = 0 := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    exact integral_congr_ae (hD.mono fun x hx => by simp [hx])
  have hb : (∫ x, t x * (T.traceL 2 ENNReal.ofNat_ne_top one) x * B.ν x i ∂B.σ) =
      ∫ x, t x * B.ν x i ∂B.σ :=
    integral_congr_ae (htrace.mono fun x hx => by simp only [hx, mul_one])
  change (∫ x, d x * SobolevMultiIndex.fn one x ∂μ) +
    (∫ x, SobolevMultiIndex.fn (v i) x *
      SobolevMultiIndex.weakDeriv one (MultiIndexLE.single i) x ∂μ) =
    (∫ x, t x * (T.traceL 2 ENNReal.ofNat_ne_top one) x * B.ν x i ∂B.σ) at hg
  rw [hd, hv, add_zero, hb] at hg
  change ⟪p, d⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  exact (integral_congr_ae (hp.mono fun x hx => by simp only [hx, one_mul])).trans hg

/-- A constant pressure lies in the discrete kernel when all homogeneous velocity
tests have zero trace on the full boundary. -/
theorem discretePressureKernel_mem_one (B : BoundaryData Ω) (T : B.TraceFamily) (one : Q)
    (hone : ((one : StokesPressure Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ => 1)
    (htrace : ∀ v : X, ∀ i, T.traceL 2 ENNReal.ofNat_ne_top ((v : StokesVelocity Ω) i) = 0) :
    one ∈ discretePressureKernel Ω X Q := (mem_discretePressureKernel_iff Ω one).mpr fun v => by
  rw [stokesPressureForm_one_eq_boundaryFlux Ω B T _ hone, stokesBoundaryFlux]
  apply Finset.sum_eq_zero
  intro i _
  rw [htrace, ← integral_zero (μ := B.σ) (G := ℝ)]
  apply integral_congr_ae ((Lp.coeFn_zero (E := ℝ) (p := 2) (μ := B.σ)).mono ?_)
  intro x hx
  change ((0 : Lp ℝ 2 B.σ) : EuclideanSpace ℝ (Fin n) → ℝ) x * B.ν x i = 0
  exact mul_eq_zero_of_left hx _

/-- **Equations (3.49)–(3.50)** of [elman2014finite]. If the pressure space contains
the constant one and the homogeneous velocity traces vanish on the full boundary,
the discrete essential lift must have zero total flux. -/
theorem discreteEssentialFluxCompatibility (B : BoundaryData Ω) (T : B.TraceFamily)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) {lift : StokesVelocity Ω} {u : X} {p : Q}
    (h : mixedStokesGalerkin Ω ℓ lift u p) (one : Q)
    (hone : ((one : StokesPressure Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ => 1)
    (htrace : ∀ v : X, ∀ i, T.traceL 2 ENNReal.ofNat_ne_top ((v : StokesVelocity Ω) i) = 0) :
    stokesBoundaryFlux Ω B T lift = 0 := by
  rw [← stokesPressureForm_one_eq_boundaryFlux Ω B T _ hone]
  exact discreteFluxCompatibility Ω ℓ h (discretePressureKernel_mem_one Ω B T one hone htrace)

end ElmanSilvesterWathen.Chapter03
