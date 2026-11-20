/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02

/-!
# Elman, Silvester and Wathen, Section 3.3: Mixed Stokes Galerkin approximation

The discrete velocity is an essential lift plus a linear combination of homogeneous
velocity functions. Pressure is expanded in the chosen discrete pressure space.
With the negative divergence matrix the two off-diagonal blocks are transposes
[elman2014finite]. The four-cell $Q_1$–$P_0$ Schur complement and its jump
stabilization share an explicit orthogonal pressure eigenbasis. On the
congruent rectangular patch, Cartesian integration gives the interior-node
velocity blocks. Normalized edge arclength gives the pressure jump form,
with a sharp lower bound on the mean-zero cell pressures.

## Not formalized

* The mesh-wide macroelement stability results, the extension to general
  patch classes, and pressure projection stabilization remain pending.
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

section RectangularMacroelement

open scoped Matrix

/-- The transposed divergence block of the congruent $2\times2$ $Q_1$–$P_0$
macroelement, ordered cyclically about the internal velocity node, as in (3.65). -/
noncomputable def q1p0DivergenceTranspose (hx hy : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![-hy / 2, hy / 2, hy / 2, -hy / 2;
     -hx / 2, -hx / 2, hx / 2, hx / 2]

/-- The scalar value on the two diagonal entries of the local viscous block
in (3.67). -/
noncomputable def q1p0ViscousDiagonal (hx hy : ℝ) : ℝ :=
  (4 / 3) * (hy / hx + hx / hy)

/-- The Schur complement $BA^{-1}B^T$ of (3.66). -/
noncomputable def q1p0Schur (hx hy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Bt := q1p0DivergenceTranspose hx hy
  (q1p0ViscousDiagonal hx hy)⁻¹ • (Btᵀ * Bt)

/-- Multiplying by the inverse viscous block gives the Schur complement when
the common viscous diagonal entry is nonzero. -/
theorem q1p0Schur_eq_blockProduct {hx hy : ℝ}
    (h : q1p0ViscousDiagonal hx hy ≠ 0) :
    q1p0Schur hx hy = (q1p0DivergenceTranspose hx hy)ᵀ *
      (diagonal (fun _ : Fin 2 => q1p0ViscousDiagonal hx hy))⁻¹ *
      q1p0DivergenceTranspose hx hy := by
  have hinv : (diagonal (fun _ : Fin 2 => q1p0ViscousDiagonal hx hy))⁻¹ =
      (q1p0ViscousDiagonal hx hy)⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ h, one_smul]
  rw [q1p0Schur, hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The constant, checkerboard, horizontal stripe and vertical stripe pressure
modes in (3.70), in the order of the book. -/
def q1p0PressureModes : Fin 4 → Fin 4 → ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- The four pressure modes are an orthogonal family of squared norm four. -/
theorem q1p0PressureModes_orthogonal (i j : Fin 4) :
    q1p0PressureModes i ⬝ᵥ q1p0PressureModes j = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [q1p0PressureModes, dotProduct, Fin.sum_univ_succ]

/-- Every pressure is the sum of its four orthogonal mode components. -/
theorem q1p0PressureModes_expansion (p : Fin 4 → ℝ) :
    p = ∑ i, ((q1p0PressureModes i ⬝ᵥ p) / 4) • q1p0PressureModes i := by
  funext j
  fin_cases j <;>
    simp [q1p0PressureModes, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The unweighted divergence Gram matrix has the four pressure modes of
(3.70). The two stripe eigenvalues are the squared side lengths. -/
theorem q1p0DivergenceGram_mulVec_modes (hx hy : ℝ) (i : Fin 4) :
    ((q1p0DivergenceTranspose hx hy)ᵀ * q1p0DivergenceTranspose hx hy) *ᵥ
        q1p0PressureModes i = (![0, 0, hx ^ 2, hy ^ 2] i) • q1p0PressureModes i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [q1p0DivergenceTranspose, q1p0PressureModes, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_succ] <;> ring

private theorem q1p0Schur_mulVec_modes_raw (hx hy : ℝ) (i : Fin 4) :
    q1p0Schur hx hy *ᵥ q1p0PressureModes i =
      ((q1p0ViscousDiagonal hx hy)⁻¹ * ![0, 0, hx ^ 2, hy ^ 2] i) • q1p0PressureModes i := by
  rw [q1p0Schur, Matrix.smul_mulVec, q1p0DivergenceGram_mulVec_modes, smul_smul]

/-- The consistent velocity mass for the two component shapes at the single
interior node of the congruent macroelement, as used in (9.52). -/
noncomputable def q1p0MacroelementVelocityMass (hx hy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 / 9 * (hx * hy)) • 1

/-- The diagonal velocity mass has the stated scalar inverse for positive
cell widths. -/
theorem q1p0MacroelementVelocityMass_inv {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy) :
    (q1p0MacroelementVelocityMass hx hy)⁻¹ = (4 / 9 * (hx * hy))⁻¹ • 1 := by
  have h : (4 / 9 : ℝ) * (hx * hy) ≠ 0 := by positivity
  apply Matrix.inv_eq_right_inv
  rw [q1p0MacroelementVelocityMass, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **Equation (3.70)** of [elman2014finite]. The book's four eigenvalues are
ordered with the pressure modes. Positive side lengths give positive stripe
eigenvalues, leaving the constant and checkerboard modes in the kernel. -/
theorem q1p0CheckerboardSpectrum {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy) (i : Fin 4) :
    let a := hx * hy
    let α := hy / hx
    q1p0Schur hx hy *ᵥ q1p0PressureModes i =
      (![0, 0, 3 * a / (4 * (1 + α ^ 2)), 3 * a * α ^ 2 / (4 * (1 + α ^ 2))] i) •
        q1p0PressureModes i := by
  dsimp only
  rw [q1p0Schur_mulVec_modes_raw]
  congr 1
  have hx₀ := ne_of_gt hxpos
  have hy₀ := ne_of_gt hypos
  have ha : 0 < q1p0ViscousDiagonal hx hy :=
    mul_pos (by norm_num) (add_pos (div_pos hypos hxpos) (div_pos hxpos hypos))
  have hs : 0 < 1 + (hy / hx) ^ 2 := by positivity
  fin_cases i <;> simp [q1p0ViscousDiagonal]
  all_goals
    field_simp [hx₀, hy₀, ne_of_gt ha, ne_of_gt hs]
    ring

/-- The rank-one minimal stabilization in (3.74). -/
def q1p0MinimalStabilization : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.vecMulVec (q1p0PressureModes 1) (q1p0PressureModes 1)

/-- The rank-one stabilization acts only on the checkerboard mode and has
eigenvalue four on that mode. -/
theorem q1p0MinimalStabilization_mulVec_modes (i : Fin 4) :
    q1p0MinimalStabilization *ᵥ q1p0PressureModes i =
      (if i = 1 then (4 : ℝ) else 0) • q1p0PressureModes i := by
  rw [q1p0MinimalStabilization, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    q1p0PressureModes_orthogonal]
  by_cases hi : i = 1
  · subst i
    rfl
  · simp [hi, Ne.symm hi]

/-- The area-weighted four-cycle Laplacian in (3.81). -/
def q1p0JumpStabilization (area : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  area • !![2, -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1; -1, 0, -1, 2]

/-- The pressure quadratic form equals the sum of squared jumps across the
four interior edges, as in (3.80). -/
theorem q1p0JumpStabilization_energy (a : ℝ) (p : Fin 4 → ℝ) :
    p ⬝ᵥ (q1p0JumpStabilization a *ᵥ p) =
      a * ((p 0 - p 1)^2 + (p 1 - p 2)^2 + (p 2 - p 3)^2 + (p 3 - p 0)^2) := by
  simp [q1p0JumpStabilization, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **Equation (3.82)** of [elman2014finite]. The edge-jump matrix and the Schur
complement have the same four pressure eigenmodes. -/
theorem q1p0JumpStabilization_mulVec_modes (a : ℝ) (i : Fin 4) :
    q1p0JumpStabilization a *ᵥ q1p0PressureModes i =
      (![0, 4 * a, 2 * a, 2 * a] i) • q1p0PressureModes i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [q1p0JumpStabilization, q1p0PressureModes, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- **Equation (3.83)** of [elman2014finite]. The mode eigenvalues add under
jump stabilization. -/
theorem q1p0StabilizedSchur_mulVec_modes {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (β : ℝ) (i : Fin 4) :
    let a := hx * hy
    let α := hy / hx
    (q1p0Schur hx hy + β • q1p0JumpStabilization a) *ᵥ q1p0PressureModes i =
      (![0, 4 * β * a, 3 * a / (4 * (1 + α ^ 2)) + 2 * β * a,
        3 * a * α ^ 2 / (4 * (1 + α ^ 2)) + 2 * β * a] i) • q1p0PressureModes i := by
  dsimp only
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, q1p0CheckerboardSpectrum hxpos hypos,
    q1p0JumpStabilization_mulVec_modes, smul_smul, ← add_smul]
  congr 1
  fin_cases i <;> simp <;> ring

/-- The four-cycle jump energy obeys the sharp mass-matrix upper bound
precisely up to $\beta=1/4$. Here $a>0$ is the area of each cell. -/
theorem q1p0JumpStabilization_massBound_iff {a β : ℝ} (ha : 0 < a) :
    (∀ p : Fin 4 → ℝ, β * (p ⬝ᵥ (q1p0JumpStabilization a *ᵥ p)) ≤ a * (p ⬝ᵥ p)) ↔
      β ≤ 1 / 4 := by
  constructor
  · intro h
    have hp := h (q1p0PressureModes 1)
    rw [q1p0JumpStabilization_mulVec_modes, dotProduct_smul, q1p0PressureModes_orthogonal] at hp
    have hp' : β * (4 * a * 4) ≤ a * 4 := by simpa using hp
    exact le_of_mul_le_mul_right (show β * a ≤ (1 / 4) * a by linarith) ha
  · intro hβ p
    let jumps := (p 0 - p 1)^2 + (p 1 - p 2)^2 + (p 2 - p 3)^2 + (p 3 - p 0)^2
    have hj : 0 ≤ jumps := by dsimp only [jumps]; positivity
    have hupper : jumps ≤ 4 * (p ⬝ᵥ p) := by
      simp [jumps, dotProduct, Fin.sum_univ_succ]
      nlinarith [sq_nonneg (p 0 + p 1), sq_nonneg (p 1 + p 2),
        sq_nonneg (p 2 + p 3), sq_nonneg (p 3 + p 0)]
    rw [q1p0JumpStabilization_energy]
    calc
      β * (a * jumps) ≤ (1 / 4) * (a * jumps) :=
        mul_le_mul_of_nonneg_right hβ (mul_nonneg ha.le hj)
      _ ≤ a * (p ⬝ᵥ p) := by
        have hscaled := mul_le_mul_of_nonneg_left hupper ha.le
        linarith

/-- At the ideal jump parameter the checkerboard eigenvalue, relative to the
pressure mass $aI$, is exactly one. The stripe eigenvalues are uniformly
bounded between $1/2$ and $5/4$, independently of the aspect ratio. -/
theorem q1p0IdealJumpStabilization_bounds {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy) :
    let a := hx * hy
    let α := hy / hx
    (q1p0Schur hx hy + (1 / 4 : ℝ) • q1p0JumpStabilization a) *ᵥ q1p0PressureModes 1 =
      a • q1p0PressureModes 1 ∧
    (1 / 2 ≤ 3 / (4 * (1 + α ^ 2)) + 1 / 2 ∧
      3 / (4 * (1 + α ^ 2)) + 1 / 2 ≤ 5 / 4) ∧
    (1 / 2 ≤ 3 * α ^ 2 / (4 * (1 + α ^ 2)) + 1 / 2 ∧
      3 * α ^ 2 / (4 * (1 + α ^ 2)) + 1 / 2 ≤ 5 / 4) := by
  dsimp only
  have hden : 0 < 4 * (1 + (hy / hx) ^ 2) := by positivity
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [q1p0StabilizedSchur_mulVec_modes hxpos hypos]
    congr 1
    norm_num
  · have : 0 ≤ 3 / (4 * (1 + (hy / hx) ^ 2)) := by positivity
    linarith
  · have h : 3 / (4 * (1 + (hy / hx) ^ 2)) ≤ (3 / 4 : ℝ) :=
      (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (hy / hx)])
    linarith
  · have : 0 ≤ 3 * (hy / hx) ^ 2 / (4 * (1 + (hy / hx) ^ 2)) := by positivity
    linarith
  · have h : 3 * (hy / hx) ^ 2 / (4 * (1 + (hy / hx) ^ 2)) ≤ (3 / 4 : ℝ) :=
      (div_le_iff₀ hden).mpr (by ring_nf; norm_num)
    linarith

/-- The two interior divergence tests leave the constant and checkerboard
modes free, as seen by equating pressures across opposite cells. -/
theorem q1p0DivergenceTranspose_mulVec_eq_zero_iff {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (p : Fin 4 → ℝ) :
    q1p0DivergenceTranspose hx hy *ᵥ p = 0 ↔ p 0 = p 2 ∧ p 1 = p 3 := by
  constructor
  · intro hp
    have h₀ := congrFun hp (0 : Fin 2)
    have h₁ := congrFun hp (1 : Fin 2)
    have hxy : hy / 2 * (-p 0 + p 1 + p 2 - p 3) = 0 := by
      simp [q1p0DivergenceTranspose, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀
      linear_combination h₀
    have hyx : hx / 2 * (-p 0 - p 1 + p 2 + p 3) = 0 := by
      simp [q1p0DivergenceTranspose, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₁
      linear_combination h₁
    have hx := (mul_eq_zero.mp hxy).resolve_left (by positivity)
    have hy := (mul_eq_zero.mp hyx).resolve_left (by positivity)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i <;> simp [q1p0DivergenceTranspose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, h₀, h₁] <;> ring

/-- The pressure coefficient on each of the four orthogonal modes is
multiplied by its eigenvalue. -/
theorem q1p0_mulVec_modeCoordinate (M : Matrix (Fin 4) (Fin 4) ℝ)
    (eigenvalues : Fin 4 → ℝ)
    (hM : ∀ i, M *ᵥ q1p0PressureModes i = eigenvalues i • q1p0PressureModes i)
    (p : Fin 4 → ℝ) (i : Fin 4) :
    q1p0PressureModes i ⬝ᵥ (M *ᵥ p) = eigenvalues i * (q1p0PressureModes i ⬝ᵥ p) := by
  conv_lhs => rw [q1p0PressureModes_expansion p]
  rw [Matrix.mulVec_sum, dotProduct_sum, Finset.sum_eq_single i]
  · simp [Matrix.mulVec_smul, hM, dotProduct_smul, q1p0PressureModes_orthogonal]
    ring
  · intro j _ hj
    simp [Matrix.mulVec_smul, hM, dotProduct_smul, q1p0PressureModes_orthogonal, Ne.symm hj]
  · simp

/-- Every positive jump stabilization on the congruent four-cell patch leaves
exactly the constant pressure line in the kernel. -/
theorem q1p0StabilizedSchur_mulVec_eq_zero_iff {hx hy β : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (hβ : 0 < β) (p : Fin 4 → ℝ) :
    (q1p0Schur hx hy + β • q1p0JumpStabilization (hx * hy)) *ᵥ p = 0 ↔
      ∃ c : ℝ, p = c • q1p0PressureModes 0 := by
  let a := hx * hy
  let α := hy / hx
  let M := q1p0Schur hx hy + β • q1p0JumpStabilization a
  let eigenvalues : Fin 4 → ℝ := ![0, 4 * β * a, 3 * a / (4 * (1 + α ^ 2)) + 2 * β * a,
    3 * a * α ^ 2 / (4 * (1 + α ^ 2)) + 2 * β * a]
  have ha : 0 < a := mul_pos hxpos hypos
  have hM : ∀ i, M *ᵥ q1p0PressureModes i = eigenvalues i • q1p0PressureModes i :=
    q1p0StabilizedSchur_mulVec_modes hxpos hypos β
  have heigenvalues (i : Fin 4) (hi : i ≠ 0) : eigenvalues i ≠ 0 := by
    apply ne_of_gt
    fin_cases i
    · exact (hi rfl).elim
    · change 0 < 4 * β * a
      positivity
    · change 0 < 3 * a / (4 * (1 + α ^ 2)) + 2 * β * a
      positivity
    · change 0 < 3 * a * α ^ 2 / (4 * (1 + α ^ 2)) + 2 * β * a
      positivity
  change M *ᵥ p = 0 ↔ _
  constructor
  · intro hp
    have hcoord (i : Fin 4) (hi : i ≠ 0) : q1p0PressureModes i ⬝ᵥ p = 0 := by
      have heq := q1p0_mulVec_modeCoordinate M eigenvalues hM p i
      rw [hp, dotProduct_zero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (heigenvalues i hi)
    refine ⟨(q1p0PressureModes 0 ⬝ᵥ p) / 4, ?_⟩
    calc
      p = ∑ i, ((q1p0PressureModes i ⬝ᵥ p) / 4) • q1p0PressureModes i :=
        q1p0PressureModes_expansion p
      _ = _ := by
        rw [Finset.sum_eq_single 0]
        · intro i _ hi
          rw [hcoord i hi, zero_div, zero_smul]
        · simp
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hM]
    simp [eigenvalues]

/-- The rank-one minimal stabilization satisfies the sharp mass-matrix
bound precisely up to $\beta=a/4$, as in (3.76)–(3.77). -/
theorem q1p0MinimalStabilization_massBound_iff {a β : ℝ} (ha : 0 ≤ a) :
    (∀ p : Fin 4 → ℝ, β * (p ⬝ᵥ (q1p0MinimalStabilization *ᵥ p)) ≤ a * (p ⬝ᵥ p)) ↔
      β ≤ a / 4 := by
  constructor
  · intro h
    have hp := h (q1p0PressureModes 1)
    rw [q1p0MinimalStabilization_mulVec_modes, dotProduct_smul, q1p0PressureModes_orthogonal] at hp
    have hp' : β * (4 * 4) ≤ a * 4 := by simpa using hp
    linarith
  · intro hβ p
    have henergy : p ⬝ᵥ (q1p0MinimalStabilization *ᵥ p) =
        (q1p0PressureModes 1 ⬝ᵥ p)^2 := by
      rw [q1p0MinimalStabilization, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        dotProduct_comm p, sq]
      rfl
    rw [henergy]
    let q := q1p0PressureModes 1
    have hupper : (q ⬝ᵥ p)^2 ≤ 4 * (p ⬝ᵥ p) := by
      have hnorm : q ⬝ᵥ q = 4 := by simpa [q] using q1p0PressureModes_orthogonal 1 1
      rw [← hnorm]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q p
    calc
      β * (q ⬝ᵥ p)^2 ≤ (a / 4) * (q ⬝ᵥ p)^2 :=
        mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
      _ ≤ a * (p ⬝ᵥ p) := by
        have hscaled := mul_le_mul_of_nonneg_left hupper ha
        linarith

/-- Exact modal inversion on the mean-zero pressure space of the four-cell
macroelement. Only the three nonconstant eigenvalues are inverted. -/
theorem q1p0_existsUnique_meanZero_of_modes (M : Matrix (Fin 4) (Fin 4) ℝ)
    (d : Fin 4 → ℝ)
    (hM : ∀ i, M *ᵥ q1p0PressureModes i = d i • q1p0PressureModes i)
    (hd : ∀ i ≠ 0, d i ≠ 0) (f : Fin 4 → ℝ) (hf : q1p0PressureModes 0 ⬝ᵥ f = 0) :
    ∃! p : Fin 4 → ℝ, q1p0PressureModes 0 ⬝ᵥ p = 0 ∧ M *ᵥ p = f := by
  let c (i : Fin 4) := (q1p0PressureModes i ⬝ᵥ f) / 4 / d i
  let p := ∑ i, c i • q1p0PressureModes i
  have hc : c 0 = 0 := by simp [c, hf]
  have hp : q1p0PressureModes 0 ⬝ᵥ p = 0 := by
    rw [show p = ∑ i, c i • q1p0PressureModes i from rfl, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [hc]
    · simp [dotProduct_smul, q1p0PressureModes_orthogonal, Ne.symm hi]
  have hMp : M *ᵥ p = f := by
    rw [show p = ∑ i, c i • q1p0PressureModes i from rfl, Matrix.mulVec_sum]
    calc
      _ = ∑ i, ((q1p0PressureModes i ⬝ᵥ f) / 4) • q1p0PressureModes i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = 0
        · subst i
          simp [hc, hf]
        · rw [Matrix.mulVec_smul, hM, smul_smul, show c i * d i = _ from
              div_mul_cancel₀ _ (hd i hi)]
      _ = f := (q1p0PressureModes_expansion f).symm
  refine ⟨p, ⟨hp, hMp⟩, fun x hx => ?_⟩
  have he (i : Fin 4) : q1p0PressureModes i ⬝ᵥ x = q1p0PressureModes i ⬝ᵥ p := by
    by_cases hi : i = 0
    · subst i
      exact hx.1.trans hp.symm
    · apply mul_left_cancel₀ (hd i hi)
      rw [← q1p0_mulVec_modeCoordinate M d hM x i, ← q1p0_mulVec_modeCoordinate M d hM p i,
        hx.2, hMp]
  calc
    x = ∑ i, (q1p0PressureModes i ⬝ᵥ x / 4) • q1p0PressureModes i :=
      q1p0PressureModes_expansion x
    _ = ∑ i, (q1p0PressureModes i ⬝ᵥ p / 4) • q1p0PressureModes i := by simp only [he]
    _ = p := (q1p0PressureModes_expansion p).symm

/-- The local jump-stabilized Stokes Schur problem is uniquely solvable on
mean-zero pressures for all positive side lengths and positive stabilization. -/
theorem q1p0StabilizedSchur_existsUnique_meanZero {hx hy β : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (hβ : 0 < β) (f : Fin 4 → ℝ)
    (hf : q1p0PressureModes 0 ⬝ᵥ f = 0) :
    ∃! p : Fin 4 → ℝ, q1p0PressureModes 0 ⬝ᵥ p = 0 ∧
      (q1p0Schur hx hy + β • q1p0JumpStabilization (hx * hy)) *ᵥ p = f := by
  let a := hx * hy
  let α := hy / hx
  let d : Fin 4 → ℝ := ![0, 4 * β * a, 3 * a / (4 * (1 + α ^ 2)) + 2 * β * a,
    3 * a * α ^ 2 / (4 * (1 + α ^ 2)) + 2 * β * a]
  refine q1p0_existsUnique_meanZero_of_modes _ d (q1p0StabilizedSchur_mulVec_modes hxpos hypos β)
    (fun i hi => ?_) f hf
  apply ne_of_gt
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < 4 * β * a
    positivity
  · change 0 < 3 * a / (4 * (1 + α ^ 2)) + 2 * β * a
    positivity
  · change 0 < 3 * a * α ^ 2 / (4 * (1 + α ^ 2)) + 2 * β * a
    positivity

end RectangularMacroelement

section JumpForm

variable {E S : Type*} [Fintype E] [MeasurableSpace S]

/-- **Equations (3.84)–(3.85)** of [elman2014finite]. The jump form sums internal
facet integrals, each divided by the facet measure. The inputs are the two oriented
pressure jumps on each facet, and `meanArea` is the mean area of the cells. -/
noncomputable def stokesJumpStabilization (β meanArea : ℝ) (σ : E → Measure S)
    (jumpP jumpQ : E → S → ℝ) : ℝ :=
  β * meanArea * ∑ e, (∫ x, jumpP e x * jumpQ e x ∂σ e) / (σ e Set.univ).toReal

/-- A test that is constant across every internal facet contributes no jump
stabilization term. -/
theorem stokesJumpStabilization_eq_zero_of_testJumps_zero (β meanArea : ℝ)
    (σ : E → Measure S) (jumpP jumpQ : E → S → ℝ) (hq : ∀ e, jumpQ e =ᵐ[σ e] 0) :
    stokesJumpStabilization β meanArea σ jumpP jumpQ = 0 := by
  have hzero (e : E) : (∫ x, jumpP e x * jumpQ e x ∂σ e) = 0 := by
    rw [← integral_zero (μ := σ e) (G := ℝ)]
    exact integral_congr_ae ((hq e).mono fun x hx => by simp [hx])
  simp [stokesJumpStabilization, hzero]

end JumpForm

section FourCellAssembly

open scoped Matrix Interval

/-- The southwest, southeast, northeast and northwest rectangles are
parameterized outward from their common center. -/
def q1p0MacroelementCellSign (i : Fin 4) : ℝ × ℝ :=
  ![(-1, -1), (1, -1), (1, 1), (-1, 1)] i

private theorem q1p0MacroelementCellSign_sq (i : Fin 4) :
    (q1p0MacroelementCellSign i).1 ^ 2 = 1 ∧ (q1p0MacroelementCellSign i).2 ^ 2 = 1 := by
  fin_cases i <;> norm_num [q1p0MacroelementCellSign]

/-- The restriction of the center-node $Q_1$ shape to one of the four
physical cells, written in Cartesian coordinates about the interior node. -/
noncomputable def q1p0MacroelementCenterShape (hx hy : ℝ) (i : Fin 4) (x y : ℝ) : ℝ :=
  (1 - (q1p0MacroelementCellSign i).1 * x / hx) *
    (1 - (q1p0MacroelementCellSign i).2 * y / hy)

/-- The signed affine map from the unit reference square to the given
cell. Its two signs agree with the pressure order of (3.65). -/
noncomputable def q1p0MacroelementCellMap (hx hy : ℝ) (i : Fin 4) (ξ η : ℝ) : ℝ × ℝ :=
  ((q1p0MacroelementCellSign i).1 * hx * ξ, (q1p0MacroelementCellSign i).2 * hy * η)

private theorem q1p0MacroelementCellMap_coord {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (i : Fin 4) (ξ η : ℝ) :
    (q1p0MacroelementCellSign i).1 * (q1p0MacroelementCellMap hx hy i ξ η).1 / hx = ξ ∧
    (q1p0MacroelementCellSign i).2 * (q1p0MacroelementCellMap hx hy i ξ η).2 / hy = η := by
  obtain ⟨h₁, h₂⟩ := q1p0MacroelementCellSign_sq i
  constructor
  · apply (div_eq_iff hxpos.ne').mpr
    change (q1p0MacroelementCellSign i).1 * ((q1p0MacroelementCellSign i).1 * hx * ξ) = ξ * hx
    rw [show (q1p0MacroelementCellSign i).1 * ((q1p0MacroelementCellSign i).1 * hx * ξ) =
      (q1p0MacroelementCellSign i).1 ^ 2 * (ξ * hx) by ring, h₁, one_mul]
  · apply (div_eq_iff hypos.ne').mpr
    change (q1p0MacroelementCellSign i).2 * ((q1p0MacroelementCellSign i).2 * hy * η) = η * hy
    rw [show (q1p0MacroelementCellSign i).2 * ((q1p0MacroelementCellSign i).2 * hy * η) =
      (q1p0MacroelementCellSign i).2 ^ 2 * (η * hy) by ring, h₂, one_mul]

/-- In reference coordinates the center shape is the product of the two
endpoint hats. It is one at the center and vanishes on both exterior edges. -/
theorem q1p0MacroelementCenterShape_pullback {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (i : Fin 4) (ξ η : ℝ) :
    q1p0MacroelementCenterShape hx hy i (q1p0MacroelementCellMap hx hy i ξ η).1
      (q1p0MacroelementCellMap hx hy i ξ η).2 = (1 - ξ) * (1 - η) := by
  obtain ⟨h₁, h₂⟩ := q1p0MacroelementCellMap_coord hxpos hypos i ξ η
  rw [q1p0MacroelementCenterShape, h₁, h₂]

/-- Cartesian partial derivatives of the center shape, pulled back to the
reference square. The opposite signs on opposite cells are retained. -/
theorem q1p0MacroelementCenterShape_derivatives {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (i : Fin 4) (ξ η : ℝ) :
    let xy := q1p0MacroelementCellMap hx hy i ξ η
    deriv (fun x => q1p0MacroelementCenterShape hx hy i x xy.2) xy.1 =
        (-(q1p0MacroelementCellSign i).1 / hx) * (1 - η) ∧
      deriv (fun y => q1p0MacroelementCenterShape hx hy i xy.1 y) xy.2 =
        (-(q1p0MacroelementCellSign i).2 / hy) * (1 - ξ) := by
  let xy := q1p0MacroelementCellMap hx hy i ξ η
  obtain ⟨h₁, h₂⟩ := q1p0MacroelementCellMap_coord hxpos hypos i ξ η
  constructor
  · have hd := ((hasDerivAt_id xy.1).const_mul (q1p0MacroelementCellSign i).1).div_const hx
    have hp := (hd.const_sub 1).mul_const (1 - (q1p0MacroelementCellSign i).2 * xy.2 / hy)
    change deriv (fun x => q1p0MacroelementCenterShape hx hy i x xy.2) xy.1 = _
    rw [show deriv (fun x => q1p0MacroelementCenterShape hx hy i x xy.2) xy.1 =
      (-( (q1p0MacroelementCellSign i).1 * 1 / hx)) *
        (1 - (q1p0MacroelementCellSign i).2 * xy.2 / hy) from hp.deriv]
    rw [show (q1p0MacroelementCellSign i).2 * xy.2 / hy = η from h₂, mul_one, neg_div]
  · have hd := ((hasDerivAt_id xy.2).const_mul (q1p0MacroelementCellSign i).2).div_const hy
    have hp := (hd.const_sub 1).const_mul (1 - (q1p0MacroelementCellSign i).1 * xy.1 / hx)
    change deriv (fun y => q1p0MacroelementCenterShape hx hy i xy.1 y) xy.2 = _
    rw [show deriv (fun y => q1p0MacroelementCenterShape hx hy i xy.1 y) xy.2 =
      (1 - (q1p0MacroelementCellSign i).1 * xy.1 / hx) *
        (-((q1p0MacroelementCellSign i).2 * 1 / hy)) from hp.deriv]
    rw [show (q1p0MacroelementCellSign i).1 * xy.1 / hx = ξ from h₁, mul_one, neg_div, mul_comm]

/-- Integration of pulled-back data with the absolute Jacobian of a
congruent macroelement cell. -/
noncomputable def q1p0MacroelementCellIntegral (hx hy : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (hx * hy) * (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, f ξ η)

/-- Changing variables on the two signed rectangle axes gives the pulled-back
cell integral. The two orientation signs convert the iterated interval
integrals to the usual unoriented integral. -/
theorem q1p0MacroelementCellIntegral_eq_cartesian (hx hy : ℝ)
    (i : Fin 4) (f : ℝ → ℝ → ℝ) :
    let sx := (q1p0MacroelementCellSign i).1
    let sy := (q1p0MacroelementCellSign i).2
    q1p0MacroelementCellIntegral hx hy
        (fun ξ η => f (q1p0MacroelementCellMap hx hy i ξ η).1
          (q1p0MacroelementCellMap hx hy i ξ η).2) =
      (sx * sy) * (∫ x in (0 : ℝ)..(sx * hx), ∫ y in (0 : ℝ)..(sy * hy), f x y) := by
  let sx := (q1p0MacroelementCellSign i).1
  let sy := (q1p0MacroelementCellSign i).2
  obtain ⟨hsx, hsy⟩ := q1p0MacroelementCellSign_sq i
  have hfac : hx * hy = (sx * sy) * ((sx * hx) * (sy * hy)) := by
    change (q1p0MacroelementCellSign i).1 ^ 2 = 1 at hsx
    change (q1p0MacroelementCellSign i).2 ^ 2 = 1 at hsy
    calc
      _ = (sx ^ 2 * sy ^ 2) * (hx * hy) := by
        rw [show sx ^ 2 = 1 from hsx, show sy ^ 2 = 1 from hsy, one_mul, one_mul]
      _ = _ := by ring
  let I := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f ((sx * hx) * x) ((sy * hy) * y)
  change (hx * hy) * I = _
  rw [hfac]
  calc
    _ = (sx * sy) * ((sx * hx) * ((sy * hy) * I)) := by ring
    _ = _ := by
      dsimp only [I]
      have hinner (x : ℝ) :
          (sy * hy) * (∫ y in (0 : ℝ)..1, f x ((sy * hy) * y)) =
            ∫ y in (0 : ℝ)..(sy * hy), f x y := by
        simpa only [smul_eq_mul, mul_zero, mul_one] using
          (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (f x) (sy * hy))
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [hinner]
      congr 1
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (fun x => ∫ y in (0 : ℝ)..(sy * hy), f x y) (sx * hx))

private theorem q1p0CellIntegral_separable (hx hy : ℝ) (f g : ℝ → ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun ξ η => f ξ * g η) =
      (hx * hy) * ((∫ ξ in (0 : ℝ)..1, f ξ) * (∫ η in (0 : ℝ)..1, g η)) := by
  unfold q1p0MacroelementCellIntegral
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]

private theorem q1p0_hat_moment (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n) = 1 / (n + 1 : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => t ^ n) 1
  simp only [sub_self, sub_zero] at h
  rw [h, integral_pow]
  simp

private theorem q1p0_integral_const (r : ℝ) : (∫ _ in (0 : ℝ)..1, r) = r := by
  simp [intervalIntegral.integral_const]

private theorem q1p0_cell_firstMoment (hx hy d : ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun _ η => d * (1 - η)) =
      (hx * hy) * (d * (1 / 2)) := by
  rw [q1p0CellIntegral_separable, q1p0_integral_const]
  have hm := q1p0_hat_moment 1
  norm_num at hm
  rw [hm]

private theorem q1p0_cell_firstMoment_swap (hx hy d : ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun ξ _ => d * (1 - ξ)) =
      (hx * hy) * (d * (1 / 2)) := by
  have hf : (fun ξ (_ : ℝ) => d * (1 - ξ)) = fun ξ _ => (1 - ξ) * d := by
    funext ξ η
    ring
  rw [hf, q1p0CellIntegral_separable, q1p0_integral_const]
  have hm := q1p0_hat_moment 1
  norm_num at hm
  rw [hm, mul_comm (1 / 2 : ℝ) d]

private theorem q1p0_cell_secondMoment (hx hy d : ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun _ η => (d * (1 - η)) ^ 2) =
      (hx * hy) * (d ^ 2 * (1 / 3)) := by
  simp_rw [mul_pow]
  rw [q1p0CellIntegral_separable, q1p0_integral_const]
  have hm := q1p0_hat_moment 2
  norm_num at hm
  rw [hm]

private theorem q1p0_cell_secondMoment_swap (hx hy d : ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun ξ _ => (d * (1 - ξ)) ^ 2) =
      (hx * hy) * (d ^ 2 * (1 / 3)) := by
  have hf : (fun ξ (_ : ℝ) => (d * (1 - ξ)) ^ 2) = fun ξ _ => (1 - ξ) ^ 2 * d ^ 2 := by
    funext ξ η
    ring
  rw [hf, q1p0CellIntegral_separable, q1p0_integral_const]
  have hm := q1p0_hat_moment 2
  norm_num at hm
  rw [hm, mul_comm (1 / 3 : ℝ) (d ^ 2)]

/-- **Equations (3.65), (3.67), and (9.52)** of [elman2014finite].
Integration of the center-node shape and its Cartesian derivatives over
the four congruent cells yields the divergence rows, stiffness diagonal,
and velocity mass. The component blocks are diagonal because the two
component basis vectors are orthogonal. -/
theorem q1p0MacroelementAssembly {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy) :
    let dx (i : Fin 4) (ξ η : ℝ) :=
      deriv (fun x => q1p0MacroelementCenterShape hx hy i x (q1p0MacroelementCellMap hx hy i ξ η).2)
        (q1p0MacroelementCellMap hx hy i ξ η).1
    let dy (i : Fin 4) (ξ η : ℝ) :=
      deriv (fun y => q1p0MacroelementCenterShape hx hy i (q1p0MacroelementCellMap hx hy i ξ η).1 y)
        (q1p0MacroelementCellMap hx hy i ξ η).2
    let mass := ∑ i : Fin 4, q1p0MacroelementCellIntegral hx hy (fun ξ η =>
      (q1p0MacroelementCenterShape hx hy i (q1p0MacroelementCellMap hx hy i ξ η).1
        (q1p0MacroelementCellMap hx hy i ξ η).2) ^ 2)
    let stiffness := ∑ i : Fin 4,
      (q1p0MacroelementCellIntegral hx hy (fun ξ η => (dx i ξ η) ^ 2) +
        q1p0MacroelementCellIntegral hx hy (fun ξ η => (dy i ξ η) ^ 2))
    (Matrix.of fun (j : Fin 2) (i : Fin 4) =>
      ![q1p0MacroelementCellIntegral hx hy (fun ξ η => -dx i ξ η),
        q1p0MacroelementCellIntegral hx hy (fun ξ η => -dy i ξ η)] j) =
        q1p0DivergenceTranspose hx hy ∧
      stiffness = q1p0ViscousDiagonal hx hy ∧
      diagonal (fun _ : Fin 2 => mass) = q1p0MacroelementVelocityMass hx hy := by
  dsimp only
  have hDx (i : Fin 4) (ξ η : ℝ) := (q1p0MacroelementCenterShape_derivatives hxpos hypos i ξ η).1
  have hDy (i : Fin 4) (ξ η : ℝ) := (q1p0MacroelementCenterShape_derivatives hxpos hypos i ξ η).2
  simp_rw [hDx, hDy, q1p0MacroelementCenterShape_pullback hxpos hypos]
  constructor
  · ext j i
    fin_cases j
    · change q1p0MacroelementCellIntegral hx hy (fun _ η =>
        -((-(q1p0MacroelementCellSign i).1 / hx) * (1 - η))) = _
      simp_rw [← neg_mul, neg_div, neg_neg, q1p0_cell_firstMoment]
      fin_cases i <;> norm_num [q1p0MacroelementCellSign, q1p0DivergenceTranspose] <;>
        field_simp [hxpos.ne']
    · change q1p0MacroelementCellIntegral hx hy (fun ξ _ =>
        -((-(q1p0MacroelementCellSign i).2 / hy) * (1 - ξ))) = _
      simp_rw [← neg_mul, neg_div, neg_neg, q1p0_cell_firstMoment_swap]
      fin_cases i <;> norm_num [q1p0MacroelementCellSign, q1p0DivergenceTranspose] <;>
        field_simp [hypos.ne']
  · constructor
    · simp_rw [q1p0_cell_secondMoment, q1p0_cell_secondMoment_swap]
      norm_num [q1p0MacroelementCellSign, Fin.sum_univ_succ, q1p0ViscousDiagonal]
      field_simp [hxpos.ne', hypos.ne']
      ring
    · simp_rw [mul_pow, q1p0CellIntegral_separable, q1p0_hat_moment]
      rw [q1p0MacroelementVelocityMass, Matrix.smul_one_eq_diagonal]
      congr 1
      funext i
      norm_num [Fin.sum_univ_succ]
      ring

/-- The pressure integral and squared $L^2$ norm for the four cell constants.
Thus orthogonality to the constant mode is the physical mean-zero condition
when the two cell widths are positive. -/
theorem q1p0MacroelementPressure_moments (hx hy : ℝ) (p : Fin 4 → ℝ) :
    (∑ i : Fin 4, q1p0MacroelementCellIntegral hx hy (fun _ _ => p i)) =
        (hx * hy) * (q1p0PressureModes 0 ⬝ᵥ p) ∧
      (∑ i : Fin 4, q1p0MacroelementCellIntegral hx hy (fun _ _ => (p i) ^ 2)) =
        (hx * hy) * (p ⬝ᵥ p) := by
  simp only [q1p0MacroelementCellIntegral, q1p0_integral_const, ← Finset.mul_sum, dotProduct]
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> simp [q1p0PressureModes]
  · simp [pow_two]

end FourCellAssembly

section FourCellJumps

open scoped Matrix

/-- The oriented pressure jump across the edge joining consecutive cells
in the cyclic ordering of Figure 3.10. -/
def q1p0AdjacentPressureJump (p : Fin 4 → ℝ) (e : Fin 4) : ℝ :=
  p e - p (e + 1)

/-- The two pressure vectors pair through exactly the four internal edges
of the congruent rectangular macroelement. -/
theorem q1p0JumpStabilization_bilinear (a : ℝ) (p q : Fin 4 → ℝ) :
    q ⬝ᵥ (q1p0JumpStabilization a *ᵥ p) =
      a * ∑ e, q1p0AdjacentPressureJump p e * q1p0AdjacentPressureJump q e := by
  simp [q1p0JumpStabilization, q1p0AdjacentPressureJump, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- Interior-edge lengths in cyclic order. The first and third edges are
vertical, and the other two are horizontal. -/
def q1p0MacroelementEdgeLength (hx hy : ℝ) : Fin 4 → ℝ :=
  ![hy, hx, hy, hx]

/-- The normalized edge integrals in (3.84) are the adjacent-cell products.
Arclength on each edge is parameterized by the interval from zero to its length. -/
theorem q1p0MacroelementJump_form {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (β : ℝ) (p q : Fin 4 → ℝ) :
    stokesJumpStabilization β (hx * hy)
      (fun e => volume.restrict (Set.Icc 0 (q1p0MacroelementEdgeLength hx hy e)))
      (fun e _ => q1p0AdjacentPressureJump p e)
      (fun e _ => q1p0AdjacentPressureJump q e) =
      β * (q ⬝ᵥ (q1p0JumpStabilization (hx * hy) *ᵥ p)) := by
  have he (e : Fin 4) : 0 < q1p0MacroelementEdgeLength hx hy e := by
    fin_cases e <;> first | exact hxpos | exact hypos
  have hm (e : Fin 4) :
      (volume.restrict (Set.Icc 0 (q1p0MacroelementEdgeLength hx hy e)) Set.univ).toReal =
        q1p0MacroelementEdgeLength hx hy e := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (he e).le]
  have hj (e : Fin 4) :
      (∫ _, q1p0AdjacentPressureJump p e * q1p0AdjacentPressureJump q e
          ∂(volume.restrict (Set.Icc 0 (q1p0MacroelementEdgeLength hx hy e)))) /
          ((volume.restrict (Set.Icc 0 (q1p0MacroelementEdgeLength hx hy e))) Set.univ).toReal =
        q1p0AdjacentPressureJump p e * q1p0AdjacentPressureJump q e := by
    rw [integral_const, Measure.real, hm, smul_eq_mul, mul_div_cancel_left₀ _ (he e).ne']
  simp only [stokesJumpStabilization, hj, q1p0JumpStabilization_bilinear, mul_assoc]

/-- The congruent four-cell specialization of Lemma 3.12 has lower constant
two before applying the ideal factor one quarter. The pressure mass is the
common cell area times the coefficient square sum. -/
theorem q1p0MacroelementJump_meanZero_lower {a : ℝ} (ha : 0 ≤ a)
    (p : Fin 4 → ℝ) (hp : q1p0PressureModes 0 ⬝ᵥ p = 0) :
    2 * (a * (p ⬝ᵥ p)) ≤ p ⬝ᵥ (q1p0JumpStabilization a *ᵥ p) := by
  have hz : p 3 = -(p 0 + p 1 + p 2) := by
    simp [q1p0PressureModes, dotProduct, Fin.sum_univ_succ] at hp
    linarith only [hp]
  rw [q1p0JumpStabilization_energy]
  have h : 2 * (p ⬝ᵥ p) ≤
      (p 0 - p 1)^2 + (p 1 - p 2)^2 + (p 2 - p 3)^2 + (p 3 - p 0)^2 := by
    simp [dotProduct, Fin.sum_univ_succ, hz]
    nlinarith only [sq_nonneg (p 0 + p 2)]
  rw [← mul_assoc, mul_comm 2 a, mul_assoc]
  exact mul_le_mul_of_nonneg_left h ha

end FourCellJumps

section SixCellPatch

open scoped Matrix

/-- The jump matrix on the equal-area $2\times3$ patch, with the cells ordered
row by row. The graph Laplacian is multiplied by the common cell area. -/
def q1p0SixCellJumpStabilization (a : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  a • !![2, -1, 0, -1, 0, 0;
        -1, 3, -1, 0, -1, 0;
        0, -1, 2, 0, 0, -1;
        -1, 0, 0, 2, -1, 0;
        0, -1, 0, -1, 3, -1;
        0, 0, -1, 0, -1, 2]

/-- The highest-frequency product mode of the two path graphs. -/
def q1p0SixCellJumpMode : Fin 6 → ℝ :=
  ![1, -2, 1, -1, 2, -1]

theorem q1p0SixCellJumpStabilization_mulVec_mode (a : ℝ) :
    q1p0SixCellJumpStabilization a *ᵥ q1p0SixCellJumpMode = (5 * a) • q1p0SixCellJumpMode := by
  funext i
  fin_cases i <;>
    simp [q1p0SixCellJumpStabilization, q1p0SixCellJumpMode, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- The four-cell ideal parameter need not bound the jump matrix by the pressure
mass on a larger patch. The six-cell mode has relative eigenvalue $5/4$. -/
theorem q1p0SixCellJumpStabilization_not_massBound {a : ℝ} (ha : 0 < a) :
    ∃ p : Fin 6 → ℝ, a * (p ⬝ᵥ p) <
      (1 / 4) * (p ⬝ᵥ (q1p0SixCellJumpStabilization a *ᵥ p)) := by
  refine ⟨q1p0SixCellJumpMode, ?_⟩
  rw [q1p0SixCellJumpStabilization_mulVec_mode, dotProduct_smul]
  have hmode : q1p0SixCellJumpMode ⬝ᵥ q1p0SixCellJumpMode = 12 := by
    norm_num [q1p0SixCellJumpMode, dotProduct, Fin.sum_univ_succ]
  rw [hmode]
  change a * 12 < (1 / 4) * (5 * a * 12)
  linarith

end SixCellPatch

end ElmanSilvesterWathen.Chapter03
