/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Singular
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Elman, Silvester and Wathen, Section 9.3: Performance and analysis

The coefficient map applies the Picard matrix frozen at the current velocity to that same iterate.
The pressure stabilization is independent of the wind. The enclosed-flow algebra uses the Euclidean
constant-mode gauge. The projected PCD response is defined with an invertible gauge Laplacian, and
the transport factor is checked under a positive quadratic form on the gauge. The kernel condition
in (9.68) is membership in the constant-pressure line. This material accompanies Chapter 9 of
[elman2014finite].

## Not formalized

* **Theorem 9.9, physical mesh-uniform PCD estimates.** The spectral annulus requires
  uniform transport estimates for the auxiliary pressure operators on the chosen meshes.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix

section Nonlinear

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Equation (9.61)** of [elman2014finite]. Evaluate the velocity block
at the current coefficient vector, then apply the resulting saddle matrix.
For a prescribed essential lift, the velocity block is evaluated at the
lifted velocity and the corresponding lift terms enter the residual. -/
noncomputable def discreteNavierStokesNonlinearMap
    (F : (n → ℝ) → Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (x : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ (n ⊕ m) :=
  (navierStokesSystemMatrix (F fun i => x (Sum.inl i)) B C).toEuclideanLin x

/-- The relative nonlinear stopping rule in (9.62) of [elman2014finite].
The reported outer tolerance is $10^{-5}$. This inequality also applies
when the right-hand side is zero. -/
def navierStokesRelativeStopping
    (G : EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ (n ⊕ m))
    (b x : EuclideanSpace ℝ (n ⊕ m)) (ε : ℝ) : Prop :=
  ‖b - G x‖ ≤ ε * ‖b‖


/-- The reported nonlinear stopping criterion in (9.62) of [elman2014finite]. -/
def equation_9_62
    (G : EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ (n ⊕ m))
    (b x : EuclideanSpace ℝ (n ⊕ m)) : Prop :=
  navierStokesRelativeStopping G b x (1 / 100000)

/-- The common initial iterate for the reported nonlinear solvers drops
convection and solves the discrete Stokes system. This definition uses the
matrix inverse on the pressure space with its gauge already imposed. -/
noncomputable def discreteStokesInitialIterate (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ν : ℝ)
    (b : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ (n ⊕ m) :=
  ((navierStokesSystemMatrix (ν • A) B C)⁻¹).toEuclideanLin b

/-- The Stokes initial iterate solves the linearized system when it is invertible. -/
theorem discreteStokesInitialIterate_solves (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ν : ℝ) (h : IsUnit (navierStokesSystemMatrix (ν • A) B C))
    (b : EuclideanSpace ℝ (n ⊕ m)) :
    (navierStokesSystemMatrix (ν • A) B C).toEuclideanLin
      (discreteStokesInitialIterate A B C ν b) = b := by
  rw [discreteStokesInitialIterate, ← toEuclideanLin_mul_apply, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp h), toEuclideanLin_one, LinearMap.id_apply]

/-- The reported initial correction solve uses a zero initial increment
and a residual tolerance of $10^{-6}$ relative to the correction load. -/
def navierStokesLinearCorrectionStopping (J : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (r correction : EuclideanSpace ℝ (n ⊕ m)) : Prop :=
  navierStokesRelativeStopping J.toEuclideanLin r correction (1 / 1000000)

end Nonlinear

section RightPreconditioning

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The response of the triangular preconditioner in (9.64) of
[elman2014finite]. The pressure inverse action can be defined on a gauge
and extended by zero on constant pressures. -/
noncomputable def navierStokesTriangularResponse (M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (J : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks M⁻¹ (M⁻¹ * Bᵀ * J) 0 (-J)

/-- Applying the triangular response solves for the velocity against the
pressure-corrected upper row and gives the signed pressure response. -/
theorem navierStokesTriangularResponse_mulVec (M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (J : Matrix m m ℝ) (u : n → ℝ) (p : m → ℝ) :
    navierStokesTriangularResponse M B J *ᵥ Sum.elim u p =
      Sum.elim (M⁻¹ *ᵥ (u + Bᵀ *ᵥ (J *ᵥ p))) (-(J *ᵥ p)) := by
  simp only [navierStokesTriangularResponse, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, zero_add, neg_mulVec, mulVec_add, mulVec_mulVec,
    Matrix.mul_assoc]

/-- **Equation (9.64)** of [elman2014finite]. Right multiplication by the
triangular response displays all four blocks, including pressure stabilization. -/
theorem equation_9_64 (F M : Matrix n n ℝ) (B : Matrix m n ℝ) (C J : Matrix m m ℝ) :
    navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J =
      fromBlocks (F * M⁻¹) ((F * M⁻¹ - 1) * Bᵀ * J)
        (B * M⁻¹) ((B * M⁻¹ * Bᵀ + C) * J) := by
  simp only [navierStokesSystemMatrix, navierStokesTriangularResponse, fromBlocks_multiply,
    Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_mul_neg, sub_eq_add_neg, Matrix.add_mul,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The pressure row in (9.65) is orthogonal to the constant mode when both
divergence transpose and stabilization transpose annihilate that mode. -/
theorem equation_9_65 (F M : Matrix n n ℝ) (B : Matrix m n ℝ) (C J : Matrix m m ℝ)
    (c : m → ℝ) (hB : Bᵀ *ᵥ c = 0) (hC : Cᵀ *ᵥ c = 0)
    (u : n → ℝ) (p : m → ℝ) :
    c ⬝ᵥ (((navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J)
      *ᵥ Sum.elim u p) ∘ Sum.inr) = 0 := by
  have hb (v : n → ℝ) : c ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB, zero_dotProduct]
  have hc (q : m → ℝ) : c ⬝ᵥ (C *ᵥ q) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, zero_dotProduct]
  simp only [equation_9_64, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    ← mulVec_mulVec, add_mulVec, dotProduct_add, hb, hc, add_zero]


/-- For a compatible load, every Arnoldi vector of the right-preconditioned
system lies in the Euclidean pressure gauge of (9.65). -/
theorem equation_9_65_arnoldi [DecidableEq m] (F M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C J : Matrix m m ℝ) (c : m → ℝ) (hB : Bᵀ *ᵥ c = 0) (hC : Cᵀ *ᵥ c = 0)
    (b x : EuclideanSpace ℝ (n ⊕ m)) (j : ℕ) :
    let K := navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J
    let H := K.toEuclideanLin
    b ∈ LinearMap.range H → c ⬝ᵥ ((Arnoldi.vec H (b - H x) j).ofLp ∘ Sum.inr) = 0 := by
  intro K H hb
  have hr : b - H x ∈ LinearMap.range H := (LinearMap.range H).sub_mem hb ⟨x, rfl⟩
  have hw := Krylov.fullSubspace_le_range H hr
    (Krylov.subspace_le_fullSubspace H (b - H x) (j + 1) (Arnoldi.vec_mem_subspace H _ j))
  obtain ⟨y, hy⟩ := hw
  have he : Sum.elim (y.ofLp ∘ Sum.inl) (y.ofLp ∘ Sum.inr) = y.ofLp := by
    funext i
    cases i <;> rfl
  rw [← hy, ofLp_toEuclideanLin, ← he]
  exact equation_9_65 F M B C J c hB hC _ _

/-- **Equation (9.66)** of [elman2014finite]. This is the orthogonal
projection onto the pressure gauge perpendicular to the given constant mode.
Its coefficient vector can depend on the chosen pressure basis. -/
noncomputable def constantPressureOrthogonalProjection [DecidableEq m] (c : m → ℝ) :
    Matrix m m ℝ :=
  1 - (c ⬝ᵥ c)⁻¹ • vecMulVec c c

/-- The constant-mode projection removes exactly the component parallel to $c$. -/
theorem constantPressureOrthogonalProjection_apply [DecidableEq m] (c p : m → ℝ) :
    constantPressureOrthogonalProjection c *ᵥ p = p - ((c ⬝ᵥ p) / (c ⬝ᵥ c)) • c := by
  rw [constantPressureOrthogonalProjection, sub_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_eq_mul_inv, mul_comm]

/-- The pressure projection takes values orthogonal to the constant mode
and fixes every vector in that gauge. -/
theorem constantPressureOrthogonalProjection_gauge [DecidableEq m] {c : m → ℝ} (hc : c ≠ 0)
    (p : m → ℝ) :
    c ⬝ᵥ (constantPressureOrthogonalProjection c *ᵥ p) = 0 ∧
    (c ⬝ᵥ p = 0 → constantPressureOrthogonalProjection c *ᵥ p = p) := by
  rw [constantPressureOrthogonalProjection_apply]
  constructor
  · have hcc : c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_self_eq_zero.mp h)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc, sub_self]
  · intro hp
    rw [hp, zero_div, zero_smul, sub_zero]

end RightPreconditioning


section EnclosedPressure

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The Euclidean pressure gauge is the hyperplane perpendicular to the
coefficient vector of the constant pressure mode. -/
def enclosedPressureGauge (c : m → ℝ) : Submodule ℝ (m → ℝ) :=
  LinearMap.ker (dotProductBilin ℝ ℝ c)

/-- A pressure belongs to the enclosed-domain gauge exactly when its mean over the domain is zero.
-/
@[simp] theorem mem_enclosedPressureGauge (c p : m → ℝ) :
    p ∈ enclosedPressureGauge c ↔ c ⬝ᵥ p = 0 := Iff.rfl

/-- Euclidean projection into the constant-pressure gauge. -/
noncomputable def enclosedPressureGaugeProjection [DecidableEq m] (c : m → ℝ) (hc : c ≠ 0) :
    (m → ℝ) →ₗ[ℝ] enclosedPressureGauge c :=
  (constantPressureOrthogonalProjection c).mulVecLin.codRestrict (enclosedPressureGauge c)
    (fun p => (mem_enclosedPressureGauge c _).mpr
      (constantPressureOrthogonalProjection_gauge hc p).1)

/-- Pressure projection fixes every vector already in the gauge. -/
theorem enclosedPressureGaugeProjection_fixed [DecidableEq m] (c : m → ℝ) (hc : c ≠ 0)
    (p : enclosedPressureGauge c) : enclosedPressureGaugeProjection c hc p = p := by
  apply Subtype.ext
  exact (constantPressureOrthogonalProjection_gauge hc p).2
    ((mem_enclosedPressureGauge c p).mp p.property)

/-- The kernel of Euclidean pressure projection is the constant line. -/
theorem enclosedPressureGaugeProjection_eq_zero_iff [DecidableEq m] (c : m → ℝ) (hc : c ≠ 0)
    (p : m → ℝ) :
    enclosedPressureGaugeProjection c hc p = 0 ↔ ∃ a : ℝ, p = a • c := by
  rw [Subtype.ext_iff]
  change constantPressureOrthogonalProjection c *ᵥ p = 0 ↔ _
  rw [constantPressureOrthogonalProjection_apply]
  constructor
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩
  · rintro ⟨a, rfl⟩
    have hc₀ : c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_self_eq_zero.mp h)
    rw [dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hc₀, sub_self]

/-- The projected pressure convection–diffusion factor of the enclosed-flow
preconditioner, including the pressure mass solve on its input. -/
noncomputable def enclosedPCDTransportOnGauge [DecidableEq m] (c : m → ℝ) (hc : c ≠ 0)
    (Qp Fp : Matrix m m ℝ) : Module.End ℝ (enclosedPressureGauge c) :=
  (enclosedPressureGaugeProjection c hc).comp
    ((Fp * Qp⁻¹).mulVecLin.comp (enclosedPressureGauge c).subtype)

/-- A positive-definite pressure mass and positivity of the pressure transport
quadratic form on the gauge imply injectivity after projection, even when the
transport range contains a constant component. -/
theorem enclosedPCDTransportOnGauge_injective [DecidableEq m] (c : m → ℝ) (hc : c ≠ 0)
    (Qp Fp : Matrix m m ℝ) (hQ : Qp.PosDef) (hFc : Fp *ᵥ c = 0)
    (hF : ∀ p ∈ enclosedPressureGauge c, p ≠ 0 → 0 < p ⬝ᵥ (Fp *ᵥ p)) :
    Function.Injective (enclosedPCDTransportOnGauge c hc Qp Fp) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro p hp
  let z := Qp⁻¹ *ᵥ (p : m → ℝ)
  let zg := enclosedPressureGaugeProjection c hc z
  let α := (c ⬝ᵥ z) / (c ⬝ᵥ c)
  have hzg : (zg : m → ℝ) = z - α • c := constantPressureOrthogonalProjection_apply c z
  have hFzg : Fp *ᵥ (zg : m → ℝ) = Fp *ᵥ z := by
    rw [hzg, mulVec_sub, mulVec_smul, hFc, smul_zero, sub_zero]
  have hzero := LinearMap.mem_ker.mp hp
  change enclosedPressureGaugeProjection c hc ((Fp * Qp⁻¹) *ᵥ (p : m → ℝ)) = 0 at hzero
  rw [← mulVec_mulVec] at hzero
  obtain ⟨β, hβ⟩ := (enclosedPressureGaugeProjection_eq_zero_iff c hc (Fp *ᵥ z)).mp hzero
  have hzorth : (zg : m → ℝ) ⬝ᵥ c = 0 := by
    rw [dotProduct_comm]
    exact (mem_enclosedPressureGauge c zg).mp zg.property
  have hquad : (zg : m → ℝ) ⬝ᵥ (Fp *ᵥ (zg : m → ℝ)) = 0 := by
    rw [hFzg, hβ, dotProduct_smul, smul_eq_mul, hzorth, mul_zero]
  have hzgzero : (zg : m → ℝ) = 0 := by
    by_contra hn
    exact (hF zg zg.property hn).ne' hquad
  have hz : z = α • c := sub_eq_zero.mp (hzg.symm.trans hzgzero)
  have hpc : (p : m → ℝ) = α • (Qp *ᵥ c) := by
    rw [← mulVec_smul, ← hz]
    exact (mulVec_nonsing_inv_mulVec hQ.isUnit _).symm
  have hnorm : 0 < c ⬝ᵥ (Qp *ᵥ c) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hc
  have hα := (mem_enclosedPressureGauge c p).mp p.property
  rw [hpc, dotProduct_smul, smul_eq_mul] at hα
  have hαzero := (mul_eq_zero.mp hα).resolve_right hnorm.ne'
  apply Subtype.ext
  simpa only [hαzero, zero_smul, Submodule.coe_zero] using hpc

/-- **Equation (9.66)** of [elman2014finite]. Apply the inverse pressure
Laplacian on the gauge to the projected transport load. Extend the action
to the entire pressure space by zero on the constant line. -/
noncomputable def pcd_inverse_on_enclosed_pressure_gauge [DecidableEq m]
    (c : m → ℝ) (hc : c ≠ 0) (Qp Fp : Matrix m m ℝ)
    (Ap : enclosedPressureGauge c ≃ₗ[ℝ] enclosedPressureGauge c) : Module.End ℝ (m → ℝ) :=
  (enclosedPressureGauge c).subtype.comp
    (Ap.symm.toLinearMap.comp
      ((enclosedPCDTransportOnGauge c hc Qp Fp).comp (enclosedPressureGaugeProjection c hc)))

/-- An injective projected pressure transport factor gives a bijective PCD
response on the gauge and the constant-line kernel on the full pressure space. -/
theorem enclosedPCDResponse_gauge [DecidableEq m]
    (c : m → ℝ) (hc : c ≠ 0) (Qp Fp : Matrix m m ℝ)
    (Ap : enclosedPressureGauge c ≃ₗ[ℝ] enclosedPressureGauge c)
    (htrans : Function.Injective (enclosedPCDTransportOnGauge c hc Qp Fp)) :
    let J := pcd_inverse_on_enclosed_pressure_gauge c hc Qp Fp Ap
    (∀ p, J p ∈ enclosedPressureGauge c) ∧
    (∀ p, J p = 0 ↔ ∃ a : ℝ, p = a • c) ∧
    ∃ e : enclosedPressureGauge c ≃ₗ[ℝ] enclosedPressureGauge c,
      ∀ p, (e p : m → ℝ) = J p := by
  intro J
  let proj := enclosedPressureGaugeProjection c hc
  let trans := enclosedPCDTransportOnGauge c hc Qp Fp
  let S := Ap.symm.toLinearMap.comp trans
  have hS : Function.Injective S := Ap.symm.injective.comp htrans
  refine ⟨fun p => (S (proj p)).property, ?_, ?_⟩
  · intro p
    have hproj := enclosedPressureGaugeProjection_eq_zero_iff c hc p
    change ((S (proj p) : enclosedPressureGauge c) : m → ℝ) = 0 ↔ _
    rw [← Submodule.coe_zero (p := enclosedPressureGauge c), Subtype.val_injective.eq_iff,
      ← S.map_zero, hS.eq_iff]
    exact hproj
  · refine ⟨LinearEquiv.ofBijective S ⟨hS, (LinearMap.injective_iff_surjective).mp hS⟩, ?_⟩
    intro p
    change (S p : m → ℝ) = (S (proj p) : m → ℝ)
    rw [enclosedPressureGaugeProjection_fixed c hc p]

/-- Strict positivity of the velocity quadratic form passes to the inverse.
The argument substitutes $y=F^{-1}x$ and exchanges the two factors of the
real dot product. -/
theorem navierStokesInverse_quadratic_pos (F : Matrix n n ℝ) (hF : IsUnit F)
    (hpos : ∀ u : n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (x : n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (F⁻¹ *ᵥ x) := by
  let y := F⁻¹ *ᵥ x
  have hy : F *ᵥ y = x := by
    dsimp only [y]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec]
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0, mulVec_zero] at hy
    exact hx hy.symm
  have h := hpos y hy0
  rw [hy, dotProduct_comm] at h
  exact h

/-- The Schur nullspace is the intersection of the nullspaces of the
divergence transpose and the stabilization. This uses positivity of the
quadratic form and allows nonsymmetric convection in $F$. -/
theorem navierStokesSchur_mulVec_eq_zero_iff [DecidableEq m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) {C : Matrix m m ℝ}
    (hF : IsUnit F) (hpos : ∀ u : n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (hC : C.PosSemidef) (p : m → ℝ) :
    navierStokesSchurComplement F B C *ᵥ p = 0 ↔ Bᵀ *ᵥ p = 0 ∧ C *ᵥ p = 0 := by
  have haction : navierStokesSchurComplement F B C *ᵥ p =
      B *ᵥ (F⁻¹ *ᵥ (Bᵀ *ᵥ p)) + C *ᵥ p := by
    simp only [navierStokesSchurComplement, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hz
    have hb : Bᵀ *ᵥ p = 0 := by
      by_contra hn
      have hp := navierStokesInverse_quadratic_pos F hF hpos (Bᵀ *ᵥ p) hn
      have hc : 0 ≤ p ⬝ᵥ (C *ᵥ p) := by
        simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg p
      have hs := congrArg (p ⬝ᵥ ·) hz
      rw [haction, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, dotProduct_zero] at hs
      linarith
    exact ⟨hb, by simpa only [haction, hb, mulVec_zero, zero_add] using hz⟩
  · rintro ⟨hb, hc⟩
    rw [haction, hb, mulVec_zero, mulVec_zero, zero_add, hc]

/-- If the constant mode belongs to the adjoint nullspaces, the Schur
operator takes values in the pressure gauge. -/
theorem navierStokesSchur_mem_enclosedPressureGauge [DecidableEq m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ) (c : m → ℝ)
    (hB : Bᵀ *ᵥ c = 0) (hC : Cᵀ *ᵥ c = 0) (p : m → ℝ) :
    navierStokesSchurComplement F B C *ᵥ p ∈ enclosedPressureGauge c := by
  rw [mem_enclosedPressureGauge, navierStokesSchurComplement, add_mulVec, dotProduct_add]
  simp only [← mulVec_mulVec, dotProduct_mulVec c B, dotProduct_mulVec c C,
    ← mulVec_transpose, hB, hC, zero_dotProduct, add_zero]

/-- **Problem 9.5(i)** of [elman2014finite]. A pressure Schur operator whose
only nullspace is the constant mode is an isomorphism of the finite-dimensional
pressure gauge. This also allows symmetric positive semidefinite stabilization. -/
theorem enclosedFlow_schur_isomorphism [DecidableEq m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) {C : Matrix m m ℝ} {c : m → ℝ}
    (hc : c ≠ 0) (hB : Bᵀ *ᵥ c = 0) (hC : C.PosSemidef) (hcC : C *ᵥ c = 0)
    (hF : IsUnit F) (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x))
    (hker : ∀ p : m → ℝ, Bᵀ *ᵥ p = 0 → C *ᵥ p = 0 → ∃ a : ℝ, p = a • c) :
    ∃ e : enclosedPressureGauge c ≃ₗ[ℝ] enclosedPressureGauge c,
      ∀ p, (e p : m → ℝ) = navierStokesSchurComplement F B C *ᵥ (p : m → ℝ) := by
  let S := navierStokesSchurComplement F B C
  have hCT : Cᵀ *ᵥ c = 0 := by
    have hs : Cᵀ = C := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hC.1.eq
    rwa [hs]
  let P := enclosedPressureGauge c
  let R : P →ₗ[ℝ] P := S.mulVecLin.restrict fun p _ =>
    navierStokesSchur_mem_enclosedPressureGauge F B C c hB hCT p
  have hinj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    have hz : S *ᵥ (p : m → ℝ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    obtain ⟨hb, hcp⟩ := (navierStokesSchur_mulVec_eq_zero_iff F B hF hpos hC p).mp hz
    obtain ⟨a, ha⟩ := hker p hb hcp
    have horth : c ⬝ᵥ (p : m → ℝ) = 0 := (mem_enclosedPressureGauge c p).mp p.property
    rw [ha, dotProduct_smul, smul_eq_mul] at horth
    have ha₀ := (mul_eq_zero.mp horth).resolve_right
      (fun h => hc (dotProduct_self_eq_zero.mp h))
    apply Subtype.ext
    change (p : m → ℝ) = 0
    simpa only [ha₀, zero_smul] using ha
  exact ⟨LinearEquiv.ofBijective R ⟨hinj, (LinearMap.injective_iff_surjective).mp hinj⟩,
    fun p => rfl⟩


/-- **Problem 9.5(ii)** of [elman2014finite]. Both least-squares commutator
factors are invertible on the pressure gauge. The gauge-restricted LSC
operator is their composition with the inverse of the middle factor. -/
theorem enclosedFlow_lsc_gauge_factors [DecidableEq m]
    (F Qv : Matrix n n ℝ) (B : Matrix m n ℝ) {c : m → ℝ}
    (hc : c ≠ 0) (hBc : Bᵀ *ᵥ c = 0) (hQv : Qv.PosDef) (hF : IsUnit F)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x))
    (hker : ∀ p : m → ℝ, Bᵀ *ᵥ p = 0 → ∃ a : ℝ, p = a • c) :
    ∃ G H : enclosedPressureGauge c ≃ₗ[ℝ] enclosedPressureGauge c,
      (∀ p, (G p : m → ℝ) = pressureDivergenceLaplacian Qv B *ᵥ (p : m → ℝ)) ∧
      (∀ p, (H p : m → ℝ) = pressureCommutatorCompressed Qv F B *ᵥ (p : m → ℝ)) := by
  let W := Qv⁻¹
  let V := W * F * W
  have hQpos (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (Qv *ᵥ x) := by
    simpa only [star_trivial] using hQv.dotProduct_mulVec_pos hx
  have hQsym : Qvᵀ = Qv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQv.1.eq
  have hWsym : Wᵀ = W := by
    simp only [W, transpose_nonsing_inv, hQsym]
  have hV : IsUnit V := (hQv.inv.isUnit.mul hF).mul hQv.inv.isUnit
  have hVpos (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (V *ᵥ x) := by
    have hWx : W *ᵥ x ≠ 0 := fun h => hx (mulVec_injective_of_isUnit hQv.inv.isUnit
      (h.trans (mulVec_zero W).symm))
    dsimp only [V]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hWsym,
      ← mulVec_mulVec]
    exact hpos (W *ᵥ x) hWx
  have hK (p : m → ℝ) (hp : Bᵀ *ᵥ p = 0) (_ : (0 : Matrix m m ℝ) *ᵥ p = 0) :
      ∃ a : ℝ, p = a • c := hker p hp
  obtain ⟨G, hG⟩ := enclosedFlow_schur_isomorphism Qv B hc hBc PosSemidef.zero
    (zero_mulVec c) hQv.isUnit hQpos hK
  obtain ⟨H, hH⟩ := enclosedFlow_schur_isomorphism V⁻¹ B hc hBc PosSemidef.zero
    (zero_mulVec c) (isUnit_nonsing_inv_iff.mpr hV)
    (fun x hx => navierStokesInverse_quadratic_pos V hV hVpos x hx) hK
  have hi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hV)
  refine ⟨G, H, ?_, ?_⟩
  · intro p
    simpa only [navierStokesSchurComplement, add_zero, pressureDivergenceLaplacian] using hG p
  · intro p
    have hp := hH p
    rw [navierStokesSchurComplement, add_zero, hi] at hp
    simpa only [V, W, pressureCommutatorCompressed, Matrix.mul_assoc] using hp

private theorem eq_zero_of_enclosedPressureGauge_smul {c p : m → ℝ}
    (hc : c ≠ 0) (hp : p ∈ enclosedPressureGauge c) {a : ℝ} (ha : p = a • c) : p = 0 := by
  have h := (mem_enclosedPressureGauge c p).mp hp
  rw [ha, dotProduct_smul, smul_eq_mul] at h
  have ha₀ := (mul_eq_zero.mp h).resolve_right (fun h => hc (dotProduct_self_eq_zero.mp h))
  rw [ha, ha₀, zero_smul]

/-- The right-preconditioned enclosed-flow matrix has only the constant
pressure null mode when the pressure response maps into the gauge and has
the same pressure kernel. -/
theorem enclosedFlow_rightPreconditioned_kernel [DecidableEq m]
    (F M : Matrix n n ℝ) (B : Matrix m n ℝ) {C : Matrix m m ℝ} (J : Matrix m m ℝ)
    {c : m → ℝ} (hc : c ≠ 0) (hC : C.PosSemidef) (hF : IsUnit F) (hM : IsUnit M)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x))
    (hker : ∀ p : m → ℝ, Bᵀ *ᵥ p = 0 → C *ᵥ p = 0 → ∃ a : ℝ, p = a • c)
    (hJrange : ∀ p, J *ᵥ p ∈ enclosedPressureGauge c)
    (hJker : ∀ p, J *ᵥ p = 0 ↔ ∃ a : ℝ, p = a • c)
    (u : n → ℝ) (p : m → ℝ) :
    (navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J) *ᵥ Sum.elim u p = 0 ↔
      u = 0 ∧ ∃ a : ℝ, p = a • c := by
  rw [← mulVec_mulVec, navierStokesTriangularResponse_mulVec, navierStokesSystemMatrix,
    Chapter08.proposition_8_1 F B hC hpos, mulVec_neg, neg_eq_zero]
  constructor
  · rintro ⟨hv, hq⟩
    have hp' := (navierStokesSchur_mulVec_eq_zero_iff F B hF hpos hC (J *ᵥ p)).mp hq
    obtain ⟨a, ha⟩ := hker _ hp'.1 hp'.2
    have hj0 := eq_zero_of_enclosedPressureGauge_smul hc (hJrange p) ha
    rw [hj0, mulVec_zero, add_zero] at hv
    have hinj : Function.Injective M⁻¹.mulVec := mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).mpr (M.isUnit_nonsing_inv_det ((isUnit_iff_isUnit_det _).mp hM)))
    exact ⟨hinj (hv.trans (mulVec_zero M⁻¹).symm), (hJker p).mp hj0⟩
  · rintro ⟨rfl, hp⟩
    rw [(hJker p).mpr hp, mulVec_zero, add_zero, mulVec_zero, mulVec_zero]
    exact ⟨rfl, rfl⟩

end EnclosedPressure

section AssembledEnclosedPressure

open TopologicalSpace MeasureTheory
open scoped ENNReal

variable {d : ℕ} {Ω : Opens (FlowSpace d)}
variable {m : Type*} [Fintype m]
variable {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}

local notation "shapes(" φ ")" => fun i => ((φ i) : SobolevEuclidean d 1 2 Ω)

/-- The homogeneous Neumann stiffness is strictly positive away from the constant
coefficient line, in particular on the Euclidean load gauge. -/
theorem enclosedPCD_laplacian_gauge_pos (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    (p : m → ℝ) (hp : p ∈ enclosedPressureGauge 1) (hp₀ : p ≠ 0) :
    0 < p ⬝ᵥ (pressureLaplacianMatrix Ω shapes(φ) *ᵥ p) := by
  have hA := Chapter01.poissonStiffness_posSemidef φ
  change 0 < p ⬝ᵥ (Chapter01.poissonStiffness φ *ᵥ p)
  have hn : 0 ≤ p ⬝ᵥ (Chapter01.poissonStiffness φ *ᵥ p) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg p
  refine lt_of_le_of_ne hn (Ne.symm fun hz => ?_)
  have hker : p ∈ (Chapter01.poissonStiffness φ).mulVecLin.ker :=
    LinearMap.mem_ker.mpr (hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hz))
  rw [Chapter01.poissonStiffness_ker φ hΩ hφ, Submodule.mem_span_singleton] at hker
  obtain ⟨a, ha⟩ := hker
  have hc : (1 : m → ℝ) ≠ 0 := by
    by_contra h
    exact hp₀ (by rw [← ha, h, smul_zero])
  exact hp₀ (eq_zero_of_enclosedPressureGauge_smul hc hp ha.symm)

private theorem enclosedPCD_laplacian_mem_gauge (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    (p : m → ℝ) : pressureLaplacianMatrix Ω shapes(φ) *ᵥ p ∈ enclosedPressureGauge 1 := by
  let A := Chapter01.poissonStiffness φ
  have hc : A *ᵥ (1 : m → ℝ) = 0 := by
    change (1 : m → ℝ) ∈ A.mulVecLin.ker
    rw [show A.mulVecLin.ker = ℝ ∙ (1 : m → ℝ) from Chapter01.poissonStiffness_ker φ hΩ hφ]
    exact Submodule.mem_span_singleton_self _
  have hs : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Chapter01.poissonStiffness_posSemidef φ).isHermitian.eq
  change (1 : m → ℝ) ⬝ᵥ (A *ᵥ p) = 0
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, hc, zero_dotProduct]

private noncomputable def enclosedPressureEquivOfPositive
    (A : Matrix m m ℝ) (hmap : ∀ p, A *ᵥ p ∈ enclosedPressureGauge 1)
    (hpos : ∀ p ∈ enclosedPressureGauge 1, p ≠ 0 → 0 < p ⬝ᵥ (A *ᵥ p)) :
    enclosedPressureGauge (1 : m → ℝ) ≃ₗ[ℝ] enclosedPressureGauge (1 : m → ℝ) := by
  let G := enclosedPressureGauge (1 : m → ℝ)
  let L : G →ₗ[ℝ] G := A.mulVecLin.restrict fun p _ => hmap p
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    apply Subtype.ext
    by_contra h
    have hpos := hpos p p.property h
    have hz : A *ᵥ (p : m → ℝ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    rw [hz, dotProduct_zero] at hpos
    exact (lt_irrefl 0) hpos
  exact LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The physical Poisson stiffness is invertible on the constant-free coefficient gauge. -/
noncomputable def enclosedPCDLaplacianEquiv (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ) :
    enclosedPressureGauge (1 : m → ℝ) ≃ₗ[ℝ] enclosedPressureGauge (1 : m → ℝ) :=
  enclosedPressureEquivOfPositive (pressureLaplacianMatrix Ω shapes(φ))
    (enclosedPCD_laplacian_mem_gauge φ hΩ hφ) (enclosedPCD_laplacian_gauge_pos φ hΩ hφ)

/-- The restricted Neumann Laplacian applies the assembled stiffness matrix. -/
@[simp]
theorem enclosedPCDLaplacianEquiv_apply (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    (p : enclosedPressureGauge (1 : m → ℝ)) :
    (enclosedPCDLaplacianEquiv φ hΩ hφ p : m → ℝ) =
      pressureLaplacianMatrix Ω shapes(φ) *ᵥ (p : m → ℝ) := rfl

/-- Multiplying by the consistent mass maps physical mean-zero pressures to the
Euclidean load gauge used by the enclosed PCD implementation. -/
theorem enclosedPCD_mass_gauge_iff (φ : Module.Basis m ℝ P)
    (hφ : Chapter01.IsPoissonPartitionOfUnity φ) (p : m → ℝ) :
    pcdPressureMass Ω φ *ᵥ p ∈ enclosedPressureGauge 1 ↔
      (∫ x in (Ω : Set (FlowSpace d)), SobolevMultiIndex.fn
        (∑ i, p i • (φ i : SobolevEuclidean d 1 2 Ω)) x) = 0 := by
  rw [mem_enclosedPressureGauge, pcdPressureMass_mean φ hφ]

/-- The homogeneous-Neumann Oseen pressure matrix is likewise invertible on the
constant-free coefficient gauge. Its range satisfies the conservative compatibility condition. -/
noncomputable def enclosedPCDOseenEquiv (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) :
    enclosedPressureGauge (1 : m → ℝ) ≃ₗ[ℝ] enclosedPressureGauge (1 : m → ℝ) :=
  enclosedPressureEquivOfPositive (pressureConvectionDiffusionMatrix Ω ν W.toLp shapes(φ))
    (fun p => (mem_enclosedPressureGauge 1 _).mpr
      (enclosedPCD_oseen_constant_test T hd W ν φ hφ p))
    (fun p hp hp₀ => by
      rw [enclosedPCD_oseen_energy T hd W]
      exact mul_pos hν (enclosedPCD_laplacian_gauge_pos φ hΩ hφ p hp hp₀))

/-- The restricted Neumann Oseen operator applies the assembled transport-diffusion matrix. -/
@[simp]
theorem enclosedPCDOseenEquiv_apply (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) (p : enclosedPressureGauge (1 : m → ℝ)) :
    (enclosedPCDOseenEquiv φ hΩ hφ T hd W hν p : m → ℝ) =
      pressureConvectionDiffusionMatrix Ω ν W.toLp shapes(φ) *ᵥ (p : m → ℝ) := rfl

variable [DecidableEq m] [Nonempty m]

/-- The enclosed PCD response for the actual conforming Neumann matrices, using
the Euclidean representative of each pressure class. -/
noncomputable def enclosedPCDAssembledResponse (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    {B : BoundaryData Ω} (W : EnclosedPCDWind B) (ν : ℝ) : Module.End ℝ (m → ℝ) :=
  pcd_inverse_on_enclosed_pressure_gauge 1 one_ne_zero (pcdPressureMass Ω φ)
    (pressureConvectionDiffusionMatrix Ω ν W.toLp shapes(φ))
    (enclosedPCDLaplacianEquiv φ hΩ hφ)

/-- The trace and conservative wind hypotheses verify the assembled PCD response:
it is invertible on the gauge and kills exactly the physical constant line. -/
theorem enclosedPCD_assembled_gauge_hypotheses (φ : Module.Basis m ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : Chapter01.IsPoissonPartitionOfUnity φ)
    {B : BoundaryData Ω} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) :
    let J := enclosedPCDAssembledResponse φ hΩ hφ W ν
    (∀ p, J p ∈ enclosedPressureGauge 1) ∧
    (∀ p, J p = 0 ↔ ∃ a : ℝ, p = a • (1 : m → ℝ)) ∧
    ∃ e : enclosedPressureGauge (1 : m → ℝ) ≃ₗ[ℝ] enclosedPressureGauge (1 : m → ℝ),
      ∀ p, (e p : m → ℝ) = J p := by
  apply enclosedPCDResponse_gauge
  apply enclosedPCDTransportOnGauge_injective _ _ _ _ (pcdPressureMass_posDef φ)
    (enclosedPCD_oseen_constant W ν φ hφ)
  intro p hp hp₀
  rw [enclosedPCD_oseen_energy T hd W]
  exact mul_pos hν (enclosedPCD_laplacian_gauge_pos φ hΩ hφ p hp hp₀)

/-- A connected rectangular Q₁ projection uses the same constant line as the
assembled conforming PCD response when the two use the same pressure indices. -/
theorem enclosedPCD_projection_kernel {K : Type*} [Fintype K]
    (φ : Module.Basis m ℝ P) (hΩ : IsPreconnected (Ω : Set (FlowSpace d)))
    (hφ : Chapter01.IsPoissonPartitionOfUnity φ) {B : BoundaryData Ω} (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν)
    (nodes : K → Fin 4 → m) (hx hy weight : K → ℝ) (hX : ∀ k, 0 < hx k)
    (hY : ∀ k, 0 < hy k) (hw : ∀ k, 0 < weight k)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b : m => ∃ k i j, nodes k i = a ∧ nodes k j = b) i j)
    (p : m → ℝ) :
    enclosedPCDAssembledResponse φ hΩ hφ W ν p = 0 ↔
      Chapter03.assembleQ1PressureProjection nodes hx hy weight *ᵥ p = 0 := by
  rw [(enclosedPCD_assembled_gauge_hypotheses φ hΩ hφ T hd W hν).2.1,
    Chapter03.assembleQ1PressureProjection_kernel_of_connected nodes hx hy weight hX hY hw hconn]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;> rw [ha] <;> funext i <;> simp

end AssembledEnclosedPressure

section SIMPLE

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Equation (9.70)** of [elman2014finite]. The lower factor uses a velocity
response block $M$ and the Schur approximation from the simpler block $D$.
The upper factor uses the same pressure-to-velocity coupling. -/
noncomputable def simpleBlockSplitting (M D : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (fromBlocks M 0 B (-(B * D⁻¹ * Bᵀ)), fromBlocks 1 (D⁻¹ * Bᵀ) 0 1)

/-- The SIMPLE step solves the two block factors against the current residual,
then applies the prescribed velocity and pressure relaxation. Each factor
must be invertible for its inverse action to solve the corresponding equation. -/
noncomputable def simpleRelaxedIteration (F M D : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ωu ωp : ℝ) (b x : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  let factors := simpleBlockSplitting M D B
  let residual := b - navierStokesSystemMatrix F B 0 *ᵥ x
  x + diagonal (Sum.elim (fun _ : n => ωu) (fun _ : m => ωp)) *ᵥ
    (factors.2⁻¹ *ᵥ (factors.1⁻¹ *ᵥ residual))

/-- With nonzero relaxation parameters, the SIMPLE update is a stationary
residual correction with splitting matrix $L U$ times the inverse relaxation matrix. -/
theorem simpleRelaxedIteration_eq_residualCorrection
    (F M D : Matrix n n ℝ) (B : Matrix m n ℝ) {ωu ωp : ℝ}
    (hu : ωu ≠ 0) (hp : ωp ≠ 0) (b x : n ⊕ m → ℝ) :
    let factors := simpleBlockSplitting M D B
    let W := diagonal (Sum.elim (fun _ : n => ωu) (fun _ : m => ωp))
    simpleRelaxedIteration F M D B ωu ωp b x =
      x + (factors.1 * factors.2 * W⁻¹)⁻¹ *ᵥ
        (b - navierStokesSystemMatrix F B 0 *ᵥ x) := by
  intro L W
  have hW : IsUnit W := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
    Sum.rec (fun _ => isUnit_iff_ne_zero.mpr hu) (fun _ => isUnit_iff_ne_zero.mpr hp) i)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)]
  simp only [simpleRelaxedIteration, W, L, ← mulVec_mulVec]

end SIMPLE

section SingularGMRES

open Krylov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Theorem 9.10** of [elman2014finite]. On a consistent system with
disjoint kernel and range, the first zero Arnoldi subdiagonal signals
an exact solution. The same proof gives exactness at every step past
the initial residual's grade. -/
theorem theorem_9_10 (H : Module.End ℝ V) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range H) (hH : Disjoint (LinearMap.ker H) (LinearMap.range H))
    (hx : IsMinResidualIterate H b x₀ k x) (hk : grade H (b - H x₀) ≤ k) :
    H x = b := by
  have hr : b - H x₀ ∈ LinearMap.range H := (LinearMap.range H).sub_mem hb ⟨x₀, rfl⟩
  apply hx.apply_eq_of_grade_le hk
  intro v hv w hw he
  have hker : v - w ∈ LinearMap.ker H := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hmem : v - w ∈ LinearMap.range H := by
    rw [subspace_grade_eq_fullSubspace] at hv hw
    exact fullSubspace_le_range H hr (Submodule.sub_mem _ hv hw)
  have hz : v - w ∈ (⊥ : Submodule ℝ V) := hH.le_bot ⟨hker, hmem⟩
  simpa only [Submodule.mem_bot, sub_eq_zero] using hz

/-- A zero Arnoldi subdiagonal on a consistent system as in Theorem 9.10
makes the corresponding GMRES step exact. If the initial residual vanishes,
zero-step GMRES already returns a solution by the grade criterion. -/
theorem theorem_9_10_happy_breakdown (H : Module.End ℝ V) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range H) (hH : Disjoint (LinearMap.ker H) (LinearMap.range H))
    (hx : IsMinResidualIterate H b x₀ (k + 1) x)
    (hk : Arnoldi.coeff H (b - H x₀) (k + 1) k = 0) :
    H x = b :=
  theorem_9_10 H hb hH hx ((Arnoldi.coeff_succ_self_eq_zero_iff H _ k).mp hk)

end SingularGMRES

section EnclosedGMRES

open Krylov

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Every compatible load of the original system is also compatible after
right preconditioning. The physical pressure can be projected onto the gauge
before solving the two triangular response equations. -/
theorem enclosedFlow_rightPreconditioned_mem_range
    (F M : Matrix n n ℝ) (B : Matrix m n ℝ) {C : Matrix m m ℝ} (J : Matrix m m ℝ)
    {c : m → ℝ} (hc : c ≠ 0) (hBc : Bᵀ *ᵥ c = 0) (hCc : C *ᵥ c = 0)
    (hM : IsUnit M) (hJrange : ∀ q, J *ᵥ q ∈ enclosedPressureGauge c)
    (hJker : ∀ q, J *ᵥ q = 0 ↔ ∃ a : ℝ, q = a • c)
    {b : EuclideanSpace ℝ (n ⊕ m)} :
    let A := navierStokesSystemMatrix F B C
    let R := navierStokesTriangularResponse M B J
    b ∈ LinearMap.range A.toEuclideanLin → b ∈ LinearMap.range ((A * R).toEuclideanLin) := by
  intro A R hb
  obtain ⟨y, hy⟩ := hb
  let u := y.ofLp ∘ Sum.inl
  let q := y.ofLp ∘ Sum.inr
  let qg := enclosedPressureGaugeProjection c hc q
  let Jg : Module.End ℝ (enclosedPressureGauge c) := J.mulVecLin.restrict fun p _ => hJrange p
  have hinj : Function.Injective Jg := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    have hj : J *ᵥ (p : m → ℝ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    obtain ⟨a, ha⟩ := (hJker p).mp hj
    exact Subtype.ext (eq_zero_of_enclosedPressureGauge_smul hc p.property ha)
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.mp hinj) (-qg)
  have hJp : J *ᵥ (p : m → ℝ) = -(qg : m → ℝ) := congrArg Subtype.val hp
  let z := M *ᵥ u - Bᵀ *ᵥ (J *ᵥ (p : m → ℝ))
  refine ⟨WithLp.toLp 2 (Sum.elim z (p : m → ℝ)), ?_⟩
  have hcoord : Sum.elim u q = y.ofLp := by
    funext i
    cases i <;> rfl
  have hR : R *ᵥ Sum.elim z (p : m → ℝ) = Sum.elim u (qg : m → ℝ) := by
    dsimp only [R, z]
    rw [navierStokesTriangularResponse_mulVec, sub_add_cancel,
      nonsing_inv_mulVec_mulVec hM, hJp, neg_neg]
  have hg : (qg : m → ℝ) = q - ((c ⬝ᵥ q) / (c ⬝ᵥ c)) • c :=
    constantPressureOrthogonalProjection_apply c q
  have hBq : Bᵀ *ᵥ (qg : m → ℝ) = Bᵀ *ᵥ q := by
    rw [hg, mulVec_sub, mulVec_smul, hBc, smul_zero, sub_zero]
  have hCq : C *ᵥ (qg : m → ℝ) = C *ᵥ q := by
    rw [hg, mulVec_sub, mulVec_smul, hCc, smul_zero, sub_zero]
  rw [← hy, toEuclideanLin_apply, toEuclideanLin_toLp, ← mulVec_mulVec, hR, ← hcoord]
  congr 1
  simp only [A, navierStokesSystemMatrix, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, hBq, neg_mulVec, hCq]

/-- For a compatible enclosed-flow right-preconditioned system, the pressure
gauge separates the range from the kernel. GMRES therefore solves the original
system after mapping back by the preconditioner response. -/
theorem enclosedFlow_gmres_no_breakdown
    (F M : Matrix n n ℝ) (B : Matrix m n ℝ) {C : Matrix m m ℝ} (J : Matrix m m ℝ)
    {c : m → ℝ} (hc : c ≠ 0) (hBc : Bᵀ *ᵥ c = 0) (hCc : Cᵀ *ᵥ c = 0)
    (hC : C.PosSemidef) (hF : IsUnit F) (hM : IsUnit M)
    (hpos : ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v))
    (hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → C *ᵥ q = 0 → ∃ a : ℝ, q = a • c)
    (hJrange : ∀ q, J *ᵥ q ∈ enclosedPressureGauge c)
    (hJker : ∀ q, J *ᵥ q = 0 ↔ ∃ a : ℝ, q = a • c)
    {b x₀ x : EuclideanSpace ℝ (n ⊕ m)} {k : ℕ} :
    let A := navierStokesSystemMatrix F B C
    let R := navierStokesTriangularResponse M B J
    let H := (A * R).toEuclideanLin
    b ∈ LinearMap.range A.toEuclideanLin → IsMinResidualIterate H b x₀ k x →
      grade H (b - H x₀) ≤ k → A.toEuclideanLin (R.toEuclideanLin x) = b := by
  intro A R H hb hx hk
  have hd : Disjoint (LinearMap.ker H) (LinearMap.range H) := by
    rw [Submodule.disjoint_def]
    intro z hz hr
    have hzk : (A * R) *ᵥ z.ofLp = 0 := by
      simpa only [H, ofLp_toEuclideanLin, WithLp.ofLp_zero] using
        congrArg WithLp.ofLp (LinearMap.mem_ker.mp hz)
    have split (v : EuclideanSpace ℝ (n ⊕ m)) :
        Sum.elim (v.ofLp ∘ Sum.inl) (v.ofLp ∘ Sum.inr) = v.ofLp := by
      funext i
      cases i <;> rfl
    rw [← split z] at hzk
    obtain ⟨hu, a, hp⟩ :=
      (enclosedFlow_rightPreconditioned_kernel F M B J hc hC hF hM hpos hker hJrange hJker
        (z.ofLp ∘ Sum.inl) (z.ofLp ∘ Sum.inr)).mp hzk
    obtain ⟨y, hy⟩ := hr
    have hpGauge : z.ofLp ∘ Sum.inr ∈ enclosedPressureGauge c := by
      rw [mem_enclosedPressureGauge, ← hy]
      change c ⬝ᵥ (((A * R).toEuclideanLin y).ofLp ∘ Sum.inr) = 0
      rw [ofLp_toEuclideanLin, ← split y]
      exact equation_9_65 F M B C J c hBc hCc _ _
    have hp₀ := eq_zero_of_enclosedPressureGauge_smul hc hpGauge hp
    apply (WithLp.ofLp_injective 2)
    rw [← split z, hu, hp₀]
    funext i
    cases i <;> rfl
  rw [← toEuclideanLin_mul_apply]
  have hCs : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.1.eq
  exact theorem_9_10 H
    (enclosedFlow_rightPreconditioned_mem_range F M B J hc hBc (hCs ▸ hCc)
      hM hJrange hJker hb)
    hd hx hk

end EnclosedGMRES

end ElmanSilvesterWathen.Chapter09
