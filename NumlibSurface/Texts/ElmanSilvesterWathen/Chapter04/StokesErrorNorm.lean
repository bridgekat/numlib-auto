/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesMinresInertia

/-!
# Elman, Silvester and Wathen, Chapter 4: The Stokes error norm and the weighted residual

Theorem 4.10 of [elman2014finite] compares the weighted residual with the natural velocity-pressure
error norm on an inf–sup stable coefficient space. The proof uses Corollary 4.8 and gives constants
uniform in the matrix dimensions and entries when the spectral equivalence bounds are uniform. The
physical finite element reconstruction and quasi-optimality give Corollary 4.11 and Remark 4.12.
-/

open InnerProductSpace
open Module TopologicalSpace SobolevMultiIndex
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter04

/-- A symmetric finite-dimensional operator is bounded in both directions by
pointwise bounds on the magnitudes of its eigenvalues. -/
private theorem norm_apply_of_abs_eigenvalue_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hspec : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → a ≤ |μ| ∧ |μ| ≤ b) (x : E) :
    a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖ := by
  let N := Module.finrank ℝ E
  let σ := hT.eigenvalues (rfl : Module.finrank ℝ E = N)
  let basis := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = N)
  have he (i : Fin N) : T (basis i) = σ i • basis i := hT.apply_eigenvectorBasis rfl i
  have hq (i : Fin N) : a ^ 2 ≤ (σ i) ^ 2 ∧ (σ i) ^ 2 ≤ b ^ 2 := by
    obtain ⟨h₁, h₂⟩ := hspec (σ i) (hT.hasEigenvalue_eigenvalues rfl i)
    rw [← sq_abs (σ i)]
    exact ⟨pow_le_pow_left₀ ha h₁ 2, pow_le_pow_left₀ (abs_nonneg _) h₂ 2⟩
  have hsum (y : E) : ‖y‖ ^ 2 = ∑ i, (basis.repr y i) ^ 2 := by
    rw [← basis.repr.norm_map y, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrepr (i : Fin N) : basis.repr (T x) i = σ i * basis.repr x i :=
    basis.repr_apply_of_apply_eq_smul he x i
  constructor
  · apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, hsum x, hsum (T x), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [hrepr, mul_pow]
      exact mul_le_mul_of_nonneg_right (hq i).1 (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
    rw [mul_pow, hsum x, hsum (T x), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [hrepr, mul_pow]
      exact mul_le_mul_of_nonneg_right (hq i).2 (sq_nonneg _)


open Matrix
open scoped Matrix

section CoefficientNorm

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "L" => Matrix.toEuclideanLin
local notation "qf[" A "," q "]" => q ⬝ᵥ (A *ᵥ q)

private theorem stokes_inversePreconditionerNorm {i : Type*} [Fintype i] [DecidableEq i]
    {M : Matrix i i ℝ} (hM : M.PosDef) (r : EuclideanSpace ℝ i) :
    energyNorm (L M) (L M⁻¹ r) = energyNorm (L M⁻¹) r := by
  let pre := hM.isPreconditioner_toEuclideanLin
  calc
    _ = ‖pre.toEnergy (L M⁻¹ r)‖ := (WithEnergy.norm_equiv _ pre.isSymmetricCoercive _).symm
    _ = _ := by
      rw [← Real.sqrt_sq (norm_nonneg _), pre.norm_toEnergy_inv_sq, energyNorm, real_inner_comm]

/-- **Theorem 4.10** of [elman2014finite]. In an inf-sup stable unstabilized
coefficient system, the residual in the inverse preconditioner norm and the
velocity-pressure error in the assembled block norm are uniformly equivalent.
The constants use the two nonzero spectral intervals in Corollary 4.8 and
the two block form comparisons. They depend only on the supplied six constants. -/
theorem theorem_4_10 {A P : Matrix n n ℝ} {B : Matrix m n ℝ} {Q T : Matrix m m ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef)
    {δ Δ γ Γ θ Θ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hθ : 0 < θ) (hΘ : 0 < Θ)
    (hAP : ∀ v, δ * qf[P,v] ≤ qf[A,v] ∧ qf[A,v] ≤ Δ * qf[P,v])
    (hQT : ∀ q, θ ^ 2 * qf[T,q] ≤ qf[Q,q] ∧ qf[Q,q] ≤ Θ ^ 2 * qf[T,q])
    (hS : ∀ q, γ ^ 2 * qf[Q,q] ≤ qf[stokesPressureSchur A B 0,q])
    (hhi : ∀ v, qf[stokesVelocitySchur B Q,v] ≤ Γ ^ 2 * qf[A,v]) :
    let K := discreteStokesMatrix A B (0 : Matrix m m ℝ)
    let E := stokesErrorNormMatrix A Q
    let M := stokesBlockDiagonalPreconditioner P T
    let c := min δ ((Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2) - δ) / 2) /
      Real.sqrt (max Δ (Θ ^ 2))
    let C := (Δ + Γ ^ 2 * Θ ^ 2) / Real.sqrt (min δ (θ ^ 2))
    0 < c ∧ 0 < C ∧ ∀ e : EuclideanSpace ℝ (n ⊕ m),
      c * energyNorm (L E) e ≤ energyNorm (L M⁻¹) (L K e) ∧
        energyNorm (L M⁻¹) (L K e) ≤ C * energyNorm (L E) e := by
  intro K E M c C
  let a := min δ ((Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2) - δ) / 2)
  let b := Δ + Γ ^ 2 * Θ ^ 2
  let d := min δ (θ ^ 2)
  let D := max Δ (Θ ^ 2)
  have ha₂ : δ < Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2) :=
    (Real.lt_sqrt hδ.le).2 (lt_add_of_pos_right _ (by positivity))
  have ha : 0 < a := lt_min hδ (by linarith)
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := lt_min hδ (by positivity)
  have hD : 0 < D := hΔ.trans_le (le_max_left _ _)
  have hM := stokesBlockDiagonalPreconditioner_posDef hP hT
  have hE := stokesBlockDiagonalPreconditioner_posDef hA hQ
  let pre := hM.isPreconditioner_toEuclideanLin
  let S := pre.energyEnd (L M⁻¹ ∘ₗ L K)
  have hK : K.IsHermitian := by
    change (fromBlocks A Bᵀ B (-(0 : Matrix m m ℝ))).IsHermitian
    apply hA.1.fromBlocks _ (isHermitian_zero.neg)
    simp [conjTranspose_eq_transpose_of_trivial]
  have hSsym : S.IsSymmetric := by
    intro x y
    obtain ⟨x, rfl⟩ := pre.toEnergy.surjective x
    obtain ⟨y, rfl⟩ := pre.toEnergy.surjective y
    rw [pre.inner_energyEnd_left, pre.inner_energyEnd_right,
      isSymmetric_toEuclideanLin_iff.mpr hK]
  have hzero : (0 : ℝ) ∉ pencilSpectrum K M := by
    intro hz
    obtain ⟨v, hv, he⟩ := (mem_pencilSpectrum_iff_exists K M (0 : ℝ)).mp hz
    have hk : K *ᵥ v = 0 := by simpa using he
    let u := v ∘ Sum.inl
    let p := v ∘ Sum.inr
    have hvsplit : v = Sum.elim u p := by
      funext i
      cases i <;> rfl
    rw [hvsplit] at hk
    obtain ⟨hu, hp⟩ := (stokesMatrix_mulVec_eq_zero_iff hA B PosSemidef.zero u p).mp hk
    have hp₀ : p = 0 := by
      by_contra hp₀
      have hpos : 0 < qf[Q,p] := by
        simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp₀
      have hineq := hS p
      rw [hp, dotProduct_zero] at hineq
      exact (not_lt_of_ge hineq) (by positivity)
    apply hv
    rw [hvsplit, hu, hp₀, Sum.elim_zero_zero]
  have heig (μ : ℝ) (hμ : Module.End.HasEigenvalue S μ) : μ ∈ pencilSpectrum K M := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨w, rfl⟩ := pre.toEnergy.surjective v
    have hw : L (M⁻¹ * K) w = μ • w := by
      rw [toEuclideanLin_mul_apply]
      apply pre.toEnergy.injective
      rw [map_smul, ← pre.energyEnd_apply]
      exact Module.End.mem_eigenspace_iff.mp hv.1
    have hw₀ : w ≠ 0 := fun hz => hv.2 (by rw [hz, map_zero])
    rw [pencilSpectrum_eq_spectrum_of_isUnit K hM.isUnit, ← hasEigenvalue_toEuclideanLin_iff]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hw₀⟩
  have hspec (μ : ℝ) (hμ : Module.End.HasEigenvalue S μ) : a ≤ |μ| ∧ |μ| ≤ b := by
    have hmem := heig μ hμ
    have hbound := corollary_4_8 hA hP hQ hT
      (show Bᵀ *ᵥ (0 : m → ℝ) = 0 by simp)
      hδ hΔ.le hΘ hAP hQT (fun q _ => hS q) hhi hmem
    rcases hbound with h | h | h
    · exact False.elim (hzero (h ▸ hmem))
    · rw [abs_of_nonpos (h.2.trans (by linarith))]
      exact ⟨(min_le_right _ _).trans (by linarith [h.2]), by dsimp [b]; nlinarith [h.1]⟩
    · rw [abs_of_nonneg (hδ.le.trans h.1)]
      exact ⟨(min_le_left _ _).trans h.1, by simpa only [b] using h.2⟩
  change 0 < a / Real.sqrt D ∧ 0 < b / Real.sqrt d ∧ ∀ e : EuclideanSpace ℝ (n ⊕ m),
    a / Real.sqrt D * energyNorm (L E) e ≤ energyNorm (L M⁻¹) (L K e) ∧
      energyNorm (L M⁻¹) (L K e) ≤ b / Real.sqrt d * energyNorm (L E) e
  refine ⟨by positivity, by positivity, fun e => ?_⟩
  have hres : ‖S (pre.toEnergy e)‖ = energyNorm (L M⁻¹) (L K e) := by
    rw [pre.energyEnd_apply, LinearMap.comp_apply, WithEnergy.norm_equiv]
    exact stokes_inversePreconditionerNorm hM _
  have hMb : ‖pre.toEnergy e‖ ^ 2 = qf[M,WithLp.ofLp e] := by
    rw [pre.norm_toEnergy_sq, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toEuclideanLin, star_trivial, dotProduct_comm]
  have hEb : energyNorm (L E) e ^ 2 = qf[E,WithLp.ofLp e] := by
    rw [hE.isSymmetricCoercive_toEuclideanLin.energyNorm_sq, RCLike.re_to_real,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, star_trivial, dotProduct_comm]
  have hnormsq : d * ‖pre.toEnergy e‖ ^ 2 ≤ energyNorm (L E) e ^ 2 ∧
      energyNorm (L E) e ^ 2 ≤ D * ‖pre.toEnergy e‖ ^ 2 := by
    let u := WithLp.ofLp e ∘ Sum.inl
    let p := WithLp.ofLp e ∘ Sum.inr
    have he : WithLp.ofLp e = Sum.elim u p := by
      funext i
      cases i <;> rfl
    rw [hMb, hEb, he, stokesErrorNormMatrix_quadratic, stokesErrorNormMatrix_quadratic]
    have hPu : 0 ≤ qf[P,u] := by simpa only [star_trivial] using
      hP.posSemidef.dotProduct_mulVec_nonneg u
    have hTp : 0 ≤ qf[T,p] := by simpa only [star_trivial] using
      hT.posSemidef.dotProduct_mulVec_nonneg p
    constructor
    · rw [mul_add]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (min_le_left δ (θ ^ 2)) hPu).trans (hAP u).1)
        ((mul_le_mul_of_nonneg_right (min_le_right δ (θ ^ 2)) hTp).trans (hQT p).1)
    · rw [mul_add]
      exact add_le_add
        ((hAP u).2.trans (mul_le_mul_of_nonneg_right (le_max_left Δ (Θ ^ 2)) hPu))
        ((hQT p).2.trans (mul_le_mul_of_nonneg_right (le_max_right Δ (Θ ^ 2)) hTp))
  have hloE : Real.sqrt d * ‖pre.toEnergy e‖ ≤ energyNorm (L E) e := by
    apply (sq_le_sq₀ (by positivity) (energyNorm_nonneg _ _)).mp
    rw [mul_pow, Real.sq_sqrt hd.le]
    exact hnormsq.1
  have hhiE : energyNorm (L E) e ≤ Real.sqrt D * ‖pre.toEnergy e‖ := by
    apply (sq_le_sq₀ (energyNorm_nonneg _ _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hD.le]
    exact hnormsq.2
  have hh := norm_apply_of_abs_eigenvalue_bounds hSsym ha.le hb.le hspec (pre.toEnergy e)
  rw [hres] at hh
  constructor
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.sqrt_pos.2 hD)).2
      (by simpa only [mul_comm] using hhiE)) ha.le).trans hh.1
  · refine hh.2.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.sqrt_pos.2 hd)).2
      (by simpa only [mul_comm] using hloE)) hb.le

/-- **Remark 4.12** of [elman2014finite]. Uniform residual-to-error constants
make a preconditioned MINRES iterate quasi-optimal in the natural error norm
over its affine search space. -/
theorem remark_4_12 {i : Type*} [Fintype i] [DecidableEq i]
    {K E M : Matrix i i ℝ} (hM : M.PosDef)
    {rhs xExact x₀ xk : EuclideanSpace ℝ i} (hx : L K xExact = rhs) {k : ℕ}
    (hk : preconditionedStokesMinRes K hM rhs x₀ k xk) {c C : ℝ} (hc : 0 < c)
    (hequiv : ∀ e : EuclideanSpace ℝ i,
      c * energyNorm (L E) e ≤ energyNorm (L M⁻¹) (L K e) ∧
        energyNorm (L M⁻¹) (L K e) ≤ C * energyNorm (L E) e) :
    let U := Krylov.subspace (L M⁻¹ ∘ₗ L K) (L M⁻¹ (rhs - L K x₀)) k
    xk - x₀ ∈ U ∧ ∀ y, y - x₀ ∈ U →
      energyNorm (L E) (xExact - xk) ≤ (C / c) * energyNorm (L E) (xExact - y) := by
  intro U
  have h := (preconditionedStokesMinRes_iff K hM rhs x₀ k xk).mp hk
  refine ⟨h.1, fun y hy => ?_⟩
  have hres (z : EuclideanSpace ℝ i) : rhs - L K z = L K (xExact - z) := by
    rw [map_sub, hx]
  have hmin := h.2 y hy
  rw [stokes_inversePreconditionerNorm hM, stokes_inversePreconditionerNorm hM, hres, hres] at hmin
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  exact (hequiv (xExact - xk)).1.trans (hmin.trans (hequiv (xExact - y)).2)


end CoefficientNorm

section PhysicalNorm

open Chapter03

variable {d : ℕ} {n m : Type*} [Fintype n] [Fintype m]
variable (Ω : Opens (FlowSpace d))
variable {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}

/-- **Equation (4.14)** of [elman2014finite]. The block coefficient norm
measures the sum of squared gradient norms of the velocity components
and the squared pressure $L^2$ norm. -/
theorem stokesErrorNormMatrix_reconstruction (φ : Basis n ℝ X) (ψ : Basis m ℝ Y)
    (C : Matrix m m ℝ) (x : n → ℝ) (q : m → ℝ) :
    let S := stokesMatrixForms Ω φ ψ C
    let E := stokesErrorNormMatrix S.velocity S.pressureMass
    let v : StokesVelocity Ω := φ.equivFun.symm x
    let p : StokesPressure Ω := ψ.equivFun.symm q
    Sum.elim x q ⬝ᵥ (E *ᵥ Sum.elim x q) =
      (∑ i : Fin d, gradNorm (v i) ^ 2) + ‖p‖ ^ 2 := by
  intro S E v p
  rw [stokesErrorNormMatrix_quadratic]
  obtain ⟨hA, hQ⟩ := stokesMatrixForms_quadratic Ω φ ψ C x q
  rw [stokesVelocityForm_apply] at hA
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq] at hA
  exact congrArg₂ (· + ·) hA hQ

/-- The same norm identity applies to a coefficient difference with an
arbitrary prescribed common velocity lift. The pressure uses the given
basis of the admissible pressure space. -/
theorem stokesErrorNormMatrix_reconstruction_sub (φ : Basis n ℝ X) (ψ : Basis m ℝ Y)
    (C : Matrix m m ℝ) (lift : StokesVelocity Ω) (x y : n → ℝ) (p q : m → ℝ) :
    let S := stokesMatrixForms Ω φ ψ C
    let E := stokesErrorNormMatrix S.velocity S.pressureMass
    let e := Sum.elim (x - y) (p - q)
    let v := (lift + (φ.equivFun.symm x : StokesVelocity Ω)) -
      (lift + (φ.equivFun.symm y : StokesVelocity Ω))
    let r := (ψ.equivFun.symm p : StokesPressure Ω) - (ψ.equivFun.symm q : StokesPressure Ω)
    e ⬝ᵥ (E *ᵥ e) = (∑ i : Fin d, gradNorm (v i) ^ 2) + ‖r‖ ^ 2 := by
  intro S E e v r
  have hv : (φ.equivFun.symm (x - y) : StokesVelocity Ω) = v := by
    dsimp only [v]
    rw [map_sub, Submodule.coe_sub]
    abel
  have hr : (ψ.equivFun.symm (p - q) : StokesPressure Ω) = r := by
    rw [map_sub, Submodule.coe_sub]
  have h := stokesErrorNormMatrix_reconstruction Ω φ ψ C (x - y) (p - q)
  dsimp only at h
  rw [hv, hr] at h
  exact h



/-- The $L^2$ norm of the array of all weak velocity derivatives. -/
noncomputable def stokesVelocityGradientNorm (u : StokesVelocity Ω) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin d => grad (u i))‖

private theorem stokesVelocityGradientNorm_add_le (u v : StokesVelocity Ω) :
    stokesVelocityGradientNorm Ω (u + v) ≤
      stokesVelocityGradientNorm Ω u + stokesVelocityGradientNorm Ω v := by
  have h : WithLp.toLp 2 (fun i : Fin d => grad ((u + v) i)) =
      WithLp.toLp 2 (fun i : Fin d => grad (u i)) +
      WithLp.toLp 2 (fun i : Fin d => grad (v i)) := by
    ext1 i
    exact grad_add (u i) (v i)
  rw [stokesVelocityGradientNorm, h]
  exact norm_add_le _ _

private theorem stokesVelocityGradientNorm_sq (u : StokesVelocity Ω) :
    stokesVelocityGradientNorm Ω u ^ 2 = ∑ i : Fin d, gradNorm (u i) ^ 2 := by
  rw [stokesVelocityGradientNorm, PiLp.norm_sq_eq_of_L2]
  rfl

/-- **Corollary 4.11** of [elman2014finite]. The error to the exact velocity
and pressure is bounded by the discretization error and a weighted residual.
The discrete fields use a common velocity lift and the same pressure space. -/
theorem corollary_4_11 [DecidableEq n] [DecidableEq m]
    (φ : Basis n ℝ X) (ψ : Basis m ℝ Y) (lift u : StokesVelocity Ω) (p : StokesPressure Ω)
    (ξ ξk : n → ℝ) (π πk : m → ℝ) (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hA : (stokesMatrixForms Ω φ ψ 0).velocity.PosDef) {c : ℝ} (hc : 0 < c) :
    let S := stokesMatrixForms Ω φ ψ 0
    let K := discreteStokesMatrix S.velocity S.divergence (0 : Matrix m m ℝ)
    let E := stokesErrorNormMatrix S.velocity S.pressureMass
    let x := WithLp.toLp 2 (Sum.elim ξ π)
    let xk := WithLp.toLp 2 (Sum.elim ξk πk)
    let r := toEuclideanLin K x - toEuclideanLin K xk
    let uh := lift + (φ.equivFun.symm ξ : StokesVelocity Ω)
    let uhk := lift + (φ.equivFun.symm ξk : StokesVelocity Ω)
    let ph : StokesPressure Ω := ψ.equivFun.symm π
    let phk : StokesPressure Ω := ψ.equivFun.symm πk
    (∀ e : EuclideanSpace ℝ (n ⊕ m),
      c * energyNorm (toEuclideanLin E) e ≤
        energyNorm (toEuclideanLin M⁻¹) (toEuclideanLin K e)) →
    stokesVelocityGradientNorm Ω (u - uhk) + ‖p - phk‖ ≤
      stokesVelocityGradientNorm Ω (u - uh) + ‖p - ph‖ +
        Real.sqrt 2 / c * energyNorm (toEuclideanLin M⁻¹) r := by
  intro S K E x xk r uh uhk ph phk hlower
  let e := x - xk
  let w := uh - uhk
  let q := ph - phk
  let g := stokesVelocityGradientNorm Ω w
  let a := ‖q‖
  let err := energyNorm (toEuclideanLin E) e
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ (0 : Matrix m m ℝ)
  have hE := stokesBlockDiagonalPreconditioner_posDef hA hQ
  have he : WithLp.ofLp e = Sum.elim (ξ - ξk) (π - πk) := by
    funext i
    cases i <;> rfl
  have hsq : err ^ 2 = g ^ 2 + a ^ 2 := by
    change energyNorm (toEuclideanLin E) e ^ 2 = stokesVelocityGradientNorm Ω w ^ 2 + ‖q‖ ^ 2
    rw [hE.isSymmetricCoercive_toEuclideanLin.energyNorm_sq, RCLike.re_to_real,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, star_trivial,
      he, stokesVelocityGradientNorm_sq]
    exact stokesErrorNormMatrix_reconstruction_sub Ω φ ψ 0 lift ξ ξk π πk
  have hga : g + a ≤ Real.sqrt 2 * err := by
    have hg : 0 ≤ g := norm_nonneg _
    apply (sq_le_sq₀ (add_nonneg hg (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
    nlinarith only [sq_nonneg (g - a)]
  have hres : c * err ≤ energyNorm (toEuclideanLin M⁻¹) r := by
    have h := hlower e
    simpa [e, r, map_sub] using h
  have htotal : stokesVelocityGradientNorm Ω (u - uhk) ≤
      stokesVelocityGradientNorm Ω (u - uh) + g := by
    rw [show u - uhk = (u - uh) + w by dsimp [w]; abel]
    exact stokesVelocityGradientNorm_add_le Ω _ _
  have hpressure : ‖p - phk‖ ≤ ‖p - ph‖ + a := by
    rw [show p - phk = (p - ph) + q by dsimp [q]; abel]
    exact norm_add_le _ _
  have hiterate : g + a ≤ Real.sqrt 2 / c * energyNorm (toEuclideanLin M⁻¹) r := by
    refine hga.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hc).2 (by simpa only [mul_comm] using hres)) (Real.sqrt_nonneg _)
  linarith only [htotal, hpressure, hiterate]


end PhysicalNorm

end ElmanSilvesterWathen.Chapter04
