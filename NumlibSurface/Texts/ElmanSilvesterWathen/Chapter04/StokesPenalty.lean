/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.Section02

/-!
# Elman, Silvester and Wathen, Chapter 4: Mass penalties in the discrete Stokes problem

Remark 4.9 of [elman2014finite] identifies the sharp lower Schur factor for a penalty proportional
to the pressure mass. The same perturbation gives an exact pressure-only mode and a discrete
constraint defect. The negative spectral bound has an explicit first-order limit as the penalty
decreases.
-/

open Filter Matrix
open scoped Matrix Topology

namespace ElmanSilvesterWathen.Chapter04

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "qf[" A "," q "]" => q ⬝ᵥ (A *ᵥ q)

omit [DecidableEq m] in
/-- **Remark 4.9** of [elman2014finite]. The penalty increases every pressure Schur
quadratic form by exactly $\varepsilon$ times the pressure mass form. -/
theorem stokesPenalty_schur_quadratic (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Q : Matrix m m ℝ) (ε : ℝ) (q : m → ℝ) :
    qf[stokesPressureSchur A B (ε • Q), q] =
      qf[Chapter03.stokesPressureSchur A B, q] + ε * qf[Q, q] := by
  simp [stokesPressureSchur, Chapter03.stokesPressureSchur, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul]

omit [DecidableEq m] in
/-- If the pressure space contains a nonzero mode in the kernel of $B^T$,
the largest lower Schur factor in (4.9) for the penalty is $\varepsilon$. -/
theorem remark_4_9 {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {Q : Matrix m m ℝ} (hQ : Q.PosDef)
    {W : Submodule ℝ (m → ℝ)} {q₀ : m → ℝ} (hqW : q₀ ∈ W) (hq₀ : q₀ ≠ 0)
    (hnull : Bᵀ *ᵥ q₀ = 0) (ε η : ℝ) :
    (∀ q ∈ W, η * qf[Q, q] ≤ qf[stokesPressureSchur A B (ε • Q), q]) ↔ η ≤ ε := by
  constructor
  · intro h
    have hq := h q₀ hqW
    rw [stokesPenalty_schur_quadratic, Chapter03.stokesPressureSchur_quadratic, hnull] at hq
    simp only [zero_dotProduct, zero_add] at hq
    exact le_of_mul_le_mul_right hq
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq₀)
  · intro h q _
    have hq : 0 ≤ qf[Q, q] := by simpa only [star_trivial] using
      hQ.posSemidef.dotProduct_mulVec_nonneg q
    have hschur : 0 ≤ qf[Chapter03.stokesPressureSchur A B, q] := by
      simpa only [star_trivial] using
        (Chapter03.stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg q
    rw [stokesPenalty_schur_quadratic]
    linarith only [hschur, mul_le_mul_of_nonneg_right h hq]

omit [DecidableEq m] in
/-- An existing mesh-uniform lower Schur factor improves by $\varepsilon$
when the mass penalty is added. -/
theorem stokesPenalty_schur_lower_of_stable (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Q : Matrix m m ℝ) {W : Submodule ℝ (m → ℝ)} {η : ℝ}
    (hη : ∀ q ∈ W, η * qf[Q,q] ≤ qf[Chapter03.stokesPressureSchur A B,q])
    (ε : ℝ) :
    ∀ q ∈ W, (η + ε) * qf[Q, q] ≤ qf[stokesPressureSchur A B (ε • Q), q] := by
  intro q hq
  rw [stokesPenalty_schur_quadratic, add_mul]
  exact add_le_add_left (hη q hq) _

omit [DecidableEq n] [DecidableEq m] in
/-- With $T=Q$, a nonzero null mode of $B^T$ gives a pressure-only generalized
eigenvector of the penalized Stokes block system with eigenvalue $-\varepsilon$. -/
theorem stokesPenalty_hasPencilEigenvector (A P : Matrix n n ℝ)
    (B : Matrix m n ℝ) (Q : Matrix m m ℝ) (ε : ℝ)
    {q : m → ℝ} (hq : q ≠ 0) (hnull : Bᵀ *ᵥ q = 0) :
    HasPencilEigenvector (discreteStokesMatrix A B (ε • Q))
      (stokesBlockDiagonalPreconditioner P Q) (-ε) (Sum.elim 0 q) := by
  constructor
  · intro h
    apply hq
    funext i
    exact congrFun h (Sum.inr i)
  · have hsmul : (-ε) • Sum.elim (0 : n → ℝ) (Q *ᵥ q) =
        Sum.elim (0 : n → ℝ) ((-ε) • (Q *ᵥ q)) := by
      funext i
      cases i <;> simp
    simp [discreteStokesMatrix, fromBlocks_mulVec, hnull, neg_mulVec, smul_mulVec, hsmul]

omit [DecidableEq n] [DecidableEq m] in
/-- The lower block makes the discrete mass defect equal to the penalized
pressure action. Its pairing with each pressure test is the mass form. -/
theorem stokesPenalty_massDefect (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Q : Matrix m m ℝ) (ε : ℝ) {u f : n → ℝ} {p g : m → ℝ}
    (h : discreteStokesMatrix A B (ε • Q) *ᵥ Sum.elim u p = Sum.elim f g) :
    B *ᵥ u - g = ε • (Q *ᵥ p) ∧
      ∀ q : m → ℝ, q ⬝ᵥ (B *ᵥ u - g) = ε * (q ⬝ᵥ (Q *ᵥ p)) := by
  have hrow : B *ᵥ u - ε • (Q *ᵥ p) = g := by
    rw [discreteStokesMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      neg_mulVec, ← sub_eq_add_neg, Sum.elim_eq_iff] at h
    simpa only [smul_mulVec] using h.2
  have he : B *ᵥ u - g = ε • (Q *ᵥ p) := by rw [← hrow, sub_sub_cancel]
  exact ⟨he, fun q => by rw [he, dotProduct_smul, smul_eq_mul]⟩

/-- The negative upper endpoint in (4.30), with $\gamma^2=\varepsilon$,
has first-order coefficient $-\theta^2$ at zero penalty. -/
theorem stokesPenalty_negativeUpper_div_tendsto {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    Tendsto (fun ε : ℝ => ((δ - Real.sqrt (δ ^ 2 + 4 * δ * ε * θ ^ 2)) / 2) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-θ ^ 2)) := by
  let D (ε : ℝ) := δ + Real.sqrt (δ ^ 2 + 4 * δ * ε * θ ^ 2)
  have hD : Continuous D := by fun_prop
  have hD₀ : D 0 = 2 * δ := by
    simp [D, Real.sqrt_sq hδ.le]
    ring
  have ht : Tendsto (fun ε => (-2 * δ * θ ^ 2) / D ε) (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 * δ * θ ^ 2) / D 0)) :=
    tendsto_const_nhds.div hD.continuousAt.continuousWithinAt (by rw [hD₀]; positivity)
  rw [hD₀, show (-2 * δ * θ ^ 2) / (2 * δ) = -θ ^ 2 by field_simp [hδ.ne']] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεp : 0 < ε := hε
  have hrad : 0 ≤ δ ^ 2 + 4 * δ * ε * θ ^ 2 := by positivity
  let r := Real.sqrt (δ ^ 2 + 4 * δ * ε * θ ^ 2)
  have hr : r ^ 2 = δ ^ 2 + 4 * δ * ε * θ ^ 2 := Real.sq_sqrt hrad
  have hDε : 0 < δ + r := add_pos_of_pos_of_nonneg hδ (Real.sqrt_nonneg _)
  change (-2 * δ * θ ^ 2) / (δ + r) = ((δ - r) / 2) / ε
  field_simp [hDε.ne', hεp.ne']
  nlinarith only [hr]

end ElmanSilvesterWathen.Chapter04
