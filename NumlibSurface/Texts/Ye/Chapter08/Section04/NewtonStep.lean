/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.CentralPath
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative

/-!
# Ye, Section 8.4.4: The homogeneous MCP Newton step

The two-block Newton system linearizes the residual and the coordinate
products [ye1997interior]. The corrected slack adds the exact nonlinear
remainder of the field, giving explicit formulas for the new residual and
complementarity gap.

The identities in Lemmas 8.27 and 8.28 are algebraic in the forcing,
centering, and step-size parameters. Strict positivity of the new
iterate requires the neighborhood estimates of Theorem 8.29.

## Deviations from the source

* **Lemma 8.28(ii)** (typo). The statement prints $(x^+)s^+$ for $(x^+)^Ts^+$, and the proof
  prints the cross term as $d_x^Ts^k+d_x^Tx^k$ for $d_x^Ts^k+d_s^Tx^k$. See `Ye.lemma_8_28_ii`.
-/

open Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))
local notation "N" => (Fintype.card (n ⊕ Unit) : ℝ)
local notation "e" => homogeneousMcpOnes

/-- The mean coordinate product of the augmented primal and slack vectors
in Equations (8.42)–(8.43). -/
noncomputable def homogeneousMcpMean (p : W × W) : ℝ :=
  ⟪p.1, p.2⟫ / N

/-- Multiplying the mean by the number of augmented coordinates gives the
complementarity gap. -/
theorem homogeneousMcp_card_mul_mean (p : W × W) : N * homogeneousMcpMean p = ⟪p.1, p.2⟫ := by
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [homogeneousMcpMean, mul_comm, div_mul_cancel₀ _ hN.ne']

/-- **Equations (8.42)–(8.43)** of [ye1997interior]. The homogeneous MCP
Newton system linearizes the residual with forcing parameter $\eta$
and the coordinate products with centering parameter $\gamma$. -/
structure homogeneousMcpNewtonSystem (f : V → V) (p : W × W) (η γ : ℝ)
    (d : W × W) : Prop where
  residual_eq :
    d.2 - fderiv ℝ (homogeneousMcpField f) p.1 d.1 = (-η) • homogeneousMcpResidual f p
  product_eq :
    coordProduct p.1 d.2 + coordProduct p.2 d.1 =
      (γ * homogeneousMcpMean p) • e - coordProduct p.1 p.2

/-- The coefficient map of the residual equation and coordinate-product
equation in the Newton system. -/
noncomputable def homogeneousMcpNewtonOperator (f : V → V) (p : W × W) :
    (W × W) →ₗ[ℝ] (W × W) := by
  classical
  let u := LinearMap.fst ℝ W W
  let v := LinearMap.snd ℝ W W
  exact (v - (fderiv ℝ (homogeneousMcpField f) p.1).toLinearMap.comp u).prod
    (((Matrix.diagonal fun i => p.1 i).toEuclideanLin.comp v) +
      ((Matrix.diagonal fun i => p.2 i).toEuclideanLin.comp u))

/-- The Newton coefficient map evaluates to the two linearization
blocks. -/
theorem homogeneousMcpNewtonOperator_apply (f : V → V) (p d : W × W) :
    homogeneousMcpNewtonOperator f p d =
      (d.2 - fderiv ℝ (homogeneousMcpField f) p.1 d.1,
        coordProduct p.1 d.2 + coordProduct p.2 d.1) := by
  classical
  apply Prod.ext
  · rfl
  · ext i
    change Matrix.mulVec (Matrix.diagonal (fun j => p.1 j)) d.2.ofLp i +
        Matrix.mulVec (Matrix.diagonal (fun j => p.2 j)) d.1.ofLp i =
      p.1 i * d.2 i + p.2 i * d.1 i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]

/-- A direction solves the Newton system exactly when its image by the
coefficient map equals the forcing and centering right-hand sides. -/
theorem homogeneousMcpNewtonSystem_iff_operator {f : V → V} {p d : W × W} {η γ : ℝ} :
    homogeneousMcpNewtonSystem f p η γ d ↔
      homogeneousMcpNewtonOperator f p d =
        ((-η) • homogeneousMcpResidual f p,
          (γ * homogeneousMcpMean p) • e - coordProduct p.1 p.2) := by
  rw [homogeneousMcpNewtonOperator_apply, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.residual_eq, h.product_eq⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The homogeneous Newton coefficient map is injective at a positive
pair if the field Jacobian has nonnegative quadratic form. -/
theorem homogeneousMcpNewtonOperator_injective {f : V → V} {p : W × W}
    (hp : p ∈ positivePairs (n ⊕ Unit))
    (hA : ∀ d, 0 ≤ ⟪d, fderiv ℝ (homogeneousMcpField f) p.1 d⟫) :
    Function.Injective (homogeneousMcpNewtonOperator f p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  rw [homogeneousMcpNewtonOperator_apply] at hd
  have hu : d.2 = fderiv ℝ (homogeneousMcpField f) p.1 d.1 :=
    sub_eq_zero.mp (congrArg Prod.fst hd)
  have hv (i : n ⊕ Unit) : p.1 i * d.2 i + p.2 i * d.1 i = 0 :=
    congrArg (fun z : W × W => z.2 i) hd
  have hx := mem_interior_nonnegOrthant_iff.mp hp.1
  have hs := mem_interior_nonnegOrthant_iff.mp hp.2
  have hscalar (i : n ⊕ Unit) :
      p.1 i * (d.1 i * d.2 i) + p.2 i * (d.1 i) ^ 2 = 0 := by
    linear_combination d.1 i * hv i
  have hneg (i : n ⊕ Unit) : d.1 i * d.2 i ≤ 0 := by
    have hsquare := mul_nonneg (hs i).le (sq_nonneg (d.1 i))
    exact nonpos_of_mul_nonpos_left (by linarith only [hsquare, hscalar i]) (hx i)
  have hsum : 0 ≤ ∑ i, d.1 i * d.2 i := by
    rw [← inner_eq_sum_coordProduct, hu]
    exact hA _
  have hzero (i : n ⊕ Unit) : d.1 i * d.2 i = 0 := by
    have hi : -(d.1 i * d.2 i) ≤ ∑ j, -(d.1 j * d.2 j) :=
      Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hneg j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at hi
    exact le_antisymm (hneg i) (hsum.trans (neg_le_neg_iff.mp hi))
  have hdx : d.1 = 0 := by
    ext i
    have h := hscalar i
    rw [hzero i, mul_zero, zero_add] at h
    have hsq := (mul_eq_zero.mp h).resolve_left (hs i).ne'
    exact sq_eq_zero_iff.mp hsq
  exact Prod.ext hdx (by rw [hu, hdx, map_zero]; rfl)

/-- For a differentiable monotone original field, the derivative of the
homogeneous extension has nonnegative quadratic form at positive points. -/
theorem homogeneousMcpField_fderiv_nonneg {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) {x : W} (hx : x ∈ W₊) :
    ∀ d, 0 ≤ ⟪d, fderiv ℝ (homogeneousMcpField f) x d⟫ := by
  have hc : Convex ℝ (nonnegOrthant n) := by
    intro a ha b hb s t hs ht _ i
    exact add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i))
  have hm : IsMonotoneOperatorOn f (interior (nonnegOrthant n)) :=
    isMonotoneOperatorOn_iff.mpr fun x hx y hy => by
      simpa only [real_inner_comm (f x - f y) (x - y)] using hmono x hx y hy
  have hder := (isMonotoneOperatorOn_iff_fderiv_nonneg isOpen_interior hc.interior
    (fun y hy => (hf y hy).differentiableWithinAt)).mp hm
  have hy := normalize_mem_positiveOrthant hx
  have ht := (mem_positiveOrthant_homogeneousMcpBlocks.mp hx).2
  obtain ⟨hjac, hpsd⟩ := lemma_8_24 ht (hf _ hy).hasFDerivAt fun v => by
    simpa only [real_inner_comm v (fderiv ℝ f (homogeneousMcpNormalize x) v)] using hder _ hy v
  rw [hjac.fderiv]
  exact hpsd

/-- The Newton system in Equations (8.42)–(8.43) has a unique direction at
each positive primal-slack pair for a differentiable monotone field. -/
theorem homogeneousMcpNewtonSystem_existsUnique {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) {p : W × W} (hp : p ∈ positivePairs (n ⊕ Unit))
    (η γ : ℝ) : ∃! d, homogeneousMcpNewtonSystem f p η γ d := by
  have hinj := homogeneousMcpNewtonOperator_injective hp
    (homogeneousMcpField_fderiv_nonneg hf hmono hp.1)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨d, hd⟩ := hsurj
    ((-η) • homogeneousMcpResidual f p,
      (γ * homogeneousMcpMean p) • e - coordProduct p.1 p.2)
  refine ⟨d, homogeneousMcpNewtonSystem_iff_operator.mpr hd, ?_⟩
  intro d' hd'
  exact hinj ((homogeneousMcpNewtonSystem_iff_operator.mp hd').trans hd.symm)

/-- The Jacobian of the homogeneous field satisfies the derivative of the
zero-pairing identity in Equation (8.41). -/
theorem homogeneousMcpField_fderiv_inner {f : V → V} {x : W} (hx : x ∈ W₊)
    (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize x)) (d : W) :
    ⟪x, fderiv ℝ (homogeneousMcpField f) x d⟫ = -⟪homogeneousMcpField f x, d⟫ := by
  have ht := (mem_positiveOrthant_homogeneousMcpBlocks.mp hx).2.ne'
  rw [(hasFDerivAt_homogeneousMcpField ht hf.hasFDerivAt).fderiv]
  exact theorem_8_25_i_inner_derivative f ht d _

/-- Summing Equation (8.43) gives the exact linear term in the
complementarity gap. -/
theorem homogeneousMcpNewtonSystem.linear_gap {f : V → V} {p d : W × W} {η γ : ℝ}
    (hd : homogeneousMcpNewtonSystem f p η γ d) :
    ⟪p.1, d.2⟫ + ⟪d.1, p.2⟫ = (γ - 1) * ⟪p.1, p.2⟫ := by
  have h := congrArg (fun z : W => ∑ i, z i) hd.product_eq
  change (∑ i, (p.1 i * d.2 i + p.2 i * d.1 i)) =
    ∑ i : n ⊕ Unit, (γ * homogeneousMcpMean p * (e : W) i - p.1 i * p.2 i) at h
  simp only [homogeneousMcpOnes_apply, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simp only [← inner_eq_sum_coordProduct, real_inner_comm d.1 p.2] at h
  rw [mul_comm γ, ← mul_assoc, homogeneousMcp_card_mul_mean] at h
  linarith only [h]

/-- The primal Newton direction paired with the residual is determined by
the forcing and centering parameters. -/
theorem homogeneousMcpNewtonSystem.inner_residual {f : V → V} {p d : W × W} {η γ : ℝ}
    (hx : p.1 ∈ W₊) (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize p.1))
    (hd : homogeneousMcpNewtonSystem f p η γ d) :
    ⟪d.1, homogeneousMcpResidual f p⟫ = (γ + η - 1) * ⟪p.1, p.2⟫ := by
  have hr := congrArg (fun z : W => ⟪p.1, z⟫) hd.residual_eq
  have hr₀ : ⟪p.1, homogeneousMcpResidual f p⟫ = ⟪p.1, p.2⟫ := by
    change ⟪p.1, p.2 - homogeneousMcpField f p.1⟫ = _
    rw [inner_sub_right, theorem_8_25_i_inner, sub_zero]
  rw [inner_sub_right, homogeneousMcpField_fderiv_inner hx hf,
    real_inner_smul_right, hr₀] at hr
  change ⟪d.1, p.2 - homogeneousMcpField f p.1⟫ = _
  rw [inner_sub_right, real_inner_comm (homogeneousMcpField f p.1) d.1]
  linarith only [hd.linear_gap, hr]

/-- **Lemma 8.27** of [ye1997interior]. The product of the primal and slack
Newton directions is the derivative quadratic form plus the forcing and
centering correction. -/
theorem lemma_8_27 {f : V → V} {p d : W × W} {η γ : ℝ}
    (hx : p.1 ∈ W₊) (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize p.1))
    (hd : homogeneousMcpNewtonSystem f p η γ d) :
    ⟪d.1, d.2⟫ = ⟪d.1, fderiv ℝ (homogeneousMcpField f) p.1 d.1⟫ +
      η * (1 - η - γ) * N * homogeneousMcpMean p := by
  have h := congrArg (fun z : W => ⟪d.1, z⟫) hd.residual_eq
  rw [inner_sub_right, real_inner_smul_right, hd.inner_residual hx hf] at h
  rw [mul_assoc (η * (1 - η - γ)), homogeneousMcp_card_mul_mean]
  linear_combination h

/-- **Equations (8.46)–(8.47)** of [ye1997interior]. The corrected step
adds the full derivative remainder of the homogeneous field to the
linear slack trial. -/
noncomputable def homogeneousMcpStep (f : V → V) (p d : W × W) (α : ℝ) : W × W :=
  let x := p.1 + α • d.1
  let r := homogeneousMcpField f x - homogeneousMcpField f p.1 -
    α • fderiv ℝ (homogeneousMcpField f) p.1 d.1
  (x, p.2 + α • d.2 + r)

/-- The primal part of the corrected step is $x+\alpha d_x$. -/
@[simp]
theorem homogeneousMcpStep_fst (f : V → V) (p d : W × W) (α : ℝ) :
    (homogeneousMcpStep f p d α).1 = p.1 + α • d.1 := rfl

/-- Equation (8.42) simplifies the corrected slack to the field at the
new primal vector plus the scaled old residual. -/
theorem homogeneousMcpNewtonSystem.corrected_slack {f : V → V} {p d : W × W} {η γ : ℝ}
    (hd : homogeneousMcpNewtonSystem f p η γ d) (α : ℝ) :
    (homogeneousMcpStep f p d α).2 =
      homogeneousMcpField f (homogeneousMcpStep f p d α).1 +
        (1 - α * η) • homogeneousMcpResidual f p := by
  let x := p.1 + α • d.1
  change p.2 + α • d.2 + (homogeneousMcpField f x - homogeneousMcpField f p.1 -
    α • fderiv ℝ (homogeneousMcpField f) p.1 d.1) =
    homogeneousMcpField f x + (1 - α * η) • homogeneousMcpResidual f p
  calc
    _ = homogeneousMcpField f x + homogeneousMcpResidual f p +
        α • (d.2 - fderiv ℝ (homogeneousMcpField f) p.1 d.1) := by
      rw [smul_sub]
      unfold homogeneousMcpResidual
      abel
    _ = _ := by
      rw [hd.residual_eq, smul_smul, mul_neg, neg_smul, sub_smul, one_smul]
      abel

/-- **Lemma 8.28(i)** of [ye1997interior]. The corrected residual is the
old residual multiplied by $1-\alpha\eta$. -/
theorem lemma_8_28_i {f : V → V} {p d : W × W} {η γ : ℝ}
    (hd : homogeneousMcpNewtonSystem f p η γ d) (α : ℝ) :
    homogeneousMcpResidual f (homogeneousMcpStep f p d α) =
      (1 - α * η) • homogeneousMcpResidual f p := by
  change (homogeneousMcpStep f p d α).2 -
    homogeneousMcpField f (homogeneousMcpStep f p d α).1 = _
  rw [hd.corrected_slack, add_sub_cancel_left]

/-- **Lemma 8.28(ii)** of [ye1997interior]. For a strictly positive $x^k$ at which $f$ is
differentiable after normalization, a Newton direction of (8.42)–(8.43) and any step size
$\alpha$, the corrected step satisfies
$$(x^+)^Ts^+=(x^k)^Ts^k(1-\alpha(1-\gamma))+\alpha^2\eta(1-\eta-\gamma)(n+1)\mu^k.$$

**Typo.** The source prints the left side as $(x^+)s^+$, and the cross term in its proof as
$d_x^Ts^k+d_x^Tx^k$. They are $(x^+)^Ts^+$ and $d_x^Ts^k+d_s^Tx^k$, the latter by (8.43). -/
theorem lemma_8_28_ii {f : V → V} {p d : W × W} {η γ : ℝ}
    (hx : p.1 ∈ W₊) (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize p.1))
    (hd : homogeneousMcpNewtonSystem f p η γ d) (α : ℝ) :
    ⟪(homogeneousMcpStep f p d α).1, (homogeneousMcpStep f p d α).2⟫ =
      ⟪p.1, p.2⟫ * (1 - α * (1 - γ)) +
        α ^ 2 * η * (1 - η - γ) * N * homogeneousMcpMean p := by
  have hr : ⟪p.1, homogeneousMcpResidual f p⟫ = ⟪p.1, p.2⟫ := by
    change ⟪p.1, p.2 - homogeneousMcpField f p.1⟫ = _
    rw [inner_sub_right, theorem_8_25_i_inner, sub_zero]
  rw [hd.corrected_slack, inner_add_right, theorem_8_25_i_inner, zero_add,
    real_inner_smul_right, homogeneousMcpStep_fst, inner_add_left, real_inner_smul_left,
    hr, hd.inner_residual hx hf,
    mul_assoc (α ^ 2 * η * (1 - η - γ)), homogeneousMcp_card_mul_mean]
  ring

/-- **Lemma 8.28** of [ye1997interior]. The corrected residual and gap
satisfy both exact update formulas. -/
theorem lemma_8_28 {f : V → V} {p d : W × W} {η γ : ℝ}
    (hx : p.1 ∈ W₊) (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize p.1))
    (hd : homogeneousMcpNewtonSystem f p η γ d) (α : ℝ) :
    homogeneousMcpResidual f (homogeneousMcpStep f p d α) =
        (1 - α * η) • homogeneousMcpResidual f p ∧
      ⟪(homogeneousMcpStep f p d α).1, (homogeneousMcpStep f p d α).2⟫ =
        ⟪p.1, p.2⟫ * (1 - α * (1 - γ)) +
          α ^ 2 * η * (1 - η - γ) * N * homogeneousMcpMean p :=
  ⟨lemma_8_28_i hd α, lemma_8_28_ii hx hf hd α⟩

/-- With $\gamma=1-\eta$, the residual and the mean coordinate product
are scaled by the same factor at every step size. -/
theorem homogeneousMcpStep_synchronized {f : V → V} {p d : W × W} {η : ℝ}
    (hx : p.1 ∈ W₊) (hf : DifferentiableAt ℝ f (homogeneousMcpNormalize p.1))
    (hd : homogeneousMcpNewtonSystem f p η (1 - η) d) (α : ℝ) :
    homogeneousMcpResidual f (homogeneousMcpStep f p d α) =
        (1 - α * η) • homogeneousMcpResidual f p ∧
      homogeneousMcpMean (homogeneousMcpStep f p d α) =
        (1 - α * η) * homogeneousMcpMean p := by
  refine ⟨lemma_8_28_i hd α, ?_⟩
  unfold homogeneousMcpMean
  rw [lemma_8_28_ii hx hf hd α]
  ring

end Ye
