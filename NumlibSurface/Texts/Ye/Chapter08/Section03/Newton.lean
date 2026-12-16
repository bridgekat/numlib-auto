/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section03

/-!
# Ye, Section 8.3.2: Semidefinite scaling and Newton directions

The positive definite scaling in the semidefinite primal-dual algorithm
[ye1997interior] puts the primal matrix and dual slack in the same square-root
coordinates. The direction solves the equivalent scaled Newton system and
preserves both affine feasible systems.

## Main definitions

* `Ye.semidefiniteScaling` is the positive definite scaling matrix $D$.
* `Ye.semidefiniteBalancedFactor` and `Ye.semidefiniteBalancedProduct` give
  the matrices $V^{1/2}$ and $V$ in the balanced coordinates.
* `Ye.semidefiniteNewtonSystem` and `Ye.semidefiniteScaledNewtonSystem` are
  the original and scaled systems (8.18) and (8.19).
* `Ye.semidefiniteScaledNewtonDirection` and `Ye.semidefiniteNewtonDirection`
  give the scaled Gram solve and its recovery in the original coordinates.

## Main results

* `Ye.semidefiniteBalancedFactor_properties` identifies the common factor
  and the trace of its square with the complementarity gap.
* `Ye.semidefiniteNewtonSystem_scale_iff` proves equivalence of the two systems.
* `Ye.semidefiniteNewtonDirection_solves` verifies the recovered direction
  when the scaled Gram matrix is invertible.
* `Ye.semidefiniteScaledNewtonSystem_step_gap` gives the exact complementarity
  gap after a scaled step of any length.

## Deviations from the source

* **Newton direction after (8.19)** (typo). The source prints $d_y=G^{-1}\mathcal A'R'$ and
  $d_S=\mathcal A^Td_y$; equations (8.18) and (8.19) force a negative sign in both. See
  `Ye.semidefiniteScaledNewtonDirection` and `Ye.semidefiniteNewtonDirection`.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Ye

variable {n : Type*} [Fintype n]

open scoped Classical in
private theorem posDef_cfcSqrt {X : Matrix n n ℝ} (hX : X.PosDef) :
    (CFC.sqrt X).PosDef := by
  have hps := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hs := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  exact hps.posDef_iff_isUnit.mpr (isUnit_mul_self_iff.mp (hs.symm ▸ hX.isUnit))

variable [DecidableEq n]

private theorem posDef_congruence {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hAu : IsUnit A) (hB : B.PosDef) : (A * B * A).PosDef := by
  simpa only [star_eq_conjTranspose, hA.eq] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := B) hAu).mpr hB

/-- **Section 8.3.2** of [ye1997interior]. The semidefinite scaling is
$D=X^{1/2}(X^{1/2}SX^{1/2})^{-1/2}X^{1/2}$. -/
noncomputable def semidefiniteScaling (X S : Matrix n n ℝ) : Matrix n n ℝ :=
  let R := CFC.sqrt X
  R * (CFC.sqrt (R * S * R))⁻¹ * R

/-- For positive definite $X$ and $S$, the scaling $D$ is positive definite
and satisfies the congruence equation $DSD=X$. -/
theorem semidefiniteScaling_posDef_and_congruence {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) :
    let D := semidefiniteScaling X S
    D.PosDef ∧ D * S * D = X := by
  let R := CFC.sqrt X
  let T := CFC.sqrt (R * S * R)
  let D := semidefiniteScaling X S
  have hR : R.PosDef := posDef_cfcSqrt hX
  have hT : T.PosDef := posDef_cfcSqrt (posDef_congruence hR.isHermitian hR.isUnit hS)
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hT₂ : T * T = R * S * R :=
    CFC.sqrt_mul_sqrt_self _ (posDef_congruence hR.isHermitian hR.isUnit hS).posSemidef.nonneg
  have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have hLT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTd
  have hRT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTd
  have hinner : T⁻¹ * (R * S * R) * T⁻¹ = 1 := by
    rw [← hT₂, ← Matrix.mul_assoc T⁻¹ T T, hLT, Matrix.one_mul, hRT]
  change D.PosDef ∧ D * S * D = X
  refine ⟨posDef_congruence hR.isHermitian hR.isUnit hT.inv, ?_⟩
  calc
    D * S * D = R * (T⁻¹ * (R * S * R) * T⁻¹) * R := by
      change (R * T⁻¹ * R) * S * (R * T⁻¹ * R) = _
      noncomm_ring
    _ = X := by rw [hinner, Matrix.mul_one, hR₂]

/-- **Section 8.3.2** of [ye1997interior]. The common balanced factor is
$W=D^{1/2}SD^{1/2}$, written $V^{1/2}$ in the source. -/
noncomputable def semidefiniteBalancedFactor (X S : Matrix n n ℝ) : Matrix n n ℝ :=
  let U := CFC.sqrt (semidefiniteScaling X S)
  U * S * U

private theorem sqrt_scaling_cancels {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) :
    let U := CFC.sqrt (semidefiniteScaling X S)
    U⁻¹ * U = 1 ∧ U * U⁻¹ = 1 := by
  let U := CFC.sqrt (semidefiniteScaling X S)
  have hU : U.PosDef := posDef_cfcSqrt (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU.isUnit
  exact ⟨Matrix.nonsing_inv_mul U hu, Matrix.mul_nonsing_inv U hu⟩

/-- The balanced factor is positive definite. Its primal expression is
$D^{-1/2}XD^{-1/2}$, and the trace of its square equals $S\bullet X$. -/
theorem semidefiniteBalancedFactor_properties {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) :
    let U := CFC.sqrt (semidefiniteScaling X S)
    let W := semidefiniteBalancedFactor X S
    W.PosDef ∧ U⁻¹ * X * U⁻¹ = W ∧ (W * W).trace = matrixInner S X := by
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let W := semidefiniteBalancedFactor X S
  obtain ⟨hD, hDSD⟩ := semidefiniteScaling_posDef_and_congruence hX hS
  change D * S * D = X at hDSD
  have hU : U.PosDef := posDef_cfcSqrt hD
  have hU₂ : U * U = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hW : W.PosDef := posDef_congruence hU.isHermitian hU.isUnit hS
  obtain ⟨hLU, hRU⟩ := sqrt_scaling_cancels hX hS
  change U⁻¹ * U = 1 at hLU
  change U * U⁻¹ = 1 at hRU
  have hbalance : U⁻¹ * X * U⁻¹ = W := by
    calc
      U⁻¹ * X * U⁻¹ = (U⁻¹ * U) * (U * S * U) * (U * U⁻¹) := by
        rw [← hDSD, ← hU₂]
        noncomm_ring
      _ = W := by
        change (U⁻¹ * U) * (U * S * U) * (U * U⁻¹) = U * S * U
        rw [hLU, hRU, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hW, hbalance, ?_⟩
  change (W * W).trace = matrixInner S X
  have hprod : (U * S * U) * (U⁻¹ * X * U⁻¹) = U * (S * X) * U⁻¹ := by
    calc
      _ = U * S * (U * U⁻¹) * X * U⁻¹ := by noncomm_ring
      _ = _ := by rw [hRU, Matrix.mul_one, Matrix.mul_assoc U S X]
  calc
    (W * W).trace = ((U * S * U) * (U⁻¹ * X * U⁻¹)).trace := by
      change (U * S * U * W).trace = _
      rw [hbalance]
    _ = matrixInner S X := by
      rw [hprod, trace_mul_cycle, hLU, Matrix.one_mul, matrixInner, hS.isHermitian.isSymm.eq]

/-- The complementarity matrix $V$ in Section 8.3.2 is the square of the
common balanced factor. -/
noncomputable def semidefiniteBalancedProduct (X S : Matrix n n ℝ) : Matrix n n ℝ :=
  let W := semidefiniteBalancedFactor X S
  W * W

/-- The matrix $V$ is positive definite, its positive square root is the
balanced factor, and its trace is the complementarity gap. -/
theorem semidefiniteBalancedProduct_properties {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) :
    let V := semidefiniteBalancedProduct X S
    V.PosDef ∧ CFC.sqrt V = semidefiniteBalancedFactor X S ∧ V.trace = matrixInner S X := by
  let W := semidefiniteBalancedFactor X S
  let V := semidefiniteBalancedProduct X S
  obtain ⟨hW, _, htrace⟩ := semidefiniteBalancedFactor_properties hX hS
  have hV : V.PosDef := by
    change (W * W).PosDef
    simpa only [Matrix.mul_one] using
      posDef_congruence hW.isHermitian hW.isUnit (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)
  exact ⟨hV, (CFC.sqrt_eq_iff V W hV.posSemidef.nonneg hW.posSemidef.nonneg).mpr rfl, htrace⟩


/-- The residual on the right side of (8.18), using the mean complementarity
$\mu=(S\bullet X)/n$. -/
noncomputable def semidefiniteNewtonResidual (X S : Matrix n n ℝ) (γ : ℝ) : Matrix n n ℝ :=
  (γ * (matrixInner S X / (Fintype.card n : ℝ))) • X⁻¹ - S

/-- The scaled Newton residual is the same congruence on both sides of
$R=\gamma\mu X^{-1}-S$. Its expression in the balanced factor is
$R'=\gamma\mu W^{-1}-W$. -/
theorem semidefiniteNewtonResidual_scaled {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (γ : ℝ) :
    let U := CFC.sqrt (semidefiniteScaling X S)
    let W := semidefiniteBalancedFactor X S
    U * semidefiniteNewtonResidual X S γ * U =
      (γ * (matrixInner S X / (Fintype.card n : ℝ))) • W⁻¹ - W := by
  let U := CFC.sqrt (semidefiniteScaling X S)
  let W := semidefiniteBalancedFactor X S
  have hBalance : U⁻¹ * X * U⁻¹ = W := (semidefiniteBalancedFactor_properties hX hS).2.1
  obtain ⟨hLU, hRU⟩ := sqrt_scaling_cancels hX hS
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hInv : U * X⁻¹ * U = W⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hBalance]
    calc
      (U⁻¹ * X * U⁻¹) * (U * X⁻¹ * U) =
          U⁻¹ * X * (U⁻¹ * U) * X⁻¹ * U := by noncomm_ring
      _ = 1 := by
        rw [hLU, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_right X U⁻¹ hXd, hLU]
  change U * semidefiniteNewtonResidual X S γ * U = _ • W⁻¹ - W
  unfold semidefiniteNewtonResidual
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hInv]
  rfl


variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The primal, multiplier, and slack components of a semidefinite Newton direction. -/
structure SemidefiniteNewtonDirection (m n : Type*) where
  /-- Direction in the primal matrix. -/
  primal : Matrix n n ℝ
  /-- Direction in the dual multiplier. -/
  multiplier : m → ℝ
  /-- Direction in the dual slack. -/
  slack : Matrix n n ℝ

/-- **Equation (8.18)** of [ye1997interior]. The Newton equation couples the
primal and slack directions while the remaining equations preserve the primal
and dual affine constraints. -/
def semidefiniteNewtonSystem (P : SemidefiniteProgram m n) (X S : Matrix n n ℝ)
    (γ : ℝ) (d : SemidefiniteNewtonDirection m n) : Prop :=
  let D := semidefiniteScaling X S
  d.primal.IsHermitian ∧ d.slack.IsHermitian ∧
    D⁻¹ * d.primal * D⁻¹ + d.slack = semidefiniteNewtonResidual X S γ ∧
    (∀ i, matrixInner (P.A i) d.primal = 0) ∧
    d.slack = -(∑ i, d.multiplier i • P.A i)

/-- The directions in the scaled system are obtained by congruence with
$D^{-1/2}$ on the primal matrix and with $D^{1/2}$ on the slack. -/
noncomputable def semidefiniteNewtonDirectionScale (D : Matrix n n ℝ)
    (d : SemidefiniteNewtonDirection m n) : SemidefiniteNewtonDirection m n :=
  let U := CFC.sqrt D
  ⟨U⁻¹ * d.primal * U⁻¹, d.multiplier, U * d.slack * U⟩

/-- **Equation (8.19)** of [ye1997interior]. In scaled coordinates the primal
and slack directions sum to $R'=D^{1/2}(\gamma\mu X^{-1}-S)D^{1/2}$. The same
square-root factor acts on both sides of the residual matrix. -/
def semidefiniteScaledNewtonSystem (P : SemidefiniteProgram m n) (X S : Matrix n n ℝ)
    (γ : ℝ) (d : SemidefiniteNewtonDirection m n) : Prop :=
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  d.primal.IsHermitian ∧ d.slack.IsHermitian ∧
    d.primal + d.slack = U * semidefiniteNewtonResidual X S γ * U ∧
    (∀ i, matrixInner (semidefiniteScaledConstraint P D i) d.primal = 0) ∧
    d.slack = -(∑ i, d.multiplier i • semidefiniteScaledConstraint P D i)

private theorem sdp_sandwich_cancel {U V : Matrix n n ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (T : Matrix n n ℝ) :
    U * (V * T * V) * U = T := by
  calc
    _ = (U * V) * T * (V * U) := by noncomm_ring
    _ = T := by rw [hUV, hVU, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq n] in
private theorem sdp_sandwich_isHermitian {U T : Matrix n n ℝ}
    (hU : U.IsHermitian) (hT : T.IsHermitian) : (U * T * U).IsHermitian := by
  simpa only [hU.eq] using Matrix.isHermitian_conjTranspose_mul_mul U hT

omit [DecidableEq n] in
private theorem sdp_trace_sandwich {U : Matrix n n ℝ} (hU : U.IsSymm)
    (A T : Matrix n n ℝ) : matrixInner A (U * T * U) = matrixInner (U * A * U) T := by
  simp only [matrixInner, transpose_mul, hU.eq, ← Matrix.mul_assoc]
  rw [trace_mul_cycle, ← Matrix.mul_assoc U Aᵀ U]

omit [DecidableEq n] [DecidableEq m] in
private theorem sdp_sandwich_sum (U : Matrix n n ℝ) (A : m → Matrix n n ℝ)
    (y : m → ℝ) :
    U * (-(∑ i, y i • A i)) * U = -(∑ i, y i • (U * A i * U)) := by
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq m] in
/-- Equations (8.18) and (8.19) are equivalent at a positive definite pair. -/
theorem semidefiniteNewtonSystem_scale_iff (P : SemidefiniteProgram m n)
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) (γ : ℝ)
    (d : SemidefiniteNewtonDirection m n) :
    semidefiniteNewtonSystem P X S γ d ↔
      semidefiniteScaledNewtonSystem P X S γ
        (semidefiniteNewtonDirectionScale (semidefiniteScaling X S) d) := by
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let R := semidefiniteNewtonResidual X S γ
  let A' := semidefiniteScaledConstraint P D
  let e := semidefiniteNewtonDirectionScale D d
  have hD : D.PosDef := (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hU : U.IsHermitian := (posDef_cfcSqrt hD).isHermitian
  have hU₂ : U * U = D := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  obtain ⟨hLU, hRU⟩ := sqrt_scaling_cancels hX hS
  change U⁻¹ * U = 1 at hLU
  change U * U⁻¹ = 1 at hRU
  have heX : e.primal = U⁻¹ * d.primal * U⁻¹ := rfl
  have heS : e.slack = U * d.slack * U := rfl
  have hleft : U * e.primal * U = d.primal := by
    rw [heX, sdp_sandwich_cancel hRU hLU]
  have hright : U⁻¹ * e.slack * U⁻¹ = d.slack := by
    rw [heS, sdp_sandwich_cancel hLU hRU]
  have hscaled : U * (D⁻¹ * d.primal * D⁻¹ + d.slack) * U = e.primal + e.slack := by
    rw [heX, heS, ← hU₂, Matrix.mul_inv_rev, Matrix.mul_add, Matrix.add_mul]
    congr 1
    calc
      _ = (U * U⁻¹) * (U⁻¹ * d.primal * U⁻¹) * (U⁻¹ * U) := by noncomm_ring
      _ = _ := by rw [hRU, hLU, Matrix.one_mul, Matrix.mul_one]
  have hpair (i : m) : matrixInner (A' i) e.primal = matrixInner (P.A i) d.primal := by
    change matrixInner (U * P.A i * U) e.primal = _
    rw [← sdp_trace_sandwich hU.isSymm, hleft]
  have hsum : U * (-(∑ i, d.multiplier i • P.A i)) * U =
      -(∑ i, e.multiplier i • A' i) :=
    sdp_sandwich_sum U P.A d.multiplier
  change
    (d.primal.IsHermitian ∧ d.slack.IsHermitian ∧ D⁻¹ * d.primal * D⁻¹ + d.slack = R ∧
      (∀ i, matrixInner (P.A i) d.primal = 0) ∧ d.slack = -(∑ i, d.multiplier i • P.A i)) ↔
    (e.primal.IsHermitian ∧ e.slack.IsHermitian ∧ e.primal + e.slack = U * R * U ∧
      (∀ i, matrixInner (A' i) e.primal = 0) ∧ e.slack = -(∑ i, e.multiplier i • A' i))
  constructor
  · rintro ⟨hp, hs, he, ha, hd⟩
    refine ⟨?_, ?_, ?_, fun i => (hpair i).trans (ha i), ?_⟩
    · exact heX.symm ▸ sdp_sandwich_isHermitian hU.inv hp
    · exact heS.symm ▸ sdp_sandwich_isHermitian hU hs
    · rw [← hscaled, he]
    · rw [heS, hd, hsum]
  · rintro ⟨hp, hs, he, ha, hd⟩
    refine ⟨hleft ▸ sdp_sandwich_isHermitian hU hp,
      hright ▸ sdp_sandwich_isHermitian hU.inv hs, ?_,
      fun i => (hpair i).symm.trans (ha i), ?_⟩
    · have h := hscaled.trans he
      have hc := congrArg (fun T : Matrix n n ℝ => U⁻¹ * T * U⁻¹) h
      simpa only [sdp_sandwich_cancel hLU hRU] using hc
    · rw [← hsum] at hd
      have h := heS.symm.trans hd
      have hc := congrArg (fun T : Matrix n n ℝ => U⁻¹ * T * U⁻¹) h
      simpa only [sdp_sandwich_cancel hLU hRU] using hc

omit [DecidableEq n] [DecidableEq m] in
private theorem sdp_newton_orthogonal {A : m → Matrix n n ℝ}
    {dX dS : Matrix n n ℝ} {dy : m → ℝ}
    (hX : ∀ i, matrixInner (A i) dX = 0) (hS : dS = -(∑ i, dy i • A i)) :
    matrixInner dS dX = 0 := by
  rw [hS]
  simp only [matrixInner, transpose_neg, transpose_sum, transpose_smul, Matrix.neg_mul,
    Matrix.sum_mul, Matrix.smul_mul, trace_neg, trace_sum, trace_smul, smul_eq_mul]
  have hz : ∀ i, ((A i)ᵀ * dX).trace = 0 := hX
  simp [hz]

omit [DecidableEq m] in
/-- The original Newton equations give zero Frobenius pairing of the
primal and slack directions. -/
theorem semidefiniteNewtonSystem_orthogonal {P : SemidefiniteProgram m n} {X S : Matrix n n ℝ}
    {γ : ℝ} {d : SemidefiniteNewtonDirection m n} (hd : semidefiniteNewtonSystem P X S γ d) :
    matrixInner d.slack d.primal = 0 :=
  sdp_newton_orthogonal hd.2.2.2.1 hd.2.2.2.2

omit [DecidableEq m] in
/-- The scaled Newton system has zero pairing of its primal and slack directions. -/
theorem semidefiniteScaledNewtonSystem_orthogonal {P : SemidefiniteProgram m n}
    {X S : Matrix n n ℝ} {γ : ℝ} {d : SemidefiniteNewtonDirection m n}
    (hd : semidefiniteScaledNewtonSystem P X S γ d) :
    matrixInner d.slack d.primal = 0 :=
  sdp_newton_orthogonal hd.2.2.2.1 hd.2.2.2.2

/-- Solve (8.19) by its scaled Gram system. The multiplier direction is
$-G^{-1}\mathcal A'R'$, and the slack direction is $-\mathcal A'^T d_y$.

**Typo.** The source prints a positive sign for the multiplier solve
and for the recovered unscaled slack direction. Equation (8.19) implies
$Gd_y=-\mathcal A'R'$, and (8.18) gives $d_S=-\mathcal A^Td_y$. -/
noncomputable def semidefiniteScaledNewtonDirection (P : SemidefiniteProgram m n)
    (X S : Matrix n n ℝ) (γ : ℝ) : SemidefiniteNewtonDirection m n :=
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let R' := U * semidefiniteNewtonResidual X S γ * U
  let A' := semidefiniteScaledConstraint P D
  let G := semidefiniteScaledGram P D
  let dy := -(G⁻¹ *ᵥ fun i => matrixInner (A' i) R')
  let ds := -(∑ i, dy i • A' i)
  ⟨R' - ds, dy, ds⟩

/-- Invertibility of the scaled Gram matrix makes the explicit scaled
direction a solution of (8.19). -/
theorem semidefiniteScaledNewtonDirection_solves (P : SemidefiniteProgram m n)
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) (γ : ℝ)
    (hG : IsUnit (semidefiniteScaledGram P (semidefiniteScaling X S))) :
    semidefiniteScaledNewtonSystem P X S γ (semidefiniteScaledNewtonDirection P X S γ) := by
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let R' := U * semidefiniteNewtonResidual X S γ * U
  let A' := semidefiniteScaledConstraint P D
  let G := semidefiniteScaledGram P D
  let g := fun i => matrixInner (A' i) R'
  let dy : m → ℝ := -(G⁻¹ *ᵥ g)
  let ds : Matrix n n ℝ := -(∑ i, dy i • A' i)
  have hD : D.PosDef := (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hU : U.IsHermitian := (posDef_cfcSqrt hD).isHermitian
  have hR : (semidefiniteNewtonResidual X S γ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((hX.isHermitian.isSymm.inv.smul _).sub hS.isHermitian.isSymm)
  have hR' : R'.IsHermitian := sdp_sandwich_isHermitian hU hR
  have hA (i : m) : (A' i).IsHermitian :=
    sdp_sandwich_isHermitian hU (Matrix.isHermitian_iff_isSymm.mpr (P.symm_A i))
  have hsSum : (∑ i, dy i • A' i).IsSymm := by
    change (∑ i, dy i • A' i)ᵀ = ∑ i, dy i • A' i
    simp only [transpose_sum, transpose_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (dy i • ·) (hA i).isSymm.eq)
  have hds : ds.IsHermitian := (Matrix.isHermitian_iff_isSymm.mpr hsSum).neg
  have hGd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hnormal : G *ᵥ dy = -g := by
    change G *ᵥ -(G⁻¹ *ᵥ g) = -g
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hGd, Matrix.one_mulVec]
  change (R' - ds).IsHermitian ∧ ds.IsHermitian ∧ R' - ds + ds = R' ∧
    (∀ i, matrixInner (A' i) (R' - ds) = 0) ∧ ds = -(∑ i, dy i • A' i)
  refine ⟨hR'.sub hds, hds, sub_add_cancel _ _, fun i => ?_, rfl⟩
  have hsum : matrixInner (A' i) (∑ j, dy j • A' j) = (G *ᵥ dy) i := by
    simp only [matrixInner, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul, G, A', semidefiniteScaledGram, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  calc
    matrixInner (A' i) (R' - ds) = g i + matrixInner (A' i) (∑ j, dy j • A' j) := by
      simp only [matrixInner, g, ds, sub_neg_eq_add, Matrix.mul_add, trace_add]
    _ = 0 := by rw [hsum, hnormal, Pi.neg_apply, add_neg_cancel]


/-- Recover the direction in (8.18) from its scaled multiplier:
$d_S=-\mathcal A^T d_y$ and $d_X=D(R-d_S)D$.

**Typo.** The source prints $d_S=\mathcal A^Td_y$. The third equation of (8.18) gives
$d_S=-\mathcal A^Td_y$. -/
noncomputable def semidefiniteNewtonDirection (P : SemidefiniteProgram m n)
    (X S : Matrix n n ℝ) (γ : ℝ) : SemidefiniteNewtonDirection m n :=
  let D := semidefiniteScaling X S
  let e := semidefiniteScaledNewtonDirection P X S γ
  let ds := -(∑ i, e.multiplier i • P.A i)
  ⟨D * (semidefiniteNewtonResidual X S γ - ds) * D, e.multiplier, ds⟩

/-- With an invertible scaled Gram matrix, the recovered direction solves
the original primal-dual Newton system (8.18). -/
theorem semidefiniteNewtonDirection_solves (P : SemidefiniteProgram m n)
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) (γ : ℝ)
    (hG : IsUnit (semidefiniteScaledGram P (semidefiniteScaling X S))) :
    semidefiniteNewtonSystem P X S γ (semidefiniteNewtonDirection P X S γ) := by
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let R := semidefiniteNewtonResidual X S γ
  let e := semidefiniteScaledNewtonDirection P X S γ
  let d := semidefiniteNewtonDirection P X S γ
  have hD : D.PosDef := (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hU₂ : U * U = D := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  obtain ⟨hLU, hRU⟩ := sqrt_scaling_cancels hX hS
  change U⁻¹ * U = 1 at hLU
  change U * U⁻¹ = 1 at hRU
  have he : semidefiniteScaledNewtonSystem P X S γ e :=
    semidefiniteScaledNewtonDirection_solves P hX hS γ hG
  have hS' : U * d.slack * U = e.slack := by
    change U * (-(∑ i, e.multiplier i • P.A i)) * U = _
    rw [sdp_sandwich_sum]
    exact he.2.2.2.2.symm
  have hX' : U⁻¹ * d.primal * U⁻¹ = e.primal := by
    change U⁻¹ * (D * (R - d.slack) * D) * U⁻¹ = _
    calc
      _ = (U⁻¹ * U) * (U * (R - d.slack) * U) * (U * U⁻¹) := by
        rw [← hU₂]
        noncomm_ring
      _ = U * R * U - e.slack := by
        rw [hLU, hRU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, hS']
      _ = e.primal := (eq_sub_of_add_eq he.2.2.1).symm
  have hscale : semidefiniteNewtonDirectionScale D d = e := by
    change SemidefiniteNewtonDirection.mk (U⁻¹ * d.primal * U⁻¹) e.multiplier
      (U * d.slack * U) = e
    rw [hX', hS']
  apply (semidefiniteNewtonSystem_scale_iff P hX hS γ d).mpr
  change semidefiniteScaledNewtonSystem P X S γ (semidefiniteNewtonDirectionScale D d)
  rwa [hscale]

omit [DecidableEq m] in
/-- A step of any length along a solution of (8.18) preserves the primal
and dual affine equalities. The two updated matrices remain Hermitian. -/
theorem semidefiniteNewtonSystem_affine_step {P : SemidefiniteProgram m n} {X : Matrix n n ℝ}
    {ys : (m → ℝ) × Matrix n n ℝ} {γ : ℝ} {d : SemidefiniteNewtonDirection m n}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hd : semidefiniteNewtonSystem P X ys.2 γ d) (θ : ℝ) :
    let X' := X + θ • d.primal
    let y' := ys.1 + θ • d.multiplier
    let S' := ys.2 + θ • d.slack
    X'.IsHermitian ∧ S'.IsHermitian ∧
      (∀ i, matrixInner (P.A i) X' = P.b i) ∧ (∑ i, y' i • P.A i) + S' = P.C := by
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hX.isHermitian.isSymm.add (hd.1.isSymm.smul θ)),
    Matrix.isHermitian_iff_isSymm.mpr (hS.isHermitian.isSymm.add (hd.2.1.isSymm.smul θ)), ?_, ?_⟩
  · intro i
    have he : matrixInner (P.A i) (X + θ • d.primal) =
        matrixInner (P.A i) X + θ * matrixInner (P.A i) d.primal := by
      simp only [matrixInner, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
    rw [he, hd.2.2.2.1 i, mul_zero, add_zero]
    exact hx.2 i
  · have hs : (∑ i, ys.1 i • P.A i) + ys.2 = P.C := hy.2
    change (∑ i, (ys.1 + θ • d.multiplier) i • P.A i) + (ys.2 + θ • d.slack) = P.C
    rw [hd.2.2.2.2, ← hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg]
    abel



omit [DecidableEq n] in
private theorem sdp_matrixInner_comm (A B : Matrix n n ℝ) :
    matrixInner A B = matrixInner B A := by
  unfold matrixInner
  rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]

omit [DecidableEq m] in
/-- Along a solution of (8.19), scaled complementarity after a step of
length $\theta$ is $(1+\theta(\gamma-1))(S\bullet X)$. The quadratic term
vanishes by orthogonality of the directions. -/
theorem semidefiniteScaledNewtonSystem_step_gap [Nonempty n] {P : SemidefiniteProgram m n}
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef)
    {γ : ℝ} {e : SemidefiniteNewtonDirection m n}
    (he : semidefiniteScaledNewtonSystem P X S γ e) (θ : ℝ) :
    let W := semidefiniteBalancedFactor X S
    matrixInner (W + θ • e.slack) (W + θ • e.primal) =
      (1 + θ * (γ - 1)) * matrixInner S X := by
  let W := semidefiniteBalancedFactor X S
  let g := matrixInner S X
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  obtain ⟨hW, _, htrace⟩ := semidefiniteBalancedFactor_properties hX hS
  change (W * W).trace = g at htrace
  have hWd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hWsym : Wᵀ = W := hW.isHermitian.isSymm.eq
  have hgap : matrixInner W W = g := by rw [matrixInner, hWsym, htrace]
  have hR : e.primal + e.slack = (γ * (g / N)) • W⁻¹ - W :=
    he.2.2.1.trans (semidefiniteNewtonResidual_scaled hX hS γ)
  have hlinear : matrixInner W (e.primal + e.slack) = (γ - 1) * g := by
    rw [hR, matrixInner, hWsym, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul, Matrix.mul_nonsing_inv W hWd, trace_one, htrace]
    change (γ * (g / N)) * N - g = (γ - 1) * g
    rw [mul_assoc, div_mul_cancel₀ _ hN.ne']
    ring
  have hadd : matrixInner W (e.primal + e.slack) =
      matrixInner W e.primal + matrixInner W e.slack := by
    simp only [matrixInner, Matrix.mul_add, trace_add]
  have hquadratic := semidefiniteScaledNewtonSystem_orthogonal he
  change matrixInner (W + θ • e.slack) (W + θ • e.primal) = (1 + θ * (γ - 1)) * g
  calc
    _ = matrixInner W W + θ * matrixInner W (e.primal + e.slack) +
        θ ^ 2 * matrixInner e.slack e.primal := by
      rw [hadd, sdp_matrixInner_comm W e.slack]
      simp only [matrixInner, transpose_add, transpose_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
      ring
    _ = _ := by
      rw [hgap, hlinear, hquadratic, mul_zero, add_zero]
      ring


end Ye
