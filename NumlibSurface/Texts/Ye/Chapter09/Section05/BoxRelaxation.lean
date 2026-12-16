/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteStrongDuality
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization

/-!
# Ye, Section 9.5.1: A semidefinite relaxation of diagonal quadratic constraints

The relaxation preserves both diagonal constraints and objectives on rank-one
matrices. Both problems attain their minimum and maximum whenever the
quadratic problem is feasible.

## Deviations from the source

* **Proposition 9.29(ii)** (correction). The dual optimum need not be attained, see
  `Ye.quadraticBoxRelaxation_dualAttainment_counterexample`; strict feasibility of the relaxation is
  assumed. See `Ye.proposition_9_29_upperCertificate`.
-/

namespace Ye

open Matrix Set
open scoped BigOperators

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§9.5** of [ye1997interior]. The vectors in the coordinate box whose
squares satisfy the prescribed linear equalities. -/
def quadraticBoxFeasible (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | x ∈ Icc (-1) 1 ∧ A *ᵥ (fun j ↦ x j ^ 2) = b}

/-- **Equation (9.48)** of [ye1997interior]. The positive semidefinite
relaxation with linear equalities and upper bounds on the diagonal. -/
def quadraticBoxRelaxation (A : Matrix m n ℝ) (b : m → ℝ) : Set (Matrix n n ℝ) :=
  {X | X.PosSemidef ∧ X.diag ≤ 1 ∧ A *ᵥ X.diag = b}

/-- **Equation (9.49)** of [ye1997interior]. The dual variables for the
quadratic equalities and diagonal upper bounds. -/
def quadraticBoxDualFeasible [DecidableEq n] (A : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    Set ((m → ℝ) × (n → ℝ)) :=
  {yz | yz.2 ≤ 0 ∧
    (Q - diagonal yz.2 - ∑ i, yz.1 i • diagonal (A i)).PosSemidef}

/-- **Equation (9.49)** of [ye1997interior]. The dual objective
$e^Tz+b^Ty$. -/
def quadraticBoxDualObjective (b : m → ℝ) (yz : (m → ℝ) × (n → ℝ)) : ℝ :=
  (∑ j, yz.2 j) + b ⬝ᵥ yz.1

omit [Fintype m] in
/-- A vector $x$ is feasible for the quadratic problem if and only if $-e \le x \le e$ and
$\sum_j a_{ij} x_j^2 = b_i$ for every $i$. -/
@[simp]
theorem mem_quadraticBoxFeasible {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ quadraticBoxFeasible A b ↔ x ∈ Icc (-1) 1 ∧ A *ᵥ (fun j ↦ x j ^ 2) = b :=
  Iff.rfl

omit [Fintype m] in
/-- A matrix $X$ is feasible for the relaxation (9.48) if and only if $X \succeq 0$,
$d(X) \le e$ and $A\,d(X) = b$. -/
@[simp]
theorem mem_quadraticBoxRelaxation {A : Matrix m n ℝ} {b : m → ℝ} {X : Matrix n n ℝ} :
    X ∈ quadraticBoxRelaxation A b ↔ X.PosSemidef ∧ X.diag ≤ 1 ∧ A *ᵥ X.diag = b :=
  Iff.rfl

omit [Fintype n] in
/-- A pair $(y, z)$ is feasible for the dual (9.49) if and only if $z \le 0$ and
$Q - D(z) - \sum_i y_i A_i \succeq 0$. -/
@[simp]
theorem mem_quadraticBoxDualFeasible [DecidableEq n] {A : Matrix m n ℝ} {Q : Matrix n n ℝ}
    {y : m → ℝ} {z : n → ℝ} :
    (y, z) ∈ quadraticBoxDualFeasible A Q ↔ z ≤ 0 ∧
      (Q - diagonal z - ∑ i, y i • diagonal (A i)).PosSemidef :=
  Iff.rfl

omit [Fintype m] in
/-- **§9.5** of [ye1997interior]. The minimum quadratic objective $q(Q)$
when the box feasible set is nonempty. -/
noncomputable def quadraticBoxValue (A : Matrix m n ℝ) (b : m → ℝ) (Q : Matrix n n ℝ) : ℝ :=
  sInf ((fun x ↦ x ⬝ᵥ (Q *ᵥ x)) '' quadraticBoxFeasible A b)

omit [Fintype m] in
/-- **Equation (9.48)** of [ye1997interior]. The minimum semidefinite
objective $p(Q)$ when the box feasible set is nonempty. -/
noncomputable def quadraticBoxRelaxationValue (A : Matrix m n ℝ) (b : m → ℝ)
    (Q : Matrix n n ℝ) : ℝ :=
  sInf (matrixInner Q '' quadraticBoxRelaxation A b)

omit [Fintype m] in
/-- The intersection of the coordinate box with the closed diagonal
quadratic equalities is compact. -/
theorem isCompact_quadraticBoxFeasible (A : Matrix m n ℝ) (b : m → ℝ) :
    IsCompact (quadraticBoxFeasible A b) := by
  change IsCompact (Icc (-1 : n → ℝ) 1 ∩ {x | A *ᵥ (fun j ↦ x j ^ 2) = b})
  apply isCompact_Icc.inter_right
  have hc : Continuous (fun x : n → ℝ ↦ A *ᵥ (fun j ↦ x j ^ 2)) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : n → ℝ ↦ ∑ j, A i j * x j ^ 2)
    fun_prop
  exact isClosed_eq hc continuous_const

private theorem matrixInner_diagonal_left [DecidableEq n] (a : n → ℝ) (X : Matrix n n ℝ) :
    matrixInner (diagonal a) X = a ⬝ᵥ X.diag := by
  simp [matrixInner, trace, dotProduct, diag]

omit [Fintype m] in
/-- **Equation (9.48)** of [ye1997interior]. The diagonal matrix encoding
one quadratic equality gives the corresponding trace equality. -/
theorem quadraticBox_matrixInner_constraint [DecidableEq n]
    (A : Matrix m n ℝ) (X : Matrix n n ℝ) (i : m) :
    matrixInner (diagonal (A i)) X = (A *ᵥ X.diag) i :=
  matrixInner_diagonal_left _ _

private theorem matrixInner_vecMulVec_self (Q : Matrix n n ℝ) (x : n → ℝ) :
    matrixInner Q (vecMulVec x x) = x ⬝ᵥ (Q *ᵥ x) := by
  rw [matrixInner, ← trace_transpose, transpose_mul, transpose_vecMulVec,
    transpose_transpose, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [Fintype m] in
/-- **Proposition 9.29**, rank-one lift, of [ye1997interior]. The outer
product of a feasible vector is feasible for the relaxation with the same
objective value. -/
theorem quadraticBox_rankOne {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ quadraticBoxFeasible A b) (Q : Matrix n n ℝ) :
    vecMulVec x x ∈ quadraticBoxRelaxation A b ∧
      matrixInner Q (vecMulVec x x) = x ⬝ᵥ (Q *ᵥ x) := by
  refine ⟨⟨?_, ?_, ?_⟩, matrixInner_vecMulVec_self Q x⟩
  · simpa only [star_trivial] using posSemidef_vecMulVec_self_star x
  · intro j
    change x j * x j ≤ 1
    obtain ⟨hl, hu⟩ := hx.1
    have h₁ : -1 ≤ x j := hl j
    have h₂ : x j ≤ 1 := hu j
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1 + x j by linarith)]
  · change A *ᵥ (fun j ↦ x j * x j) = b
    simpa only [pow_two] using hx.2

omit [Fintype m] in
/-- **§9.5** of [ye1997interior]. A feasible diagonal-constrained quadratic
program attains its minimum objective. -/
theorem quadraticBox_exists_min {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (Q : Matrix n n ℝ) :
    ∃ x ∈ quadraticBoxFeasible A b,
      IsMinOn (fun x ↦ x ⬝ᵥ (Q *ᵥ x)) (quadraticBoxFeasible A b) x ∧
        x ⬝ᵥ (Q *ᵥ x) = quadraticBoxValue A b Q := by
  have hcont : Continuous (fun x ↦ x ⬝ᵥ (Q *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_quadraticBoxFeasible A b).exists_isMinOn hfeas
    hcont.continuousOn
  have hleast : IsLeast ((fun t ↦ t ⬝ᵥ (Q *ᵥ t)) '' quadraticBoxFeasible A b)
      (x ⬝ᵥ (Q *ᵥ x)) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin y hy
  exact ⟨x, hx, hmin, hleast.csInf_eq.symm⟩

section StandardForm

variable [DecidableEq n]

private def boxSDPConstraint (A : Matrix m n ℝ) : m ⊕ n → Matrix (n ⊕ n) (n ⊕ n) ℝ
  | Sum.inl i => diagonal (Sum.elim (A i) 0)
  | Sum.inr j => diagonal (Sum.elim (Pi.single j 1) (Pi.single j 1))

private def boxSDP (A : Matrix m n ℝ) (b : m → ℝ) (Q : Matrix n n ℝ) (hQ : Q.IsSymm) :
    SemidefiniteProgram (m ⊕ n) (n ⊕ n) where
  A := boxSDPConstraint A
  b := Sum.elim b 1
  C := fromBlocks Q 0 0 0
  symm_A := by rintro (i | j) <;> exact isSymm_diagonal _
  symm_C := hQ.fromBlocks (by simp) (by simp)

private def boxSDPPrimalLift (X : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks X 0 0 (diagonal (fun j ↦ 1 - X j j))

omit [Fintype m] in
private theorem boxSDP_primalConstraint_left (A : Matrix m n ℝ)
    (W : Matrix (n ⊕ n) (n ⊕ n) ℝ) (i : m) :
    matrixInner (boxSDPConstraint A (Sum.inl i)) W =
      (A *ᵥ (W.submatrix Sum.inl Sum.inl).diag) i := by
  rw [boxSDPConstraint, matrixInner_diagonal_left, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_dotProduct, add_zero]
  rfl

omit [Fintype m] in
private theorem boxSDP_primalConstraint_right (A : Matrix m n ℝ)
    (W : Matrix (n ⊕ n) (n ⊕ n) ℝ) (j : n) :
    matrixInner (boxSDPConstraint A (Sum.inr j)) W = W (Sum.inl j) (Sum.inl j) +
      W (Sum.inr j) (Sum.inr j) := by
  rw [boxSDPConstraint, matrixInner_diagonal_left, dotProduct_block]
  simp [diag, single_dotProduct]

omit [Fintype m] in
private theorem boxSDP_primalObjective (A : Matrix m n ℝ) (b : m → ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (W : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (boxSDP A b Q hQ).primalObjective W = matrixInner Q (W.submatrix Sum.inl Sum.inl) := by
  simp [boxSDP, SemidefiniteProgram.primalObjective, matrixInner, trace, Matrix.mul_apply,
    Fintype.sum_sum_type, submatrix_apply]

omit [Fintype m] in
private theorem boxSDP_primalLift_constraints (A : Matrix m n ℝ) (b : m → ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {X : Matrix n n ℝ} (heq : A *ᵥ X.diag = b) :
    ∀ k, matrixInner ((boxSDP A b Q hQ).A k) (boxSDPPrimalLift X) = (boxSDP A b Q hQ).b k := by
  rintro (i | j)
  · change matrixInner (boxSDPConstraint A (Sum.inl i)) (boxSDPPrimalLift X) = b i
    rw [boxSDP_primalConstraint_left]
    exact congrFun heq i
  · change matrixInner (boxSDPConstraint A (Sum.inr j)) (boxSDPPrimalLift X) = 1
    rw [boxSDP_primalConstraint_right]
    simp [boxSDPPrimalLift]

omit [Fintype n] [DecidableEq n] in
private theorem posSemidef_fromBlocks_diagonal [Finite n] {X Y : Matrix n n ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  let := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hX.1.fromBlocks (by simp) hY.1) fun x ↦ ?_
  simp only [star_trivial, fromBlocks_mulVec, dotProduct_block, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
  exact add_nonneg (by simpa using hX.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (by simpa using hY.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

omit [Fintype m] in
private theorem boxSDP_primalLift_feasible {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {X : Matrix n n ℝ}
    (hX : X ∈ quadraticBoxRelaxation A b) :
    boxSDPPrimalLift X ∈ (boxSDP A b Q hQ).primalFeasible :=
  ⟨posSemidef_fromBlocks_diagonal hX.1 (.diagonal fun j ↦ sub_nonneg.mpr (hX.2.1 j)),
    boxSDP_primalLift_constraints A b hQ hX.2.2⟩

omit [Fintype m] in
private theorem boxSDP_primalLift_interior {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {X : Matrix n n ℝ}
    (hX : X.PosDef) (hdiag : ∀ j, X j j < 1) (heq : A *ᵥ X.diag = b) :
    boxSDPPrimalLift X ∈ (boxSDP A b Q hQ).primalInterior :=
  ⟨hX.fromBlocks_diagonal_real (.diagonal fun j ↦ sub_pos.mpr (hdiag j)),
    boxSDP_primalLift_constraints A b hQ heq⟩

omit [Fintype m] in
private theorem boxSDP_primalProject {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {W : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hW : W ∈ (boxSDP A b Q hQ).primalFeasible) :
    W.submatrix Sum.inl Sum.inl ∈ quadraticBoxRelaxation A b := by
  refine ⟨hW.1.submatrix _, ?_, ?_⟩
  · intro j
    have hu := hW.2 (Sum.inr j)
    change matrixInner (boxSDPConstraint A (Sum.inr j)) W = 1 at hu
    rw [boxSDP_primalConstraint_right] at hu
    change W (Sum.inl j) (Sum.inl j) ≤ 1
    linarith only [hu, hW.1.diag_nonneg (i := Sum.inr j)]
  · funext i
    have he := hW.2 (Sum.inl i)
    change matrixInner (boxSDPConstraint A (Sum.inl i)) W = b i at he
    simpa only [boxSDP_primalConstraint_left] using he

private def boxSDPDualSlack (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (y : m → ℝ) (z : n → ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (Q - diagonal z - ∑ i, y i • diagonal (A i)) 0 0 (diagonal (-z))

private theorem boxSDP_dualSlack_eq (A : Matrix m n ℝ) (b : m → ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (y : m → ℝ) (z : n → ℝ) :
    (∑ k, Sum.elim y z k • (boxSDP A b Q hQ).A k) + boxSDPDualSlack A Q y z =
      (boxSDP A b Q hQ).C := by
  have hsum (j : n) : ∑ k, z k * (Pi.single k (1 : ℝ) : n → ℝ) j = z j := by
    classical
    simp [Pi.single_apply]
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst j
      simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type,
        Matrix.sum_apply, hsum]
      ring
    · simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type,
        Matrix.sum_apply, hij]
  · simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type, Matrix.sum_apply]
  · simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type, Matrix.sum_apply]
  · by_cases hij : i = j
    · subst j
      simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type,
        Matrix.sum_apply, hsum]
    · simp [boxSDP, boxSDPConstraint, boxSDPDualSlack, Fintype.sum_sum_type,
        Matrix.sum_apply, hij]

private theorem boxSDP_dualLift_feasible {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {y : m → ℝ} {z : n → ℝ}
    (hyz : (y, z) ∈ quadraticBoxDualFeasible A Q) :
    (Sum.elim y z, boxSDPDualSlack A Q y z) ∈ (boxSDP A b Q hQ).dualFeasible :=
  ⟨posSemidef_fromBlocks_diagonal hyz.2 (.diagonal fun j ↦ neg_nonneg.mpr (hyz.1 j)),
    boxSDP_dualSlack_eq A b hQ y z⟩

private theorem boxSDP_dualProject {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {ws : ((m ⊕ n) → ℝ) × Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hws : ws ∈ (boxSDP A b Q hQ).dualFeasible) :
    (ws.1 ∘ Sum.inl, ws.1 ∘ Sum.inr) ∈ quadraticBoxDualFeasible A Q := by
  let y := ws.1 ∘ Sum.inl
  let z := ws.1 ∘ Sum.inr
  have hw : Sum.elim y z = ws.1 := by
    funext k
    cases k <;> rfl
  have hS : boxSDPDualSlack A Q y z = ws.2 := by
    have he := boxSDP_dualSlack_eq A b hQ y z
    rw [hw, ← hws.2] at he
    exact add_left_cancel he
  have hpsd : (boxSDPDualSlack A Q y z).PosSemidef := hS.symm ▸ hws.1
  refine ⟨?_, hpsd.submatrix Sum.inl⟩
  change z ≤ 0
  intro j
  simpa [boxSDPDualSlack, z] using hpsd.diag_nonneg (i := Sum.inr j)

private theorem boxSDP_dualObjective (A : Matrix m n ℝ) (b : m → ℝ) {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (ws : ((m ⊕ n) → ℝ) × Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (boxSDP A b Q hQ).dualObjective ws =
      quadraticBoxDualObjective b (ws.1 ∘ Sum.inl, ws.1 ∘ Sum.inr) := by
  simp [boxSDP, SemidefiniteProgram.dualObjective, quadraticBoxDualObjective,
    dotProduct, add_comm]

private theorem boxSDP_dualInterior (A : Matrix m n ℝ) (b : m → ℝ) {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) : (boxSDP A b Q hQ).dualInterior.Nonempty := by
  have hQH : Q.IsHermitian := by
    change Qᴴ = Q
    rwa [conjTranspose_eq_transpose_of_trivial]
  obtain ⟨t, ht, htQ⟩ := (PosDef.one (n := n) (R := ℝ)).exists_pos_smul_add_posDef hQH
  have hQpos : (Q + t⁻¹ • (1 : Matrix n n ℝ)).PosDef := by
    have he : t⁻¹ • (1 + t • Q) = Q + t⁻¹ • (1 : Matrix n n ℝ) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_comm]
    rw [← he]
    exact htQ.smul (inv_pos.mpr ht)
  let z : n → ℝ := fun _ ↦ -t⁻¹
  have hD : diagonal z = -(t⁻¹ • (1 : Matrix n n ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [z, hij]
  refine ⟨(Sum.elim 0 z, boxSDPDualSlack A Q 0 z), ?_,
    boxSDP_dualSlack_eq A b hQ 0 z⟩
  apply PosDef.fromBlocks_diagonal_real
  · simpa [hD, sub_neg_eq_add] using hQpos
  · exact .diagonal fun j ↦ by simpa [z] using inv_pos.mpr ht

private theorem boxSDP_finite_value {A : Matrix m n ℝ} {b : m → ℝ} {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hfeas : (quadraticBoxRelaxation A b).Nonempty) :
    ∃ t : ℝ, (boxSDP A b Q hQ).primalValue = t ∧ (boxSDP A b Q hQ).dualValue = t ∧
      ∃ W ∈ (boxSDP A b Q hQ).primalOptimal, (boxSDP A b Q hQ).primalObjective W = t := by
  let P := boxSDP A b Q hQ
  obtain ⟨X, hX⟩ := hfeas
  have hW := boxSDP_primalLift_feasible hQ hX
  obtain ⟨ys, hys⟩ := boxSDP_dualInterior A b hQ
  have hy : ys ∈ P.dualFeasible := ⟨hys.1.posSemidef, hys.2⟩
  have hbot : (P.dualObjective ys : EReal) ≤ P.dualValue :=
    le_iSup₂ (f := fun u (_ : u ∈ P.dualFeasible) ↦ (P.dualObjective u : EReal)) ys hy
  have htop : P.dualValue ≤ (P.primalObjective (boxSDPPrimalLift X) : EReal) :=
    iSup₂_le fun _ hu ↦ EReal.coe_le_coe_iff.mpr (sdp_weak_duality_theorem_1_18 hW hu)
  have ht : P.dualValue = (P.dualValue.toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) htop)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hbot)).symm
  exact ⟨P.dualValue.toReal, ((sdp_duality_theorem_1_20 P).2.1 _ ⟨ys, hys⟩ ht).1, ht,
    ((sdp_duality_theorem_1_20 P).2.1 _ ⟨ys, hys⟩ ht).2⟩

omit [DecidableEq n] [Fintype m] in
/-- **§9.5.1** of [ye1997interior]. A feasible semidefinite relaxation
attains its minimum objective. -/
theorem quadraticBoxRelaxation_exists_min {A : Matrix m n ℝ} {b : m → ℝ} {Q : Matrix n n ℝ}
    [Finite m] (hQ : Q.IsSymm) (hfeas : (quadraticBoxRelaxation A b).Nonempty) :
    ∃ X ∈ quadraticBoxRelaxation A b,
      IsMinOn (matrixInner Q) (quadraticBoxRelaxation A b) X ∧
        matrixInner Q X = quadraticBoxRelaxationValue A b Q := by
  classical
  let := Fintype.ofFinite m
  obtain ⟨t, _, _, W, hW, _⟩ := boxSDP_finite_value hQ hfeas
  let X := W.submatrix Sum.inl Sum.inl
  have hX := boxSDP_primalProject hQ hW.1
  have hmin : IsMinOn (matrixInner Q) (quadraticBoxRelaxation A b) X := by
    apply isMinOn_iff.mpr
    intro Y hY
    have h := isMinOn_iff.mp hW.2 (boxSDPPrimalLift Y) (boxSDP_primalLift_feasible hQ hY)
    change matrixInner Q X ≤ matrixInner Q Y
    rw [boxSDP_primalObjective, boxSDP_primalObjective] at h
    exact h
  have hleast : IsLeast (matrixInner Q '' quadraticBoxRelaxation A b) (matrixInner Q X) := by
    refine ⟨⟨X, hX, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    exact isMinOn_iff.mp hmin Y hY
  exact ⟨X, hX, hmin, hleast.csInf_eq.symm⟩

omit [Fintype m] in
private theorem boxSDP_primalValue [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hfeas : (quadraticBoxRelaxation A b).Nonempty) :
    (boxSDP A b Q hQ).primalValue = (quadraticBoxRelaxationValue A b Q : EReal) := by
  obtain ⟨X, hX, hmin, hval⟩ := quadraticBoxRelaxation_exists_min hQ hfeas
  rw [← hval]
  refine le_antisymm ?_ (le_iInf₂ fun W hW ↦ ?_)
  · have h := iInf₂_le (f := fun W (_ : W ∈ (boxSDP A b Q hQ).primalFeasible) ↦
        ((boxSDP A b Q hQ).primalObjective W : EReal)) (boxSDPPrimalLift X)
        (boxSDP_primalLift_feasible hQ hX)
    change (boxSDP A b Q hQ).primalValue ≤
      ((boxSDP A b Q hQ).primalObjective (boxSDPPrimalLift X) : EReal) at h
    rw [boxSDP_primalObjective] at h
    exact h
  · rw [boxSDP_primalObjective, EReal.coe_le_coe_iff]
    exact isMinOn_iff.mp hmin _ (boxSDP_primalProject hQ hW)

/-- **§9.5.1** of [ye1997interior]. The dual optimum value in Equation (9.49),
expressed as a supremum, equals the minimum relaxed primal objective. -/
theorem quadraticBoxRelaxation_strongDuality {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (hfeas : (quadraticBoxRelaxation A b).Nonempty) :
    (⨆ yz ∈ quadraticBoxDualFeasible A Q, (quadraticBoxDualObjective b yz : EReal)) =
      (quadraticBoxRelaxationValue A b Q : EReal) := by
  obtain ⟨t, hp, hd, _, _, _⟩ := boxSDP_finite_value hQ hfeas
  rw [← boxSDP_primalValue hQ hfeas, hp, ← hd]
  refine le_antisymm (iSup₂_le fun yz hyz ↦ ?_) (iSup₂_le fun ws hws ↦ ?_)
  · obtain ⟨y, z⟩ := yz
    have h := le_iSup₂
      (f := fun ws (_ : ws ∈ (boxSDP A b Q hQ).dualFeasible) ↦
        ((boxSDP A b Q hQ).dualObjective ws : EReal)) (Sum.elim y z, boxSDPDualSlack A Q y z)
        (boxSDP_dualLift_feasible hQ hyz)
    change ((boxSDP A b Q hQ).dualObjective
      (Sum.elim y z, boxSDPDualSlack A Q y z) : EReal) ≤ (boxSDP A b Q hQ).dualValue at h
    simpa only [boxSDP_dualObjective, Prod.fst, Sum.elim_comp_inl, Sum.elim_comp_inr] using h
  · rw [boxSDP_dualObjective]
    exact le_iSup₂ (f := fun yz (_ : yz ∈ quadraticBoxDualFeasible A Q) ↦
      (quadraticBoxDualObjective b yz : EReal)) _ (boxSDP_dualProject hQ hws)

/-- **§9.5.1** of [ye1997interior]. Strict primal feasibility gives
multipliers attaining the dual objective in Equation (9.49). -/
theorem quadraticBoxRelaxation_exists_dualMultipliers {A : Matrix m n ℝ} {b : m → ℝ}
    {Q X : Matrix n n ℝ} (hQ : Q.IsSymm) (hX : X.PosDef) (hdiag : ∀ j, X j j < 1)
    (heq : A *ᵥ X.diag = b) :
    ∃ y z, (y, z) ∈ quadraticBoxDualFeasible A Q ∧
      quadraticBoxDualObjective b (y, z) = quadraticBoxRelaxationValue A b Q := by
  have hp := boxSDP_primalValue hQ
    ⟨X, hX.posSemidef, fun j ↦ (hdiag j).le, heq⟩
  obtain ⟨ws, hws, hv⟩ := sdp_exists_dualOptimal_of_primalInterior
    ⟨boxSDPPrimalLift X, boxSDP_primalLift_interior hQ hX hdiag heq⟩ hp
  exact ⟨ws.1 ∘ Sum.inl, ws.1 ∘ Sum.inr, boxSDP_dualProject hQ hws.1,
    boxSDP_dualObjective A b hQ ws ▸ hv⟩

end StandardForm

private theorem neg_isMaxOn_of_isMinOn {E : Type*} {s : Set E} {x : E} {f : E → ℝ}
    (h : IsMinOn (fun y ↦ -f y) s x) : IsMaxOn f s x :=
  isMaxOn_iff.mpr fun y hy ↦ neg_le_neg_iff.mp (isMinOn_iff.mp h y hy)

omit [Fintype m] in
/-- **Proposition 9.29(i)–(iii)** of [ye1997interior]. The maxima equal
the negated minima for cost $-Q$, and $p \le q \le \bar q \le \bar p$. -/
theorem proposition_9_29 [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {Q : Matrix n n ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (hQ : Q.IsSymm) :
    (∃ x ∈ quadraticBoxFeasible A b,
      IsMaxOn (fun x ↦ x ⬝ᵥ (Q *ᵥ x)) (quadraticBoxFeasible A b) x ∧
        x ⬝ᵥ (Q *ᵥ x) = -quadraticBoxValue A b (-Q)) ∧
    (∃ X ∈ quadraticBoxRelaxation A b,
      IsMaxOn (matrixInner Q) (quadraticBoxRelaxation A b) X ∧
        matrixInner Q X = -quadraticBoxRelaxationValue A b (-Q)) ∧
    quadraticBoxRelaxationValue A b Q ≤ quadraticBoxValue A b Q ∧
    quadraticBoxValue A b Q ≤ -quadraticBoxValue A b (-Q) ∧
    -quadraticBoxValue A b (-Q) ≤ -quadraticBoxRelaxationValue A b (-Q) := by
  have hr : (quadraticBoxRelaxation A b).Nonempty := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨vecMulVec x x, (quadraticBox_rankOne hx Q).1⟩
  obtain ⟨x, hx, hxmin, hxval⟩ := quadraticBox_exists_min hfeas Q
  obtain ⟨y, hy, hymin, hyval⟩ := quadraticBox_exists_min hfeas (-Q)
  obtain ⟨X, hX, hXmin, hXval⟩ := quadraticBoxRelaxation_exists_min hQ hr
  obtain ⟨Y, hY, hYmin, hYval⟩ := quadraticBoxRelaxation_exists_min hQ.neg hr
  have hnegQ (v : n → ℝ) : v ⬝ᵥ ((-Q) *ᵥ v) = -(v ⬝ᵥ (Q *ᵥ v)) := by
    rw [neg_mulVec, dotProduct_neg]
  have hnegM (V : Matrix n n ℝ) : matrixInner (-Q) V = -matrixInner Q V := by
    simp [matrixInner]
  simp only [hnegQ] at hymin hyval
  simp only [hnegM] at hYval
  have hYm : IsMaxOn (matrixInner Q) (quadraticBoxRelaxation A b) Y := by
    apply neg_isMaxOn_of_isMinOn
    apply isMinOn_iff.mpr
    intro V hV
    simpa only [hnegM] using isMinOn_iff.mp hYmin V hV
  have hym := neg_isMaxOn_of_isMinOn hymin
  refine ⟨⟨y, hy, hym, neg_eq_iff_eq_neg.mp hyval⟩,
    ⟨Y, hY, hYm, neg_eq_iff_eq_neg.mp hYval⟩, ?_, ?_, ?_⟩
  · obtain ⟨hxx, hobj⟩ := quadraticBox_rankOne hx Q
    rw [← hXval, ← hxval, ← hobj]
    exact isMinOn_iff.mp hXmin _ hxx
  · rw [← hxval, ← neg_eq_iff_eq_neg.mp hyval]
    exact isMaxOn_iff.mp hym x hx
  · obtain ⟨hyy, hobj⟩ := quadraticBox_rankOne hy (-Q)
    rw [← hYval, ← hyval, neg_neg, neg_neg]
    rw [hnegM, hnegQ] at hobj
    rw [← neg_inj.mp hobj]
    exact isMaxOn_iff.mp (hYm) _ hyy

/-- **Proposition 9.29(ii)** of [ye1997interior]. Attained dual multipliers for
cost $-Q$ give the upper certificate after sign reversal. -/
theorem proposition_9_29_upperCertificate_of_dualWitness [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q : Matrix n n ℝ} {y : m → ℝ} {z : n → ℝ}
    (hyz : (y, z) ∈ quadraticBoxDualFeasible A (-Q))
    (hval : quadraticBoxDualObjective b (y, z) = quadraticBoxRelaxationValue A b (-Q)) :
    0 ≤ -z ∧
    -quadraticBoxRelaxationValue A b (-Q) = quadraticBoxDualObjective b (-y, -z) ∧
    (diagonal (-z) + ∑ i, (-y) i • diagonal (A i) - Q).PosSemidef := by
  refine ⟨fun j ↦ neg_nonneg.mpr (hyz.1 j), ?_, ?_⟩
  · rw [← hval]
    simp [quadraticBoxDualObjective, dotProduct_neg, Finset.sum_neg_distrib, add_comm]
  · have hs := (mem_quadraticBoxDualFeasible.mp hyz).2
    convert hs using 1
    rw [show diagonal (-z) = -diagonal z from (diagonal_neg z).symm]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel

/-- **Proposition 9.29(ii)** of [ye1997interior]. A strictly feasible primal relaxation gives the
upper certificate.

**Correction.** The source takes optimal dual multipliers of (9.49) for $-Q$, asserting that the
dual has an interior feasible point so that there is no duality gap. The dual optimum need not be
attained: in `Ye.quadraticBoxRelaxation_dualAttainment_counterexample` the quadratic problem is
feasible, the relaxation value is zero, and no dual feasible pair attains it. The declaration
assumes a strictly feasible relaxation matrix, which gives attainment;
`Ye.proposition_9_29_upperCertificate_of_dualWitness` assumes attained multipliers directly. -/
theorem proposition_9_29_upperCertificate [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q X : Matrix n n ℝ} (hQ : Q.IsSymm)
    (hX : X.PosDef) (hdiag : ∀ j, X j j < 1) (heq : A *ᵥ X.diag = b) :
    ∃ (y : m → ℝ) (z : n → ℝ), 0 ≤ z ∧
      -quadraticBoxRelaxationValue A b (-Q) = quadraticBoxDualObjective b (y, z) ∧
      (diagonal z + ∑ i, y i • diagonal (A i) - Q).PosSemidef := by
  obtain ⟨y, z, hyz, hv⟩ := quadraticBoxRelaxation_exists_dualMultipliers hQ.neg hX hdiag heq
  exact ⟨-y, -z, proposition_9_29_upperCertificate_of_dualWitness hyz hv⟩

/-- Counterexample to dual attainment in **§9.5.1** of [ye1997interior], used by
**Proposition 9.29(ii)**. For $A = (1\ 0)$, $b = 0$ and $Q = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$, the quadratic problem is feasible and the relaxation (9.48) has value $0$, but no
feasible pair of the dual (9.49) attains this value. The constraint forces $X_{11} = 0$. -/
theorem quadraticBoxRelaxation_dualAttainment_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      Q.IsSymm ∧ (quadraticBoxFeasible A 0).Nonempty ∧ quadraticBoxRelaxationValue A 0 Q = 0 ∧
        ¬ ∃ y z, (y, z) ∈ quadraticBoxDualFeasible A Q ∧
          quadraticBoxDualObjective 0 (y, z) = quadraticBoxRelaxationValue A 0 Q := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ : Q.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hfeas : (quadraticBoxFeasible A 0).Nonempty := by
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · intro i
      norm_num
    · intro i
      norm_num
    · funext i
      simp [mulVec, dotProduct]
  have hrel : (quadraticBoxRelaxation A 0).Nonempty := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨vecMulVec x x, (quadraticBox_rankOne hx Q).1⟩
  have hval : quadraticBoxRelaxationValue A 0 Q = 0 := by
    obtain ⟨X, hX, _, hval⟩ := quadraticBoxRelaxation_exists_min hQ hrel
    have hdiag : X 0 0 = 0 := by
      have he := congrFun hX.2.2 (0 : Fin 1)
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two, diag] using he
    obtain ⟨h01, h10⟩ := hX.1.apply_eq_zero_of_diag_eq_zero hdiag (1 : Fin 2)
    rw [← hval]
    simp [Q, matrixInner, trace, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  refine ⟨A, Q, hQ, hfeas, hval, ?_⟩
  rintro ⟨y, z, hyz, hv⟩
  obtain ⟨hz, hs⟩ := mem_quadraticBoxDualFeasible.mp hyz
  have hsum : z 0 + z 1 = 0 := by
    simpa [hval, quadraticBoxDualObjective, Fin.sum_univ_two] using hv
  have hz₀ : z 0 ≤ 0 := hz 0
  have hz₁le : z 1 ≤ 0 := hz 1
  have hz₁ : z 1 = 0 := by linarith only [hsum, hz₀, hz₁le]
  let S := Q - diagonal z - ∑ i, y i • diagonal (A i)
  have hSdiag : S 1 1 = 0 := by
    simp [S, A, Q, hz₁]
  have hSoff : S 1 0 = 1 := by
    simp [S, Q]
  have hzero := (hs.apply_eq_zero_of_diag_eq_zero hSdiag (0 : Fin 2)).1
  change S 1 0 = 0 at hzero
  rw [hSoff] at hzero
  exact one_ne_zero hzero

end Ye
