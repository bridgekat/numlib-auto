/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Numlib.Analysis.Convex.Extremum.ConicProgram
import Numlib.Analysis.Matrix.PositiveCone
import Numlib.Analysis.Matrix.PositiveConeInterior
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteOptimality

/-!
# Ye, Section 1.3.8: Semidefinite strong duality

Strict primal feasibility with finite value yields a dual optimum. Strict
dual feasibility with finite value yields a primal optimum. The two results
use equality-constrained conic Slater duality and trace self-duality.
This is §1.3.8 of [ye1997interior].
-/

open Matrix Set
open scoped Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private def matrixPairing (A : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ :=
  (traceLinearMap n ℝ ℝ).comp (mulLeftLinearMap n ℝ Aᵀ)

private theorem matrixPairing_apply (A X : Matrix n n ℝ) :
    matrixPairing A X = matrixInner A X :=
  rfl

private theorem matrixInner_comm (A X : Matrix n n ℝ) : matrixInner A X = matrixInner X A := by
  unfold matrixInner
  rw [← trace_transpose (Aᵀ * X), transpose_mul, transpose_transpose]

private def primalConstraintMap (P : SemidefiniteProgram m n) :
    Matrix n n ℝ →ₗ[ℝ] (m → ℝ) :=
  LinearMap.pi fun i ↦ matrixPairing (P.A i)

omit [Fintype m] in
private theorem primalConstraintMap_apply (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (i : m) : primalConstraintMap P X i = matrixInner (P.A i) X :=
  rfl

private theorem matrixInner_sum_smul_left (y : m → ℝ) (A : m → Matrix n n ℝ)
    (X : Matrix n n ℝ) :
    matrixInner (∑ i, y i • A i) X = ∑ i, y i * matrixInner (A i) X := by
  unfold matrixInner
  simp only [transpose_sum, transpose_smul, Matrix.sum_mul, trace_sum, Matrix.smul_mul,
    trace_smul, smul_eq_mul]

/-- **Theorem 1.20** of [ye1997interior], the strict primal feasibility direction.
If the primal problem is strictly feasible and has a finite infimum, the dual
problem attains that value. -/
theorem sdp_exists_dualOptimal_of_primalInterior {P : SemidefiniteProgram m n} {p : ℝ}
    (hstrict : P.primalInterior.Nonempty) (hp : P.primalValue = (p : EReal)) :
    ∃ ys ∈ P.dualOptimal, P.dualObjective ys = p := by
  let K := posSemidefCone n
  let A := primalConstraintMap P
  let c := matrixPairing P.C
  have hcon (X : Matrix n n ℝ) : A X = P.b ↔ ∀ i, matrixInner (P.A i) X = P.b i := by
    exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  have heq : {X | X ∈ K ∧ A X = P.b} = P.primalFeasible := by
    ext X
    exact and_congr_right fun _ ↦ hcon X
  have hp' : (⨅ X ∈ {X | X ∈ K ∧ A X = P.b}, (c X : EReal)) = p := by
    rw [heq]
    exact hp
  obtain ⟨X₀, hX₀⟩ := hstrict
  have hri : X₀ ∈ intrinsicInterior ℝ (K : Set (Matrix n n ℝ)) :=
    (show X₀.PosDef from hX₀.1).mem_intrinsicInterior_posSemidef
  obtain ⟨y, hy, hv⟩ := K.exists_dual_of_eq_of_mem_intrinsicInterior A c P.b p
    ⟨X₀, hri, (hcon X₀).mpr hX₀.2⟩ hp'
  let S := P.C - ∑ i, y i • P.A i
  have hsSum : (∑ i, y i • P.A i).IsSymm := by
    change (∑ i, y i • P.A i)ᵀ = ∑ i, y i • P.A i
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (P.symm_A i).eq]
  have hSsym : S.IsSymm := P.symm_C.sub hsSum
  have hSherm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSsym
  have hS : S.PosSemidef := hSherm.posSemidef_iff_trace_mul_nonneg.mpr fun Z hz ↦ by
    have hEq : trace (S * Z) = c Z - ∑ i, y i * A Z i := by
      change trace (S * Z) = matrixInner P.C Z - ∑ i, y i * matrixInner (P.A i) Z
      rw [← matrixInner_sum_smul_left]
      unfold matrixInner
      simp only [S, P.symm_C.eq, hsSum.eq, Matrix.sub_mul, trace_sub]
    rw [hEq]
    exact hy Z hz
  have hyS : (y, S) ∈ P.dualFeasible := by
    refine ⟨hS, ?_⟩
    change (∑ i, y i • P.A i) + S = P.C
    dsimp only [S]
    abel
  have hobj : P.dualObjective (y, S) = p := by
    change P.b ⬝ᵥ y = p
    rw [dotProduct_comm, dotProduct]
    exact hv
  refine ⟨(y, S), ⟨hyS, isMaxOn_iff.mpr fun zs hz ↦ ?_⟩, hobj⟩
  rw [hobj]
  have hzval : (P.dualObjective zs : EReal) ≤ P.primalValue :=
    le_iInf₂ fun X hX ↦ EReal.coe_le_coe_iff.mpr (sdp_weak_duality_theorem_1_18 hX hz)
  exact EReal.coe_le_coe_iff.mp (hp ▸ hzval)

private def dualConstraintCombination (P : SemidefiniteProgram m n) :
    (m → ℝ) →ₗ[ℝ] Matrix n n ℝ :=
  ∑ i, (LinearMap.proj i).smulRight (P.A i)

omit [Fintype n] in
private theorem dualConstraintCombination_apply (P : SemidefiniteProgram m n)
    (y : m → ℝ) : dualConstraintCombination P y = ∑ i, y i • P.A i := by
  simp only [dualConstraintCombination, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

omit [Fintype n] in
private theorem combination_isSymm (P : SemidefiniteProgram m n) (y : m → ℝ) :
    (dualConstraintCombination P y).IsSymm := by
  change (dualConstraintCombination P y)ᵀ = dualConstraintCombination P y
  rw [dualConstraintCombination_apply, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (P.symm_A i).eq]

private theorem matrixInner_transpose_left_of_isSymm (A X : Matrix n n ℝ)
    (hX : X.IsSymm) : matrixInner Aᵀ X = matrixInner A X := by
  unfold matrixInner
  rw [transpose_transpose, ← trace_transpose (A * X), transpose_mul, hX.eq, trace_mul_comm]

private theorem matrixInner_symmetrize_left (R X : Matrix n n ℝ)
    (hX : X.IsSymm) :
    matrixInner ((1 / 2 : ℝ) • (R + Rᵀ)) X = matrixInner R X := by
  rw [matrixInner_comm ((1 / 2 : ℝ) • (R + Rᵀ)) X, ← matrixPairing_apply,
    map_smul, map_add, matrixPairing_apply, matrixPairing_apply,
    matrixInner_comm X R, matrixInner_comm X Rᵀ, matrixInner_transpose_left_of_isSymm _ _ hX,
    smul_eq_mul]
  ring

/-- **Theorem 1.20** of [ye1997interior], the strict dual feasibility direction.
If the dual problem is strictly feasible and has a finite supremum, the primal
problem attains that value. -/
theorem sdp_exists_primalOptimal_of_dualInterior {P : SemidefiniteProgram m n} {p : ℝ}
    (hstrict : P.dualInterior.Nonempty) (hp : P.dualValue = (p : EReal)) :
    ∃ X ∈ P.primalOptimal, P.primalObjective X = p := by
  classical
  let E := (m → ℝ) × Matrix n n ℝ
  let K : PointedCone ℝ E := (⊤ : PointedCone ℝ (m → ℝ)).prod (posSemidefCone n)
  let T := dualConstraintCombination P
  let c : E →ₗ[ℝ] ℝ :=
    -((dotProductEquiv ℝ m P.b).comp (LinearMap.fst ℝ (m → ℝ) (Matrix n n ℝ)))
  let B : n × n → ℝ := fun ij ↦ P.C ij.1 ij.2
  let A : E →ₗ[ℝ] (n × n → ℝ) := LinearMap.pi fun ij ↦
    (LinearMap.proj ij.2).comp ((LinearMap.proj ij.1).comp
      (T.comp (LinearMap.fst ℝ (m → ℝ) (Matrix n n ℝ)) +
        LinearMap.snd ℝ (m → ℝ) (Matrix n n ℝ)))
  have hK (ys : E) : ys ∈ K ↔ ys.2.PosSemidef := by
    change (ys.1 ∈ (⊤ : PointedCone ℝ (m → ℝ)) ∧ ys.2 ∈ posSemidefCone n) ↔ _
    simp
  have hAc (ys : E) (ij : n × n) : A ys ij = (T ys.1 + ys.2) ij.1 ij.2 := rfl
  have hc (ys : E) : c ys = -P.dualObjective ys := rfl
  have hfeas : {ys | ys ∈ K ∧ A ys = B} = P.dualFeasible := by
    ext ys
    constructor
    · rintro ⟨hys, heq⟩
      refine ⟨(hK ys).mp hys, ?_⟩
      ext i j
      have he := congrFun heq (i, j)
      rw [hAc, show T ys.1 = ∑ k, ys.1 k • P.A k from dualConstraintCombination_apply P ys.1] at he
      exact he
    · intro hys
      refine ⟨(hK ys).mpr hys.1, ?_⟩
      funext ij
      rw [hAc, show T ys.1 = ∑ k, ys.1 k • P.A k from dualConstraintCombination_apply P ys.1,
        hys.2]
  have hp' : (⨅ ys ∈ {ys | ys ∈ K ∧ A ys = B}, (c ys : EReal)) = ((-p : ℝ) : EReal) := by
    rw [hfeas, EReal.coe_neg, ← hp, SemidefiniteProgram.dualValue]
    simp only [hc, EReal.coe_neg, EReal.neg_iSup]
    rfl
  obtain ⟨ys₀, hys₀⟩ := hstrict
  have hri : ys₀ ∈ intrinsicInterior ℝ (K : Set E) := by
    change ys₀ ∈ intrinsicInterior ℝ (univ ×ˢ {S : Matrix n n ℝ | S.PosSemidef})
    rw [intrinsicInterior_prod_eq]
    exact ⟨interior_subset_intrinsicInterior (by simp),
      (show ys₀.2.PosDef from hys₀.1).mem_intrinsicInterior_posSemidef⟩
  have hmem : ys₀ ∈ {ys | ys ∈ K ∧ A ys = B} := by
    rw [hfeas]
    exact ⟨hys₀.1.posSemidef, hys₀.2⟩
  have hEq : A ys₀ = B := hmem.2
  obtain ⟨ρ, hres, hv⟩ := K.exists_dual_of_eq_of_mem_intrinsicInterior A c B (-p)
    ⟨ys₀, hri, hEq⟩ hp'
  let R : Matrix n n ℝ := Matrix.of fun i j ↦ ρ (i, j)
  let X : Matrix n n ℝ := -((1 / 2 : ℝ) • (R + Rᵀ))
  have hXsym : X.IsSymm := by
    change Xᵀ = X
    simp [X, transpose_add, add_comm]
  have hform (S : Matrix n n ℝ) :
      (∑ ij : n × n, ρ ij * S ij.1 ij.2) = matrixInner R S := by
    simp only [matrixInner, trace, Fintype.sum_prod_type, R]
    exact Finset.sum_comm
  have hXpair (S : Matrix n n ℝ) (hS : S.IsSymm) : matrixInner X S = -matrixInner R S := by
    rw [matrixInner_comm X S, ← matrixPairing_apply]
    change matrixPairing S (-((1 / 2 : ℝ) • (R + Rᵀ))) = _
    rw [map_neg, matrixPairing_apply, matrixInner_comm S, matrixInner_symmetrize_left _ _ hS]
  have hbound (y : m → ℝ) (S : Matrix n n ℝ) (hS : S.PosSemidef) :
      0 ≤ -(P.b ⬝ᵥ y) + matrixInner X (T y + S) := by
    have hyS : ((y, S) : E) ∈ K := (hK (y, S)).mpr hS
    have he := hres (y, S) hyS
    have hsym : (T y + S).IsSymm := (combination_isSymm P y).add hS.isHermitian.isSymm
    simp only [hc, hAc, hform, SemidefiniteProgram.dualObjective] at he
    rw [hXpair _ hsym]
    simpa only [sub_eq_add_neg] using he
  have hXherm : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hXsym
  have hXp : X.PosSemidef := hXherm.posSemidef_iff_trace_mul_nonneg.mpr fun S hS ↦ by
    have h := hbound 0 S hS
    simpa only [dotProduct_zero, neg_zero, map_zero, zero_add, matrixInner, hXsym.eq] using h
  have himage (y : m → ℝ) : matrixInner X (T y) = P.b ⬝ᵥ y := by
    have hpos := hbound y 0 PosSemidef.zero
    have hneg := hbound (-y) 0 PosSemidef.zero
    simp only [add_zero, dotProduct_neg, map_neg, neg_neg] at hpos hneg
    rw [← matrixPairing_apply, map_neg, matrixPairing_apply] at hneg
    linarith only [hpos, hneg]
  have hXfeas : X ∈ P.primalFeasible := by
    refine ⟨hXp, fun i ↦ ?_⟩
    let y : m → ℝ := Pi.single i 1
    have hTi : T y = P.A i := by
      change dualConstraintCombination P y = _
      rw [dualConstraintCombination_apply]
      simp [y]
    have h := himage y
    rw [hTi, ← matrixInner_comm (P.A i) X] at h
    simpa [y] using h
  have hobj : P.primalObjective X = p := by
    change (∑ ij : n × n, ρ ij * P.C ij.1 ij.2) = -p at hv
    rw [hform] at hv
    rw [SemidefiniteProgram.primalObjective, matrixInner_comm P.C X, hXpair _ P.symm_C, hv, neg_neg]
  refine ⟨X, ⟨hXfeas, isMinOn_iff.mpr fun Z hZ ↦ ?_⟩, hobj⟩
  rw [hobj]
  have hZval : P.dualValue ≤ (P.primalObjective Z : EReal) :=
    iSup₂_le fun ys hys ↦ EReal.coe_le_coe_iff.mpr (sdp_weak_duality_theorem_1_18 hZ hys)
  exact EReal.coe_le_coe_iff.mp (hp ▸ hZval)

/-- **Corollary 1.19** of [ye1997interior]. Under strict primal and dual
feasibility, a primal optimum is exactly a feasible matrix with a feasible
dual witness whose slack is complementary to it. -/
theorem sdp_strong_duality_corollary_1_19 {P : SemidefiniteProgram m n}
    (hP : P.primalInterior.Nonempty) (_hD : P.dualInterior.Nonempty) {X : Matrix n n ℝ} :
    X ∈ P.primalOptimal ↔ X ∈ P.primalFeasible ∧
      ∃ ys ∈ P.dualFeasible, X * ys.2 = 0 := by
  constructor
  · rintro ⟨hX, hopt⟩
    have hval : P.primalValue = (P.primalObjective X : EReal) := by
      refine le_antisymm (iInf₂_le X hX) (le_iInf₂ fun Y hY ↦ ?_)
      exact EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp hopt Y hY)
    obtain ⟨ys, hys, he⟩ := sdp_exists_dualOptimal_of_primalInterior hP hval
    exact ⟨hX, ys, hys.1, (SemidefiniteProgram.objective_eq_iff_mul_eq_zero hX hys.1).mp he.symm⟩
  · rintro ⟨hX, ys, hys, hcomp⟩
    exact (SemidefiniteProgram.optimal_of_mul_eq_zero hX hys hcomp).1

/-- **Theorem 1.20** of [ye1997interior]. One-sided strict feasibility and
a finite optimal value give the same value and an optimizer on the opposite
side. An unbounded objective on either side forces the other side infeasible. -/
theorem sdp_duality_theorem_1_20 (P : SemidefiniteProgram m n) :
    (∀ p : ℝ, P.primalInterior.Nonempty → P.primalValue = (p : EReal) →
      P.dualValue = (p : EReal) ∧ ∃ ys ∈ P.dualOptimal, P.dualObjective ys = p) ∧
    (∀ p : ℝ, P.dualInterior.Nonempty → P.dualValue = (p : EReal) →
      P.primalValue = (p : EReal) ∧ ∃ X ∈ P.primalOptimal, P.primalObjective X = p) ∧
    (P.primalValue = ⊥ → P.dualFeasible = ∅) ∧
    (P.dualValue = ⊤ → P.primalFeasible = ∅) := by
  refine ⟨?_, ?_, SemidefiniteProgram.dualFeasible_eq_empty_of_primalValue_eq_bot,
    SemidefiniteProgram.primalFeasible_eq_empty_of_dualValue_eq_top⟩
  · intro p hs hp
    obtain ⟨ys, hys, he⟩ := sdp_exists_dualOptimal_of_primalInterior hs hp
    refine ⟨?_, ys, hys, he⟩
    rw [← he, SemidefiniteProgram.dualValue]
    refine le_antisymm (iSup₂_le fun zs hz ↦ ?_) ?_
    · exact EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hys.2 zs hz)
    · exact le_iSup₂ (f := fun zs (_ : zs ∈ P.dualFeasible) ↦ (P.dualObjective zs : EReal))
        ys hys.1
  · intro p hs hp
    obtain ⟨X, hX, he⟩ := sdp_exists_primalOptimal_of_dualInterior hs hp
    refine ⟨?_, X, hX, he⟩
    rw [← he, SemidefiniteProgram.primalValue]
    refine le_antisymm (iInf₂_le X hX.1) (le_iInf₂ fun Y hY ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp hX.2 Y hY)

end Ye
