/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DensePositiveSolve
import NumlibSurface.Texts.Ye.Chapter05.Section02.Formulas

/-!
# Ye, Section 5.2.2: Dense arithmetic for (PP) and (DP) with full row rank

A counted implementation of the projection of Section 5.2.2 of [ye1997interior]. Each test solves
two normal systems by elimination with positive pivots; a singular guessed block $A_P$ is rejected,
and the dual solution is checked against the dual equations. A test costs at most $42n^3$
operations, including failed tests.
-/

open Matrix WithLp
open scoped Matrix

namespace Ye

variable {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def lpProjectionSolveVec
    (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) : Option (Fin m → ℝ) × ℕ :=
  let out := densePositiveSolve 1 m G (fun i _ ↦ r i)
  (out.1.map (fun Y i ↦ Y i 0), out.2)

private theorem lpProjectionSolveVec_eq {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (r : Fin m → ℝ) : (lpProjectionSolveVec G r).1 = some (G⁻¹ *ᵥ r) := by
  let B : Matrix (Fin m) (Fin 1) ℝ := fun i _ ↦ r i
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp
    ((densePositiveSolve_isSome_iff hG.1.isSymm B).mpr hG)
  let y : Fin m → ℝ := fun i ↦ Y i 0
  have hsolve : G *ᵥ y = r := by
    funext i
    exact congrFun (congrFun (densePositiveSolve_correct hY) i) 0
  have he : G⁻¹ *ᵥ r = y := by
    rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ (G.isUnit_iff_isUnit_det.mp hG.isUnit),
      one_mulVec]
  change (densePositiveSolve 1 m G B).1.map _ = _
  rw [hY, he]
  rfl

private def lpDenseProjectionScaledPrimal {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n) : Matrix (Fin m) I ℝ :=
  fun i j ↦ P.A i j * q.x j

private theorem lpDenseProjectionScaledPrimal_eq {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n) :
    lpDenseProjectionScaledPrimal q I = lpColumnBlock P.A I * diagonal (fun j : I ↦ q.x j) := by
  ext i j
  rw [mul_diagonal]
  rfl

/-- Compute the two exact projection displacements by dense positive-pivot elimination.
The scalar charge includes both Gram systems, the matrix-vector products and failed tests. -/
noncomputable def lpDenseOptimalFaceProjection {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n) :
    Option (LPOptimalFaceDisplacement (m := Fin m) I) × ℕ :=
  open Classical in
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := lpDenseProjectionScaledPrimal q I
  let w := fun j : I ↦ q.ys.2 j
  let p := lpProjectionSolveVec (Q * Qᵀ) (C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j))
  let d := lpProjectionSolveVec (B * Bᵀ) (B *ᵥ w)
  let result := p.1.bind fun z ↦ d.1.bind fun y ↦
    if ∀ j, (Bᵀ *ᵥ y) j = w j then some ⟨Qᵀ *ᵥ z, y⟩ else none
  let N := Fintype.card n
  (result, p.2 + d.2 + (4 * m ^ 2 * N + 9 * m * N + N))

/-- On a full-row-rank guessed primal block, the counted test returns precisely the
reference PP/DP projection, including its rejection of inconsistent dual constraints. -/
theorem lpDenseOptimalFaceProjection_eq_of_fullRowRank {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    (hI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    (lpDenseOptimalFaceProjection q I).1 = projectOntoOptimalFace q I := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := lpDenseProjectionScaledPrimal q I
  let X := diagonal (fun j : I ↦ q.x j)
  let W := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹)
  let w := fun j : I ↦ q.ys.2 j
  let r := C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j)
  have hQ : Q = B * X := lpDenseProjectionScaledPrimal_eq q I
  have hQrows : LinearIndependent ℝ Q := by
    rw [hQ]
    have hi : Function.Injective X.vecMulLinear := by
      intro u v he
      funext j
      have hj := congrFun he j
      change (u ᵥ* X) j = (v ᵥ* X) j at hj
      simp only [X, vecMul_diagonal] at hj
      exact mul_right_cancel₀ (q.primalInterior.2 j).ne' hj
    rw [show B * X = X.vecMulLinear ∘ B from funext (mul_apply_eq_vecMul B X)]
    exact hI.map' X.vecMulLinear (LinearMap.ker_eq_bot.mpr hi)
  have hBpd : (B * Bᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posDef_self_mul_conjTranspose_of_linearIndependent hI
  have hQpd : (Q * Qᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posDef_self_mul_conjTranspose_of_linearIndependent hQrows
  let z := (Q * Qᵀ)⁻¹ *ᵥ r
  let y := (B * Bᵀ)⁻¹ *ᵥ (B *ᵥ w)
  let v := Qᵀ *ᵥ z
  have hsolveP : Q *ᵥ v = r := by
    simp only [v, z, mulVec_mulVec, ← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ ((Q * Qᵀ).isUnit_iff_isUnit_det.mp hQpd.isUnit), one_mulVec]
  have hsolveD : (B * Bᵀ) *ᵥ y = B *ᵥ w := mulVec_nonsing_inv_mulVec hBpd.isUnit (B *ᵥ w)
  have hpinv : v = Q.pinv *ᵥ r := by
    rw [pinv_eq_conjTranspose_mul_inv_self_mul_conjTranspose hQrows,
      conjTranspose_eq_transpose_of_trivial]
    simp only [v, z, mulVec_mulVec]
  have hdual {d : LPOptimalFaceDisplacement (m := Fin m) I}
      (hd : IsLPOptimalFaceProjection q I d) : Bᵀ *ᵥ d.multiplier = w := by
    let : DecidableEq (Fin m) := Classical.decEq (Fin m)
    have he := congrArg (fun u : EuclideanSpace ℝ I ↦ u.ofLp) hd.2.feasible
    exact he
  have hf {d : LPOptimalFaceDisplacement (m := Fin m) I}
      (hd : IsLPOptimalFaceProjection q I d) : d = ⟨v, y⟩ := by
    have hprimal : d.primal = v := by
      have he := hd.primal_eq_pinv
      change d.primal = (B * X).pinv *ᵥ r at he
      rwa [← hQ, ← hpinv] at he
    have he := hdual hd
    have hmul : (B * Bᵀ) *ᵥ d.multiplier = (B * Bᵀ) *ᵥ y := by
      rw [hsolveD, ← mulVec_mulVec, he]
    have hd' : d.multiplier = y := by
      have hh := congrArg (fun u ↦ (B * Bᵀ)⁻¹ *ᵥ u) hmul
      simpa only [mulVec_mulVec, nonsing_inv_mul _ ((B * Bᵀ).isUnit_iff_isUnit_det.mp
        hBpd.isUnit), one_mulVec] using hh
    cases d
    simp_all
  have hfeas : (∀ j, (Bᵀ *ᵥ y) j = w j) ↔ ∃ d, IsLPOptimalFaceProjection q I d := by
    constructor
    · intro hy
      let : DecidableEq (Fin m) := Classical.decEq (Fin m)
      obtain ⟨u, hu⟩ := (existsUnique_isLSESolution (A := (1 : Matrix I I ℝ)) (b := 0)
        (B := Q) (d := toLp 2 r) ⟨toLp 2 v, congrArg (toLp 2) hsolveP⟩).1
      obtain ⟨t, ht⟩ := (existsUnique_isLSESolution (A := W * Cᵀ) (b := 0)
        (B := Bᵀ) (d := toLp 2 w) ⟨toLp 2 y, congrArg (toLp 2) (funext hy)⟩).1
      exact ⟨⟨u.ofLp, t.ofLp⟩, by
        change IsLSESolution (1 : Matrix I I ℝ) 0 (B * X) (toLp 2 r) (toLp 2 u.ofLp) ∧
          IsLSESolution (W * Cᵀ) 0 Bᵀ (toLp 2 w) (toLp 2 t.ofLp)
        simpa only [← hQ, WithLp.toLp_ofLp] using And.intro hu ht⟩
    · rintro ⟨d, hd⟩
      have he := hdual hd
      rw [hf hd] at he
      exact congrFun he
  unfold lpDenseOptimalFaceProjection projectOntoOptimalFace
  dsimp only
  rw [lpProjectionSolveVec_eq hQpd, lpProjectionSolveVec_eq hBpd]
  simp only [Option.bind_some]
  split_ifs with h₁ h₂ h₂
  · exact congrArg some (hf (Classical.choose_spec h₂)).symm
  · exact (h₂ (hfeas.mp h₁)).elim
  · exact (h₁ (hfeas.mpr h₂)).elim
  · rfl

/-- A singular guessed primal block is rejected without claiming an exact displacement. -/
theorem lpDenseOptimalFaceProjection_eq_none_of_not_fullRowRank {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    (hI : ¬ LinearIndependent ℝ (lpColumnBlock P.A I)) :
    (lpDenseOptimalFaceProjection q I).1 = none := by
  classical
  let B := lpColumnBlock P.A I
  let G := B * Bᵀ
  let s : Matrix (Fin m) (Fin 1) ℝ := fun i _ ↦ (B *ᵥ (fun j : I ↦ q.ys.2 j)) i
  have hGp : ¬ G.PosDef := by
    intro h
    apply hI
    apply Matrix.vecMul_injective_iff.1
    have hi : Function.Injective G.vecMul := Matrix.vecMul_injective_iff_isUnit.2 h.isUnit
    intro u v huv
    change u ᵥ* B = v ᵥ* B at huv
    apply hi
    change u ᵥ* (B * Bᵀ) = v ᵥ* (B * Bᵀ)
    rw [← vecMul_vecMul, ← vecMul_vecMul, huv]
  have hsym : G.IsSymm := by simp [G, Matrix.IsSymm, transpose_mul]
  have he : (densePositiveSolve 1 m G s).1 = none := by
    cases hd : (densePositiveSolve 1 m G s).1 with
    | none => rfl
    | some Y =>
      have hen : (densePositiveSolve 1 m G s).1.isSome := by simp [hd]
      exact (hGp ((densePositiveSolve_isSome_iff hsym s).mp hen)).elim
  unfold lpDenseOptimalFaceProjection lpProjectionSolveVec
  dsimp only
  rw [he]
  simp

/-- Including failed tests, preparation and both normal solves use at most forty-two
cubic units of scalar dense work, when the row count is at most the column count. -/
theorem lpDenseOptimalFaceProjection_operations_le {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    (hm : m ≤ Fintype.card n) (hn : 1 ≤ Fintype.card n) :
    (lpDenseOptimalFaceProjection q I).2 ≤ 42 * (Fintype.card n) ^ 3 := by
  let N := Fintype.card n
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := lpDenseProjectionScaledPrimal q I
  let w := fun j : I ↦ q.ys.2 j
  let r := C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j)
  have hp := densePositiveSolve_operations_le_cubic hm (by omega : 1 ≤ N + 1) hn
    (Q * Qᵀ) (fun i (_ : Fin 1) ↦ r i)
  have hd := densePositiveSolve_operations_le_cubic hm (by omega : 1 ≤ N + 1) hn
    (B * Bᵀ) (fun i (_ : Fin 1) ↦ (B *ᵥ w) i)
  have h₁ : N ≤ N ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left N hn
  have h₂ : N ^ 2 ≤ N ^ 3 := by
    simpa only [pow_succ _ 2, mul_one] using Nat.mul_le_mul_left (N ^ 2) hn
  have h₃ : m ^ 2 * N ≤ N ^ 3 := by rw [pow_succ _ 2]; gcongr
  have h₄ : m * N ≤ N ^ 2 := by rw [pow_two]; gcongr
  change (densePositiveSolve 1 m (Q * Qᵀ) _).2 + (densePositiveSolve 1 m (B * Bᵀ) _).2 +
    (4 * m ^ 2 * N + 9 * m * N + N) ≤ 42 * N ^ 3
  linarith only [hp, hd, h₁, h₂, h₃, h₄]

end Ye
