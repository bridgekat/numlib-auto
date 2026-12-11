/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.KktAffineSolvability
import Numlib.Optimization.Constrained.LICQSCOC
import Numlib.Optimization.Constrained.DirectionalKKT
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unique solvability of the affine sensitivity model under LICQ and SCOC
-/

open Constrained Matrix Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 900000 in
-- The proof translates the two signed matrix rows to the Euclidean KKT equations.
/-- Under LICQ and SCOC the affine sensitivity VI has a unique solution for
every right-hand side. This is the unique-solvability conclusion of
**Theorem 5.4.12(b)** of [facchinei2003finite] in the LICQ case.
The positive multiplier rows are equalities and the other active rows are
inequalities. -/
theorem theorem_5_4_12_unique_avi_of_licq_scoc
    (A : Finset ι) (a : ι → E) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hell : ell ∈ inequalityMultiplierSet A a f)
    (hind : LinearIndependent ℝ (fun i : A => a i))
    (hscoc : HasStrongCoherentOrientation A a f B) (b : ι → ℝ) (c : E) :
    let S := multiplierSupport ell
    ∃! v : E, IsVariationalInequalitySolution (fun z => c + WithLp.toLp 2 (B ell *ᵥ z.ofLp))
      0 0 {z | (∀ i : S, ⟪z, a i⟫ + b i = 0) ∧ ∀ i : ↥(A \ S), ⟪z, a i⟫ + b i ≤ 0} v := by
  dsimp only
  let S := multiplierSupport ell
  let T := A \ S
  let D : Matrix T (κ ⊕ S) ℝ := Matrix.fromCols (fun i j => a i j) 0
  let H := signedKKTMatrix (J := S) (B ell) a
  let q : κ ⊕ S → ℝ := Sum.elim (fun j => c j) (fun i => -b i)
  let r : T → ℝ := fun i => b i
  have hC : IsUnit H ∧ ∀ J : Finset T,
      0 < ((D * H⁻¹ * Dᵀ).submatrix (Subtype.val : J → T) Subtype.val).det :=
    (isUnit_and_hasPositivePrincipalMinors_iff_licq_scoc A a f B ell hell).mpr ⟨hind, hscoc⟩
  obtain ⟨⟨p, w⟩, hp, hpuniq⟩ := (corollary_5_3_22_b_iff_d H D Dᵀ).mp hC q r
  let x (z : κ ⊕ S → ℝ) : E := WithLp.toLp 2 (fun j => z (Sum.inl j))
  let y (z : κ ⊕ S → ℝ) : S → ℝ := fun i => z (Sum.inr i)
  let F (v : E) : E := c + WithLp.toLp 2 (B ell *ᵥ v.ofLp)
  let K := {z : E | (∀ i : S, ⟪z, a i⟫ + b i = 0) ∧ ∀ i : T, ⟪z, a i⟫ + b i ≤ 0}
  have hsys (z : κ ⊕ S → ℝ) (u : T → ℝ) :
      ((q + H *ᵥ z + Dᵀ *ᵥ u = 0) ∧ ∀ i,
        0 ≤ u i ∧ r i + (D *ᵥ z) i ≤ 0 ∧ u i * (r i + (D *ᵥ z) i) = 0) ↔
      IsDirectionalVIKKTPoint F (fun i : S => a i) (fun i : T => a i)
        (fun i : S => b i) r (x z) (y z) u := by
    have hD (i : T) : (D *ᵥ z) i = ⟪x z, a i⟫ := by
      simp [D, Matrix.fromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x,
        PiLp.inner_apply, mul_comm]
    have hL (i : S) : (q + H *ᵥ z + Dᵀ *ᵥ u) (Sum.inr i) = -(⟪x z, a i⟫ + b i) := by
      suffices h : (∑ k : κ, z (Sum.inl k) * -(a i k)) = ∑ k : κ, -(z (Sum.inl k) * a i k) by
        simp only [signedKKTMatrix, fromBlocks, fromCols, Pi.add_apply, Sum.elim_inr, mulVec,
          dotProduct, of_apply, mul_comm, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_attach,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_comm, zero_add, transpose_apply,
          mul_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, neg_add_rev,
          ← Finset.sum_neg_distrib, add_right_inj, q, H, D, x]
        exact h
      simp only [mul_neg]
    have hR (j : κ) : (q + H *ᵥ z + Dᵀ *ᵥ u) (Sum.inl j) =
        (F (x z) + ∑ i : S, y z i • a i + ∑ i : T, u i • a i) j := by
      simp [q, H, D, signedKKTMatrix, Matrix.fromBlocks, Matrix.fromCols, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, x, y, F, mul_comm, add_assoc]
      rfl
    constructor
    · rintro ⟨he, hi⟩
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · have hz := congrFun he (Sum.inr i)
        rw [hL] at hz
        exact neg_eq_zero.mp hz
      · simpa only [hD, add_comm (r i)] using hi i
      · ext j
        rw [← hR]
        exact congrFun he (Sum.inl j)
    · rintro ⟨he, hi, hstat⟩
      refine ⟨?_, fun i => ?_⟩
      · ext j
        rcases j with j | i
        · rw [hR, hstat]
          rfl
        · rw [hL, he, neg_zero]
          rfl
      · simpa only [hD, add_comm (r i)] using hi i
  have hVI (v : E) := isVariationalInequalitySolution_iff_exists_directionalKKT
    F (fun i : S => a i) (fun i : T => a i) (fun i : S => b i) r v
  change ∃! v : E, IsVariationalInequalitySolution F 0 0 K v
  refine ⟨x p, (hVI _).mpr ⟨y p, w, (hsys _ _).mp hp⟩, ?_⟩
  intro v hv
  obtain ⟨l, u, hKKT⟩ := (hVI v).mp hv
  let z : κ ⊕ S → ℝ := Sum.elim (fun i => v i) l
  have hzx : x z = v := rfl
  have hzy : y z = l := rfl
  have hz := (hsys z u).mpr (by simpa only [hzx, hzy] using hKKT)
  exact hzx.symm.trans (congrArg (fun w : (κ ⊕ S → ℝ) × (T → ℝ) => x w.1) (hpuniq (z, u) hz))

end FacchineiPang.Chapter05
