/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ExtremeMultiplierSupport
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQSCOC
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# The Schur tests at a fixed VI and its KKT pair
-/

open Constrained Set

namespace FacchineiPang.Chapter05

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin k)

/-- The multiplier supported on an independent SCOC block is unique. -/
theorem isSCOCBlock_eq_multiplier {I : Set (Fin k)} {a : Fin k → E} {f : E}
    {J : Finset (Fin k)} {ell μ : M} (h : isSCOCBlock I a f J ell)
    (h' : isSCOCBlock I a f J μ) : μ = ell := by
  have hJ (ν : M) (hν : isSCOCBlock I a f J ν) : ν ∈ inequalityMultiplierSet J a f :=
    ⟨hν.2.2.1.1, hν.2.2.2, hν.2.2.1.2.2⟩
  exact eq_multiplier_of_linearIndependent (hJ _ h) (hJ _ h') h.2.1

/-- **Lemma 5.4.16** of [facchinei2003finite] at the reference VI.
Each Schur determinant is computed on the extra rows of a SCOC block,
using its unique supported multiplier. -/
theorem lemma_5_4_16_at_vi (F : E → E) (g : Fin k → E → ℝ) (x : E) :
    let I := activeSet g x
    let a := fun i => gradient (g i) x
    let B := fixedInequalityLagrangianJacobian F g x
    HasStrongCoherentOrientation I a (F x) B ↔
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ ell ∈ (inequalityMultiplierSet I a (F x)).extremePoints ℝ,
          0 < σ * (signedKKTMatrix (J := multiplierSupport ell) (B ell) a).det) ∧
      ∀ J ell, isSCOCBlock I a (F x) J ell →
        0 < (signedKKTComplement (B ell) a (multiplierSupport ell) J).det :=
  lemma_5_4_16_extreme_multipliers _ _ _ _

/-- **Proposition 5.4.17** of [facchinei2003finite] at a KKT pair.
The support KKT block is nonsingular and its Schur complement on the
degenerate rows is a P-matrix exactly when LICQ and SCOC both hold. -/
theorem proposition_5_4_17_at_kkt_pair {F : E → E} {g : Fin k → E → ℝ} {x : E} {ell : M}
    (hk : IsVIKKTPoint F (fun (_ : Fin 0) (_ : E) => 0) g x 0 (fun i => ell i)) :
    let I := activeSet g x
    let A := Finset.univ.filter (fun i => g i x = 0)
    let a := fun i => gradient (g i) x
    let B := fixedInequalityLagrangianJacobian F g x
    let S := multiplierSupport ell
    let C := signedKKTComplement (B ell) a S A
    (IsUnit (signedKKTMatrix (J := S) (B ell) a) ∧
      ∀ T : Finset ↥(A \ S), 0 < (C.submatrix (Subtype.val : T → ↥(A \ S)) Subtype.val).det) ↔
      IsLICQPoint (fun (_ : Fin 0) (_ : E) => 0) g x ∧
        HasStrongCoherentOrientation I a (F x) B := by
  classical
  dsimp only
  let I := activeSet g x
  let A := Finset.univ.filter (fun i => g i x = 0)
  let a := fun i => gradient (g i) x
  let B := fixedInequalityLagrangianJacobian F g x
  have hA : (A : Set (Fin k)) = I := by ext i; simp [A, I, activeSet]
  have hell : ell ∈ inequalityMultiplierSet A a (F x) := by
    obtain ⟨_, hStation, hNonneg, hComp⟩ := isVIKKTPoint_iff.mp hk
    refine ⟨hNonneg, fun i hi => (mul_eq_zero.mp (hComp i)).resolve_right ?_, ?_⟩
    · intro h
      exact hi (by simpa [A] using h)
    · simpa only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        using hStation
  have h := proposition_5_4_17 A a (F x) B ell hell
  dsimp only at h
  have hLICQ :
      LinearIndependent ℝ (fun i : A => a i) ↔
        IsLICQPoint (fun (_ : Fin 0) (_ : E) => 0) g x := by
    constructor
    · intro hi
      let f : Fin 0 ⊕ I → A :=
        Sum.elim (fun i => i.elim0) fun i => ⟨i.1, by
          change i.1 ∈ (A : Set (Fin k))
          rw [hA]
          exact i.2⟩
      have hf : Function.Injective f := by
        intro i j hij
        rcases i with i | i
        · exact i.elim0
        rcases j with j | j
        · exact j.elim0
        exact congrArg Sum.inr (Subtype.ext (congrArg (fun j : A => j.1) hij))
      refine ⟨hk.mem_feasible, ?_⟩
      have hh := hi.comp f hf
      convert hh using 1
      funext i
      cases i with
      | inl i => exact i.elim0
      | inr i => rfl
    · intro hi
      let f (i : A) : Fin 0 ⊕ I := Sum.inr ⟨i.1, by
        rw [← hA]
        exact i.2⟩
      let val : Fin 0 ⊕ I → Fin k := Sum.elim (fun i => i.elim0) Subtype.val
      have hf : Function.Injective f := fun i j hij => Subtype.ext (congrArg val hij)
      exact hi.2.comp f hf
  change _ ↔ _ ∧ HasStrongCoherentOrientation I a (F x) B
  exact h.trans (and_congr hLICQ (by rw [hA]))

end FacchineiPang.Chapter05
