/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseEncodedPhaseI

/-!
# Ye, Section 9.3.3: Rational output refinement for dense Phase I

The original normalized Farkas multiplier lifts to a feasible point of
a split-variable auxiliary LP. Counted basis recovery there gives a
normalized multiplier whose exact value has an explicitly bounded
rational encoding.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open Classical in
/-- Refine a normalized Farkas witness by basis recovery in its split LP. -/
noncomputable def encodedDenseFarkasRefine (D : EncodedLinearProgram m n) (y : m → ℝ) :
    (m → ℝ) × ℕ :=
  let Q := D.phaseICertificateProgram
  let e := Fintype.equivFin (m ⊕ m ⊕ n)
  let v := List.Vector.ofFn (fun i ↦ D.phaseICertificateLift y (e.symm i))
  let out := densePurifyOptimalBasic Q.toLinearProgram (fun j ↦ v.get (e j))
  (EncodedLinearProgram.phaseICertificateMultiplier out.1.2,
    out.2 + (2 * Fintype.card m * Fintype.card n + 4 * Fintype.card m + Fintype.card n))

/-- Polynomial arithmetic budget for refining a real Farkas witness to
a basic certificate of the split multiplier and slack program. -/
def denseFarkasRefineOperationsBound (M N : ℕ) : ℕ :=
  let K := 2 * M + N + 1
  let T := 24 * K ^ 3
  K * (K * T + (8 * K + 2)) + K * T + (2 * M * N + 4 * M + N)

/-- The actual refined multiplier has polynomial-width rational coordinates.
Its construction charges the split lift and the counted basis recovery. -/
theorem encodedDenseFarkasRefine_correct (D : EncodedLinearProgram m n) {y : m → ℝ}
    (hy : D.toLinearProgram.Aᵀ *ᵥ y ≤ 0) (hb : D.toLinearProgram.b ⬝ᵥ y = 1) :
    let z := (encodedDenseFarkasRefine D y).1
    D.toLinearProgram.Aᵀ *ᵥ z ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ z = 1 ∧
    (encodedDenseFarkasRefine D y).2 ≤ denseFarkasRefineOperationsBound
      (Fintype.card m) (Fintype.card n) ∧
    ∃ a : m → BinaryRational,
      (fun i ↦ (a i).value) = z ∧
      ∀ i, (a i).bitSize ≤ 2 * ((Fintype.card n + 1) ^ 2 +
        ((Fintype.card n + 1) * (2 * Fintype.card m + Fintype.card n) +
          (Fintype.card n + 1) + (2 * Fintype.card m + Fintype.card n)) *
            (D.bitSize + 3) + 1) + 3 := by
  classical
  let Q := D.phaseICertificateProgram
  let v := D.phaseICertificateLift y
  let o := densePurifyOptimalBasic Q.toLinearProgram v
  let K := 2 * Fintype.card m + Fintype.card n + 1
  have hv : v ∈ Q.toLinearProgram.primalFeasible := D.phaseICertificateLift_feasible hy hb
  have hc : Q.toLinearProgram.c = 0 := by
    funext i
    simp only [Q, EncodedLinearProgram.phaseICertificateProgram,
      EncodedLinearProgram.toLinearProgram, BinaryRational.value, Pi.zero_apply]
    change ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 0
    norm_num
  have hopt : v ∈ Q.toLinearProgram.primalOptimal := by
    refine ⟨hv, fun w _ ↦ ?_⟩
    change Q.toLinearProgram.c ⬝ᵥ v ≤ Q.toLinearProgram.c ⬝ᵥ w
    simp only [hc, zero_dotProduct, le_refl]
  obtain ⟨j, hj⟩ : ∃ j, D.toLinearProgram.b j ≠ 0 := by
    by_contra! hzero
    have hz : D.toLinearProgram.b = 0 := funext hzero
    simp [hz] at hb
  obtain ⟨hB, _, _⟩ := densePurifyOptimalBasic_correct Q.toLinearProgram v
    (D.phaseICertificateProgram_surjective hj) hopt
  have hz := D.phaseICertificateProgram_sound hB.2.1
  obtain ⟨a, ha, hwidth⟩ := D.phaseICertificateProgram_encodeBasic hB
  have hresult : encodedDenseFarkasRefine D y =
      (EncodedLinearProgram.phaseICertificateMultiplier o.1.2,
        o.2 + (2 * Fintype.card m * Fintype.card n + 4 * Fintype.card m + Fintype.card n)) := by
    simp [encodedDenseFarkasRefine, o, v, Q]
  rw [hresult]
  refine ⟨hz.1, hz.2, ?_, a, ha, hwidth⟩
  have hmK : Fintype.card (n ⊕ Unit) ≤ K := by simp [K]
  have hnK : Fintype.card (m ⊕ m ⊕ n) ≤ K := by
    simp only [Fintype.card_sum, K]
    omega
  have hcount := densePurifyOptimalBasic_operations_le Q.toLinearProgram v hmK hnK
    (show 1 ≤ K by dsimp [K]; omega)
  apply Nat.add_le_add_right
  refine hcount.trans ?_
  gcongr

variable [DecidableEq m]

/-- Run dense Phase I and refine its infeasibility exit to a multiplier
with a bounded rational representation. -/
noncomputable def encodedDensePhaseIWithRationalCertificate (D : EncodedLinearProgram m n) :
    Option ((n ⊕ Unit → ℝ) ⊕ (m → ℝ)) × ℕ :=
  let out := encodedDensePhaseI D
  match out.1 with
  | some (.inr y) =>
    let z := encodedDenseFarkasRefine D y
    (some (.inr z.1), out.2 + z.2)
  | ans => (ans, out.2)

/-- Phase I with certificate refinement preserves the feasible output and
its operation count. -/
theorem encodedDensePhaseIWithRationalCertificate_of_feasible (D : EncodedLinearProgram m n)
    {v : n ⊕ Unit → ℝ} (hv : (encodedDensePhaseI D).1 = some (Sum.inl v)) :
    encodedDensePhaseIWithRationalCertificate D = encodedDensePhaseI D := by
  unfold encodedDensePhaseIWithRationalCertificate
  dsimp only
  rw [hv]
  exact Prod.ext hv.symm rfl

/-- On infeasible input with no improving ray, the actual refined Phase I
exit is a normalized multiplier with a polynomial-width rational encoding. -/
theorem encodedDensePhaseIWithRationalCertificate_infeasible [Nonempty n]
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hinf : ¬ D.toLinearProgram.primalFeasible.Nonempty)
    (hray : ∀ d, D.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toLinearProgram.c ⬝ᵥ d) :
    ∃ a : m → BinaryRational,
      let z := fun i ↦ (a i).value
      (encodedDensePhaseIWithRationalCertificate D).1 = some (Sum.inr z) ∧
      D.toLinearProgram.Aᵀ *ᵥ z ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ z = 1 ∧
      (encodedDensePhaseIWithRationalCertificate D).2 ≤ D.densePhaseIProbeOperationsBound +
        denseOptimalBasicQueryOperationsBound (Fintype.card m) (Fintype.card n) D.bitSize +
        denseFarkasRefineOperationsBound (Fintype.card m) (Fintype.card n) ∧
      ∀ i, (a i).bitSize ≤ 2 * ((Fintype.card n + 1) ^ 2 +
        ((Fintype.card n + 1) * (2 * Fintype.card m + Fintype.card n) +
          (Fintype.card n + 1) + (2 * Fintype.card m + Fintype.card n)) *
            (D.bitSize + 3) + 1) + 3 := by
  obtain ⟨y, hret, hy, hb, hcount⟩ := encodedDensePhaseI_infeasible D hA hinf hray
  obtain ⟨hz, hzB, hzCount, a, ha, hwidth⟩ := encodedDenseFarkasRefine_correct D hy hb
  have hout : encodedDensePhaseIWithRationalCertificate D =
      (some (Sum.inr (encodedDenseFarkasRefine D y).1),
        (encodedDensePhaseI D).2 + (encodedDenseFarkasRefine D y).2) := by
    unfold encodedDensePhaseIWithRationalCertificate
    dsimp only
    rw [hret]
  refine ⟨a, ha.symm ▸ congrArg Prod.fst hout, ha.symm ▸ hz, ha.symm ▸ hzB, ?_, hwidth⟩
  rw [hout]
  exact Nat.add_le_add hcount hzCount

end Ye
