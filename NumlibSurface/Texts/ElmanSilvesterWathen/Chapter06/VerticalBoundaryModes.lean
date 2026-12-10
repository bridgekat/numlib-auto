/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05

/-!
# Elman, Silvester and Wathen, Chapter 6: The physical sine transform of vertical grid data

This module accompanies Chapter 6 of [elman2014finite]. The horizontal angle of an interior sine
mode.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

/-- The horizontal angle of an interior sine mode. -/
def horizontalSineAngle (n : ℕ) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ)

/-- The normalized sine reconstruction at every horizontal node,
including both endpoints. -/
def verticalModeSynthesis {n : ℕ} (a : Fin n → ℝ) (x : ℕ) : ℝ :=
  ∑ i, Real.sqrt (2 / (n + 1 : ℝ)) * (Real.sin (x * horizontalSineAngle n i) * a i)

private theorem verticalModeSynthesis_apply_node {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    verticalModeSynthesis a (j.val + 1) = (horizontalSineMatrix n *ᵥ a) j := by
  change (∑ i, _) = ∑ i, horizontalSineMatrix n j i * a i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [horizontalSineMatrix, Matrix.sineVec_apply, ← mul_assoc]
  push_cast
  rfl

private theorem verticalModeSynthesis_zero {n : ℕ} (a : Fin n → ℝ) :
    verticalModeSynthesis a 0 = 0 := by simp [verticalModeSynthesis]

private theorem verticalModeSynthesis_last {n : ℕ} (a : Fin n → ℝ) :
    verticalModeSynthesis a (n + 1) = 0 := by
  unfold verticalModeSynthesis
  apply Finset.sum_eq_zero
  intro i _
  have he : (↑(n + 1) : ℝ) * horizontalSineAngle n i = (↑(i.val + 1) : ℝ) * Real.pi := by
    push_cast
    dsimp only [horizontalSineAngle]
    field_simp
  rw [he, Real.sin_nat_mul_pi, zero_mul, mul_zero]

private theorem q1GridRow_const {h : ℝ} (hh : h ≠ 0) (ε δ c : ℝ) (x y : ℕ) :
    q1GridRow h ε δ (fun _ _ => c) x y = 0 := by
  simp_rw [q1GridRow, diffusionConvectionTensorStencil hh, Fin.sum_univ_three]
  norm_num
  ring

private theorem q1GridRow_add_const (h ε δ c : ℝ) (u : ℕ → ℕ → ℝ) (x y : ℕ) :
    q1GridRow h ε δ (fun x y => c + u x y) x y =
      q1GridRow h ε δ (fun _ _ => c) x y + q1GridRow h ε δ u x y := by
  simp only [q1GridRow, mul_add, Finset.sum_add_distrib]

private theorem q1GridRow_synthesis {n : ℕ} {h : ℝ} (hh : h ≠ 0) (ε δ : ℝ)
    (v : Fin n → ℕ → ℝ) {x y : ℕ} (hx : 0 < x) :
    q1GridRow h ε δ (fun x y => verticalModeSynthesis (fun i => v i y) x) x y =
      verticalModeSynthesis (fun i =>
        (q1VerticalMode h ε δ (interiorSineCosine i)).applyRecurrence (v i) (y - 1)) x := by
  let w (i : Fin n) (x y : ℕ) := Real.sin (x * horizontalSineAngle n i) * v i y
  let s := Real.sqrt (2 / (n + 1 : ℝ))
  have he (i : Fin n) := q1GridRow_sineMode hh ε δ (horizontalSineAngle n i) (v i) (y := y) hx
  change q1GridRow h ε δ (fun x y => ∑ i, s * w i x y) x y = _
  have hlin :
      q1GridRow h ε δ (fun x y => ∑ i, s * w i x y) x y =
        ∑ i, s * q1GridRow h ε δ (w i) x y := by
    simp only [q1GridRow]
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ yoff : Fin 3, ∑ i : Fin n, ∑ xoff : Fin 3,
          convectionDiffusionMolecule h ε 0 1 δ xoff yoff *
            (s * w i (x - 1 + xoff) (y - 1 + yoff)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun yoff _ =>
          Finset.sum_congr rfl fun xoff _ => ?_
        ring
  rw [hlin]
  exact Finset.sum_congr rfl fun i _ => congrArg (s * ·) (he i)

/-- The top, common side, and bottom coefficients in (6.80) are the
projections of the respective horizontal boundary values. -/
def verticalModeBoundaryCoefficients {n : ℕ} (top bottom : Fin n → ℝ) (side : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let V := horizontalSineMatrix n
  (Vᵀ *ᵥ top, Vᵀ *ᵥ (fun _ => side), Vᵀ *ᵥ bottom)

set_option maxHeartbeats 5000000 in
-- Both physical boundary columns are included in the separated grid rows.
/-- Equations (6.75)–(6.80). The modal formula reconstructs the
physical grid field with the given side, top and bottom values.
The row-sum source is the common-side sine coefficient in each recurrence. -/
theorem verticalModeBoundaryLoadTransform {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    (ε δ side : ℝ) (top bottom : Fin n → ℝ) (s r : Fin n → ℝ)
    (hs : ∀ i, (q1VerticalMode h ε δ (interiorSineCosine i)).characteristic (s i) = 0)
    (hr : ∀ i, (q1VerticalMode h ε δ (interiorSineCosine i)).characteristic (r i) = 0)
    (hne : ∀ i, s i ^ (n + 1) ≠ r i ^ (n + 1)) :
    let C := verticalModeBoundaryCoefficients top bottom side
    let Y (i : Fin n) (y : ℕ) :=
      let G := verticalModeBoundaryFunctions (s i) (r i) (n + 1)
      C.2.2 i + (C.1 i - C.2.2 i) * G.1 y + (C.2.1 i - C.2.2 i) * G.2 y
    let u (x y : ℕ) := side + verticalModeSynthesis (fun i => Y i y - C.2.1 i) x
    (∀ y, u 0 y = side ∧ u (n + 1) y = side) ∧
    (∀ j : Fin n, u (j.val + 1) 0 = bottom j ∧ u (j.val + 1) (n + 1) = top j) ∧
    (∀ y, (horizontalSineMatrix n)ᵀ *ᵥ (fun j => u (j.val + 1) y) = fun i => Y i y) ∧
    (∀ i m, (q1VerticalMode h ε δ (interiorSineCosine i)).applyRecurrence (Y i) m =
      (q1VerticalMode h ε δ (interiorSineCosine i)).characteristic 1 * C.2.1 i) ∧
    (∀ x y, 0 < x → q1GridRow h ε δ u x y = 0) := by
  intro C Y u
  let V := horizontalSineMatrix n
  have hV : Vᵀ * V = 1 := horizontalSineMatrix_orthogonal n
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hrec (i : Fin n) :=
    lemma_6_14 (q1VerticalMode h ε δ (interiorSineCosine i)) (hs i) (hr i) (hne i)
      (C.2.2 i) (C.2.1 i) (C.1 i)
  have hshift (i : Fin n) :=
    lemma_6_14 (q1VerticalMode h ε δ (interiorSineCosine i)) (hs i) (hr i) (hne i)
      (C.2.2 i - C.2.1 i) 0 (C.1 i - C.2.1 i)
  have hshiftId (i : Fin n) :
      (fun y => Y i y - C.2.1 i) = fun m =>
        (C.2.2 i - C.2.1 i) + ((C.1 i - C.2.1 i) - (C.2.2 i - C.2.1 i)) *
          (verticalModeBoundaryFunctions (s i) (r i) (n + 1)).1 m +
          (0 - (C.2.2 i - C.2.1 i)) * (verticalModeBoundaryFunctions (s i) (r i) (n + 1)).2 m := by
    funext m
    dsimp only [Y]
    ring
  have hnode (y : ℕ) : (fun j : Fin n => u (j.val + 1) y) =
      (fun _ : Fin n => side) + V *ᵥ (fun i => Y i y - C.2.1 i) := by
    funext j
    dsimp only [u, Pi.add_apply]
    rw [verticalModeSynthesis_apply_node]
  have hconstant : V *ᵥ C.2.1 = (fun _ : Fin n => side) := by
    change V *ᵥ (Vᵀ *ᵥ (fun _ => side)) = _
    rw [mulVec_mulVec, hV', one_mulVec]
  have hup (y : ℕ) : (fun j : Fin n => u (j.val + 1) y) = V *ᵥ (fun i => Y i y) := by
    rw [hnode, show (fun i => Y i y - C.2.1 i) = (fun i => Y i y) - C.2.1 from rfl,
      mulVec_sub, hconstant]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    dsimp only [u]
    rw [verticalModeSynthesis_zero, verticalModeSynthesis_last, add_zero]
    exact ⟨rfl, rfl⟩
  · intro j
    have hlo : (fun i => Y i 0) = Vᵀ *ᵥ bottom := funext fun i => (hrec i).1
    have hhi : (fun i => Y i (n + 1)) = Vᵀ *ᵥ top := funext fun i => (hrec i).2.1
    have hf₀ := congrFun (hup 0) j
    have hf₁ := congrFun (hup (n + 1)) j
    rw [hlo, mulVec_mulVec, hV', one_mulVec] at hf₀
    rw [hhi, mulVec_mulVec, hV', one_mulVec] at hf₁
    exact ⟨hf₀, hf₁⟩
  · intro y
    rw [hup, mulVec_mulVec, hV, one_mulVec]
  · intro i m
    have hh := (hrec i).2.2 m
    change (q1VerticalMode h ε δ (interiorSineCosine i)).applyRecurrence (Y i) m = _ at hh
    refine hh.trans ?_
    simp only [VerticalMode.characteristic, one_pow, mul_one]
    ring
  · intro x y hx
    dsimp only [u]
    rw [q1GridRow_add_const, q1GridRow_const hh, zero_add, q1GridRow_synthesis hh ε δ _ hx]
    unfold verticalModeSynthesis
    apply Finset.sum_eq_zero
    intro i _
    have he : (q1VerticalMode h ε δ (interiorSineCosine i)).applyRecurrence
        (fun m => Y i m - C.2.1 i) (y - 1) = 0 := by
      rw [hshiftId]
      simpa only [mul_zero] using (hshift i).2.2 (y - 1)
    simp only [he, mul_zero]

end
end ElmanSilvesterWathen.Chapter06
