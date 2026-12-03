/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.Antilipschitz
import Numlib.Nonlinear.FixedPoint

/-!
# Perturbations of bi-Lipschitz embeddings

An inverse Lipschitz estimate persists under a smaller Lipschitz perturbation.
Local surjectivity persists on an explicitly smaller output ball by the Banach
fixed-point theorem.
-/

open Set Metric
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F]

/-- A perturbation by a Lipschitz map of sufficiently small modulus preserves the bi-Lipschitz
embedding. If the original image contains the closed ball of radius $δ/L$, the perturbed image
contains the open ball of radius $(1-LL')δ/L$ about the new center. -/
theorem bilipschitz_perturbation {A B : E → F} {U : Set E} {a : E} {δ : ℝ} {K L L' : ℝ≥0}
    (hA : LipschitzOnWith K A U) (hL : 0 < L) (hInv : AntilipschitzWith L (fun x : U ↦ A x))
    (hP : LipschitzOnWith L' (fun x ↦ B x - A x) U) (hsmall : L * L' < 1)
    (hδ : 0 < δ) (hU : closedBall a δ ⊆ U)
    (hImage : closedBall (A a) (δ / (L : ℝ)) ⊆ A '' U) :
    LipschitzOnWith (K + L') B U ∧
      AntilipschitzWith ⟨(L : ℝ) / (1 - (L : ℝ) * (L' : ℝ)),
        div_nonneg L.2 (sub_nonneg.mpr (show (L : ℝ) * (L' : ℝ) < 1 from hsmall).le)⟩
        (fun x : U ↦ B x) ∧
      ball (B a) ((1 - (L : ℝ) * (L' : ℝ)) * δ / (L : ℝ)) ⊆ B '' U := by
  have hL0 : (0 : ℝ) < L := hL
  have hsmallReal : (L : ℝ) * (L' : ℝ) < 1 := hsmall
  have hgap : 0 < 1 - (L : ℝ) * (L' : ℝ) := sub_pos.mpr hsmallReal
  let P (x : E) := B x - A x
  have hB : LipschitzOnWith (K + L') B U := by
    simpa only [P, add_sub_cancel] using hA.add hP
  have hBd (x y : U) : dist (x : E) y ≤
      (L : ℝ) / (1 - (L : ℝ) * (L' : ℝ)) * dist (B x) (B y) := by
    have hi := hInv.le_mul_dist x y
    change dist (x : E) y ≤ (L : ℝ) * dist (A x) (A y) at hi
    have htr : dist (A x) (A y) ≤ dist (B x) (B y) + (L' : ℝ) * dist (x : E) y := by
      have htr' := norm_sub_le (B x - B y) (P x - P y)
      rw [show B x - B y - (P x - P y) = A x - A y by dsimp [P]; abel] at htr'
      have hp := hP.dist_le_mul x x.2 y y.2
      rw [dist_eq_norm (A x), dist_eq_norm (B x)]
      rw [dist_eq_norm (B x - A x)] at hp
      exact htr'.trans (add_le_add_right hp _)
    have hh := hi.trans (mul_le_mul_of_nonneg_left htr L.2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
    linarith
  refine ⟨hB, AntilipschitzWith.of_le_mul_dist hBd, fun b hb ↦ ?_⟩
  let C := closedBall a δ
  let T (x : E) := Function.invFunOn A U (b - P x)
  have haC : a ∈ C := mem_closedBall_self hδ.le
  have hclose (x : E) (hx : x ∈ C) : b - P x ∈ closedBall (A a) (δ / (L : ℝ)) := by
    have hd := (mem_closedBall.mp hx : dist x a ≤ δ)
    have hp : dist (P x) (P a) ≤ (L' : ℝ) * δ :=
      (hP.dist_le_mul x (hU hx) a (hU haC)).trans (mul_le_mul_of_nonneg_left hd L'.2)
    have hb' := (mem_ball.mp hb).le
    rw [mem_closedBall, dist_eq_norm,
      show b - P x - A a = (b - B a) - (P x - P a) by dsimp [P]; abel]
    rw [dist_eq_norm] at hp hb'
    calc
      _ ≤ ‖b - B a‖ + ‖P x - P a‖ := norm_sub_le _ _
      _ ≤ (1 - (L : ℝ) * (L' : ℝ)) * δ / (L : ℝ) + (L' : ℝ) * δ :=
        add_le_add hb' hp
      _ = δ / (L : ℝ) := by field_simp; ring
  have hinv (x : E) (hx : x ∈ C) : T x ∈ U ∧ A (T x) = b - P x := by
    obtain ⟨z, hz, hAz⟩ := hImage (hclose x hx)
    exact ⟨Function.invFunOn_mem ⟨z, hz, hAz⟩, Function.invFunOn_eq ⟨z, hz, hAz⟩⟩
  have hmaps : MapsTo T C C := by
    intro x hx
    have hdist := hInv.le_mul_dist ⟨T x, (hinv x hx).1⟩ ⟨a, hU haC⟩
    change dist (T x) a ≤ (L : ℝ) * dist (A (T x)) (A a) at hdist
    rw [(hinv x hx).2] at hdist
    exact mem_closedBall.mpr (hdist.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall.mp (hclose x hx)) L.2).trans_eq (mul_div_cancel₀ _ hL0.ne')))
  have hcontr (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) :
      dist (T x) (T y) ≤ ((L : ℝ) * (L' : ℝ)) * dist x y := by
    have hh := hInv.le_mul_dist ⟨T x, (hinv x hx).1⟩ ⟨T y, (hinv y hy).1⟩
    change dist (T x) (T y) ≤ (L : ℝ) * dist (A (T x)) (A (T y)) at hh
    rw [(hinv x hx).2, (hinv y hy).2,
      dist_eq_norm (b - P x) (b - P y),
      show b - P x - (b - P y) = P y - P x by abel, ← dist_eq_norm, dist_comm (P y)] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (hP.dist_le_mul x (hU hx) y (hU hy)) L.2)
  obtain ⟨x, ⟨hx, hTx⟩, _⟩ := exists_unique_fixedPoint_of_mapsTo isClosed_closedBall
    ⟨a, haC⟩ hmaps (mul_nonneg L.2 L'.2) hsmallReal hcontr
  refine ⟨x, hU hx, ?_⟩
  have hx' := (hinv x hx).2
  rw [hTx] at hx'
  dsimp [P] at hx'
  calc
    B x = A x + (B x - A x) := by abel
    _ = (b - (B x - A x)) + (B x - A x) := congrArg (· + (B x - A x)) hx'
    _ = b := by abel
