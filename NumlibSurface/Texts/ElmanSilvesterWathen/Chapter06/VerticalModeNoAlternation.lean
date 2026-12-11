/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalBoundaryModes

/-!
# Elman, Silvester and Wathen, Chapter 6: Nonnegative modal roots for streamline diffusion

This module accompanies Chapter 6 of [elman2014finite]. The streamline weight of **Theorem 6.18**
removes negative characteristic powers from every transformed component of the physical grid
solution with the boundary values in (6.80).
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter06

/-- The streamline weight of **Theorem 6.18** removes negative
characteristic powers from every transformed component of the
physical grid solution with the boundary values in (6.80). -/
theorem streamlineDiffusion_root_exclusion_eq_transformed_solution {n : ℕ} {h ε δ : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hδ : h / 2 + ε ≤ δ)
    (side : ℝ) (top bottom : Fin n → ℝ) :
    ∃ (u : ℕ → ℕ → ℝ) (s r c a b : Fin n → ℝ),
      (∀ y, u 0 y = side ∧ u (n + 1) y = side) ∧
      (∀ j : Fin n, u (j.val + 1) 0 = bottom j ∧ u (j.val + 1) (n + 1) = top j) ∧
      (∀ x y, 0 < x → q1GridRow h ε δ u x y = 0) ∧
      (∀ i, 0 ≤ s i ∧ s i < r i ∧
        (q1VerticalMode h ε δ (interiorSineCosine i)).characteristic (s i) = 0 ∧
        (q1VerticalMode h ε δ (interiorSineCosine i)).characteristic (r i) = 0) ∧
      (∀ i m, ((horizontalSineMatrix n)ᵀ *ᵥ (fun j => u (j.val + 1) m)) i =
        c i + a i * (s i) ^ m + b i * (r i) ^ m) := by
  let A (i : Fin n) := q1VerticalMode h ε δ (interiorSineCosine i)
  let s (i : Fin n) := (verticalModeRoots (A i)).1
  let r (i : Fin n) := (verticalModeRoots (A i)).2
  have hneg (i : Fin n) : -1 < interiorSineCosine i := by
    rw [interiorSineCosine, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (Matrix.angle_pos n i).le le_rfl
      (Matrix.angle_lt_pi n i)
  have hpos (i : Fin n) : interiorSineCosine i < 1 := by
    calc
      _ < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (Matrix.angle_lt_pi n i).le (Matrix.angle_pos n i)
      _ = 1 := Real.cos_zero
  have hupper (i : Fin n) : (A i).upper < 0 := by
    have hc := (streamlineDiffusionCriticalBounds (h := h) hε (hneg i) (hpos i)).2
    change (q1VerticalMode h ε δ (interiorSineCosine i)).upper < 0
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith only [hneg i])]
    exact mul_neg_of_pos_of_neg (by linarith only [hneg i]) (sub_neg.mpr (hc.trans_le hδ))
  have hdisc (i : Fin n) : 0 < (A i).discriminant :=
    q1VerticalMode_discriminant_pos hh hε (by linarith) (hneg i) (hpos i)
  have hsr (i : Fin n) : (A i).characteristic (s i) = 0 ∧ (A i).characteristic (r i) = 0 :=
    verticalModeRoots_spec _ (hupper i).ne (hdisc i).le
  have hs (i : Fin n) : 0 ≤ s i :=
    theorem_6_18 hh hε hδ (hneg i) (hpos i) _ (hsr i).1
  have hlt (i : Fin n) : s i < r i := by
    dsimp only [s, r, verticalModeRoots]
    have hden : 2 * (A i).upper < 0 := by linarith only [hupper i]
    have h : ((-(A i).diagonal + Real.sqrt (A i).discriminant) -
        (-(A i).diagonal - Real.sqrt (A i).discriminant)) / (2 * (A i).upper) < 0 :=
      div_neg_of_pos_of_neg (by linarith only [Real.sqrt_pos.mpr (hdisc i)]) hden
    rw [sub_div] at h
    exact sub_neg.mp h
  have hne (i : Fin n) : s i ^ (n + 1) ≠ r i ^ (n + 1) :=
    (pow_lt_pow_left₀ (hlt i) (hs i) (Nat.succ_ne_zero n)).ne
  let C := verticalModeBoundaryCoefficients top bottom side
  let Y (i : Fin n) (m : ℕ) :=
    let G := verticalModeBoundaryFunctions (s i) (r i) (n + 1)
    C.2.2 i + (C.1 i - C.2.2 i) * G.1 m + (C.2.1 i - C.2.2 i) * G.2 m
  let u (x y : ℕ) := side + verticalModeSynthesis (fun i => Y i y - C.2.1 i) x
  let K (i : Fin n) :=
    ((C.1 i - C.2.2 i) - (C.2.1 i - C.2.2 i) * (1 - s i ^ (n + 1))) /
      (s i ^ (n + 1) - r i ^ (n + 1))
  obtain ⟨hside, hb, hmodal, _, hrow⟩ := verticalModeBoundaryLoadTransform hh.ne' ε δ side
    top bottom s r (fun i => (hsr i).1) (fun i => (hsr i).2) hne
  refine ⟨u, s, r, C.2.1, (fun i => K i - (C.2.1 i - C.2.2 i)), (fun i => -K i),
    hside, hb, hrow, (fun i => ⟨hs i, hlt i, hsr i⟩), ?_⟩
  intro i m
  rw [show (horizontalSineMatrix n)ᵀ *ᵥ (fun j => u (j.val + 1) m) = fun i => Y i m from hmodal m]
  dsimp only [Y, K, verticalModeBoundaryFunctions, div_eq_mul_inv]
  ring

end ElmanSilvesterWathen.Chapter06
