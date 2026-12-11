/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalBoundaryModes

/-!
# Elman, Silvester and Wathen, Chapter 6: The supercritical constant-top Galerkin solution

This module accompanies Chapter 6 of [elman2014finite]. The coefficient of constant top data is zero
for even textbook indices and positive for odd indices.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter06

private theorem interiorSineCosine_mem_Ioo {n : ℕ} (i : Fin n) :
    interiorSineCosine i ∈ Set.Ioo (-1 : ℝ) 1 := by
  let t := horizontalSineAngle n i
  have ht : 0 < t := Matrix.angle_pos n i
  have hπ : t < Real.pi := Matrix.angle_lt_pi n i
  change -1 < Real.cos t ∧ Real.cos t < 1
  constructor
  · exact Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi ht.le le_rfl hπ
  · exact Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le ht

/-- The coefficient of constant top data is zero for even textbook indices
and positive for odd indices. -/
theorem verticalConstantTopCoefficient_mul_sin {n : ℕ} (i : Fin n) :
    let t := horizontalSineAngle n i
    2 * Real.sin (t / 2) * (((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i) =
      Real.sqrt (2 / (n + 1 : ℝ)) * Real.cos (t / 2) * (1 - (-1 : ℝ) ^ (i.val + 1)) := by
  intro t
  let f (j : ℕ) := Real.cos (((j : ℝ) + 1 / 2) * t)
  have hpair (j : ℕ) :
      2 * Real.sin (t / 2) * Real.sin (((j : ℝ) + 1) * t) = f j - f (j + 1) := by
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_one,
      show ((j : ℝ) + 1 / 2) * t = ((j : ℝ) + 1) * t - t / 2 by ring,
      show (((j : ℝ) + 1) + 1 / 2) * t = ((j : ℝ) + 1) * t + t / 2 by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hsum : 2 * Real.sin (t / 2) *
      (∑ j : Fin n, Real.sin (((j.val : ℝ) + 1) * t)) = f 0 - f n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (((j : ℝ) + 1) * t)),
      Finset.mul_sum]
    simp_rw [hpair]
    exact Finset.sum_range_sub' f n
  have hphase : ((n : ℝ) + 1 / 2) * t = (i.val + 1 : ℕ) * Real.pi - t / 2 := by
    push_cast
    dsimp only [t, horizontalSineAngle]
    field_simp
    ring
  have hf₀ : f 0 = Real.cos (t / 2) := by dsimp only [f]; push_cast; ring_nf
  have hf₁ : f n = (-1 : ℝ) ^ (i.val + 1) * Real.cos (t / 2) := by
    dsimp only [f]
    rw [hphase, Real.cos_nat_mul_pi_sub]
  have hcoef : (((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i) =
      Real.sqrt (2 / (n + 1 : ℝ)) * ∑ j : Fin n, Real.sin (((j.val : ℝ) + 1) * t) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, mul_one, horizontalSineMatrix, Matrix.sineVec_apply]
    rfl
  rw [hcoef, mul_left_comm, hsum, hf₀, hf₁]
  ring

private theorem verticalConstantTopCoefficient_nonneg {n : ℕ} (i : Fin n) :
    0 ≤ ((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i := by
  let t := horizontalSineAngle n i
  have ht : 0 < t := Matrix.angle_pos n i
  have htπ : t < Real.pi := Matrix.angle_lt_pi n i
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 ≤ Real.cos (t / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hp : (-1 : ℝ) ^ (i.val + 1) ≤ 1 := by
    rcases neg_one_pow_eq_or (R := ℝ) (i.val + 1) with h | h <;> simp [h]
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0 : ℝ) < 2) hsin)
  rw [show 2 * Real.sin (t / 2) * (((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i) =
    Real.sqrt (2 / (n + 1 : ℝ)) * Real.cos (t / 2) * (1 - (-1 : ℝ) ^ (i.val + 1)) from
    verticalConstantTopCoefficient_mul_sin i]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcos) (sub_nonneg.mpr hp)

private theorem verticalConstantTopCoefficient_first_pos {n : ℕ} (hn : 0 < n) :
    0 < ((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) (⟨0, hn⟩ : Fin n) := by
  let i : Fin n := ⟨0, hn⟩
  let t := horizontalSineAngle n i
  have ht : 0 < t := Matrix.angle_pos n i
  have htπ : t < Real.pi := Matrix.angle_lt_pi n i
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he := verticalConstantTopCoefficient_mul_sin i
  change 2 * Real.sin (t / 2) * (((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i) =
    Real.sqrt (2 / (n + 1 : ℝ)) * Real.cos (t / 2) * (1 - (-1 : ℝ) ^ (i.val + 1)) at he
  have hsign : 0 < 2 * Real.sin (t / 2) *
      (((horizontalSineMatrix n)ᵀ *ᵥ (fun _ => (1 : ℝ))) i) := by
    rw [he]
    have hi : i.val = 0 := rfl
    rw [hi]
    norm_num
    positivity
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 2) hsin)).mp hsign

set_option maxHeartbeats 5500000 in
-- The modal signs use the physical boundary data and the finite sine reconstruction.
/-- The constant-top solution used in the proof of **Theorem 6.16**
strictly alternates on the first interior vertical line at every
supercritical mesh Péclet number. -/
theorem theorem_6_16_top_pulse {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hsuper : 1 < (1 / (n + 1 : ℝ)) / (2 * ε)) :
    ∃ u : ℕ → ℕ → ℝ, IsQ1VerticalGridSolution (n + 1) ε 0 (q1TopPulse (n + 1)) u ∧
      ∀ m, 0 < m → m ≤ n + 1 → 0 < (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1) * u 1 m := by
  let h := 1 / (n + 1 : ℝ)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hsuper' : 2 * ε < h := by
    simpa only [one_mul] using (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp hsuper
  let A (i : Fin n) := q1VerticalMode h ε 0 (interiorSineCosine i)
  let s (i : Fin n) := (verticalModeRoots (A i)).1
  let r (i : Fin n) := (verticalModeRoots (A i)).2
  have hupper (i : Fin n) : 0 < (A i).upper := by
    have hc := interiorSineCosine_mem_Ioo i
    have hlt := (streamlineDiffusionCriticalBounds (h := h) hε hc.1 hc.2).1
    change 0 < (q1VerticalMode h ε 0 (interiorSineCosine i)).upper
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith only [hc.1])]
    exact mul_pos (by linarith only [hc.1])
      (sub_pos.mpr ((by linarith only [hsuper'] : 0 < h/2 - ε).trans hlt))
  have hdisc (i : Fin n) : 0 < (A i).discriminant :=
    q1VerticalMode_discriminant_pos hh hε le_rfl (interiorSineCosine_mem_Ioo i).1
      (interiorSineCosine_mem_Ioo i).2
  have hroots (i : Fin n) : (A i).characteristic (s i) = 0 ∧ (A i).characteristic (r i) = 0 :=
    verticalModeRoots_spec _ (hupper i).ne' (hdisc i).le
  have hdom (i : Fin n) : r i < 0 ∧ |s i| < |r i| :=
    (A i).root_dominance (hupper i) (q1VerticalMode_diagonal_pos hε le_rfl
      (interiorSineCosine_mem_Ioo i).1 (interiorSineCosine_mem_Ioo i).2) (hdisc i)
  have hne (i : Fin n) : s i ^ (n + 1) ≠ r i ^ (n + 1) := by
    intro he
    have ht := pow_lt_pow_left₀ (hdom i).2 (abs_nonneg _) (Nat.succ_ne_zero n)
    rw [← abs_pow, ← abs_pow, he] at ht
    exact (lt_irrefl _) ht
  let C := verticalModeBoundaryCoefficients (n := n) (fun _ => 1) (fun _ => 0) 0
  let G (i : Fin n) := (verticalModeBoundaryFunctions (s i) (r i) (n + 1)).1
  let u (x m : ℕ) := verticalModeSynthesis (fun i => C.1 i * G i m) x
  have hC₂ : C.2.1 = 0 := by
    change ((horizontalSineMatrix n)ᵀ *ᵥ (0 : Fin n → ℝ)) = 0
    exact mulVec_zero _
  have hC₃ : C.2.2 = 0 := by
    change ((horizontalSineMatrix n)ᵀ *ᵥ (0 : Fin n → ℝ)) = 0
    exact mulVec_zero _
  obtain ⟨hside, hb, _, _, hrow⟩ := verticalModeBoundaryLoadTransform hh.ne' ε 0 0
    (fun _ : Fin n => 1) (fun _ : Fin n => 0) s r (fun i => (hroots i).1)
      (fun i => (hroots i).2) hne
  let u' (x m : ℕ) := 0 + verticalModeSynthesis (fun i =>
      C.2.2 i + (C.1 i - C.2.2 i) * G i m + (C.2.1 i - C.2.2 i) *
        (verticalModeBoundaryFunctions (s i) (r i) (n + 1)).2 m - C.2.1 i) x
  have hu : u' = u := by
    funext x m
    dsimp only [u']
    rw [hC₂, hC₃]
    simp only [Pi.zero_apply, sub_zero, zero_mul, zero_add, add_zero, u]
  change (∀ y, u' 0 y = 0 ∧ u' (n + 1) y = 0) at hside
  change (∀ j : Fin n, u' (j.val + 1) 0 = 0 ∧ u' (j.val + 1) (n + 1) = 1) at hb
  change (∀ x y, 0 < x → q1GridRow h ε 0 u' x y = 0) at hrow
  rw [hu] at hside hb hrow
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hB
    by_cases hx0 : x = 0
    · subst x
      simpa [q1TopPulse] using (hside y).1
    by_cases hxk : x = n + 1
    · subst x
      simpa [q1TopPulse] using (hside y).2
    let j : Fin n := ⟨x - 1, by omega⟩
    have hj : j.val + 1 = x := by dsimp only [j]; omega
    have hxpos : 0 < x := by omega
    have hxlt : x < n + 1 := by omega
    rcases hB with h | h | h | h
    · exact (hx0 h).elim
    · exact (hxk h).elim
    · subst y
      simpa [hj, q1TopPulse, hxpos, hxlt] using (hb j).1
    · subst y
      simpa [hj, q1TopPulse, hxpos, hxlt] using (hb j).2
  · intro x y hx _ _ _
    simpa only [h, Nat.cast_add, Nat.cast_one] using hrow x y hx
  · intro m hm _
    let w := (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1)
    let c₀ := Real.sqrt (2 / (n + 1 : ℝ))
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
    have hals (i : Fin n) : 0 < w * G i m :=
      verticalModeBoundaryFunctions_alternates (hdom i).1 (hdom i).2 hm (Nat.succ_pos n)
    have hsin (i : Fin n) : 0 < Real.sin (horizontalSineAngle n i) :=
      Real.sin_pos_of_pos_of_lt_pi (Matrix.angle_pos n i) (Matrix.angle_lt_pi n i)
    let i₀ : Fin n := ⟨0, hn⟩
    have hf (i : Fin n) : 0 ≤ C.1 i := verticalConstantTopCoefficient_nonneg i
    have hf₀ : 0 < C.1 i₀ := verticalConstantTopCoefficient_first_pos hn
    change 0 < w * u 1 m
    have he : w * u 1 m =
        ∑ i : Fin n, (c₀ * Real.sin (horizontalSineAngle n i) * C.1 i) * (w * G i m) := by
      simp only [u, verticalModeSynthesis, Nat.cast_one, one_mul, Finset.mul_sum, c₀]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (mul_pos hc₀ (hsin i)).le (hf i))
      (hals i).le) ⟨i₀, Finset.mem_univ _, mul_pos (mul_pos (mul_pos hc₀ (hsin i₀)) hf₀) (hals i₀)⟩

end ElmanSilvesterWathen.Chapter06
