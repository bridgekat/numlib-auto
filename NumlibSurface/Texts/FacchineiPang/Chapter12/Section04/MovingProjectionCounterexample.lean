/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ModifiedSearch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A moving projection counterexample to Theorem 12.4.13(c)

The backward operator is the orthogonal projection onto the third
coordinate axis and the forward operator is zero. All projected
corrections are onto lines through the origin. The horizontal directions
of those lines oscillate with square-summable changes of angle, so the
radii stay bounded away from zero.
-/

open ConvexAnalysis Filter LineSearch Set Topology
open scoped InnerProductSpace

namespace FacchineiPang.Chapter12

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private noncomputable def height (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 1))

private noncomputable def angleAmplitude : ℝ := Real.log 2 / (8 * Real.pi)

private noncomputable def angle (n : ℕ) : ℝ :=
  angleAmplitude * Real.cos (Real.pi / Real.log 2 * Real.log ((n : ℝ) + 1))

private theorem height_pos (n : ℕ) : 0 < height n := by unfold height; positivity

private theorem angleAmplitude_pos : 0 < angleAmplitude := by
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

private theorem angleAmplitude_lt_pi : angleAmplitude < Real.pi := by
  unfold angleAmplitude
  apply (div_lt_iff₀ (by positivity)).mpr
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith [Real.two_le_pi, sq_nonneg (Real.pi - 2)]

private theorem angle_at_power (n : ℕ) :
    angle (2 ^ n - 1) = angleAmplitude * (-1) ^ n := by
  have hpow : 0 < (2 : ℕ) ^ n := by positivity
  have hcast : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
    rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ n)]
    push_cast
    ring
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [angle, hcast, Real.log_pow,
    show Real.pi / Real.log 2 * ((n : ℝ) * Real.log 2) = n * Real.pi by
      field_simp, Real.cos_nat_mul_pi]

private theorem angle_step (n : ℕ) : |angle (n + 1) - angle n| ≤ height n := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    rw [← Real.log_div (by positivity : a + 1 ≠ 0) ha.ne']
    convert Real.log_le_sub_one_of_pos (by positivity : 0 < (a + 1) / a) using 1
    field_simp
    ring
  have hn : 0 ≤ Real.log (a + 1) - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha (by linarith))
  calc
    |angle (n + 1) - angle n| =
        angleAmplitude * |Real.cos (Real.pi / Real.log 2 * Real.log (a + 1)) -
          Real.cos (Real.pi / Real.log 2 * Real.log a)| := by
      unfold angle
      push_cast
      rw [← mul_sub, abs_mul, abs_of_pos angleAmplitude_pos]
    _ ≤ angleAmplitude * |Real.pi / Real.log 2 * Real.log (a + 1) -
          Real.pi / Real.log 2 * Real.log a| :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) angleAmplitude_pos.le
    _ = (1 / 8 : ℝ) * (Real.log (a + 1) - Real.log a) := by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos Real.pi_pos hlog), abs_of_nonneg hn, ← mul_assoc]
      congr 1
      unfold angleAmplitude
      field_simp
    _ ≤ height n := by
      have he : (1 / 8 : ℝ) * (1 / a) = height n := by
        change (1 / 8 : ℝ) * (1 / a) = 1 / (8 * a)
        field_simp
      rw [← he]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)

private noncomputable def direction (n : ℕ) : E₃ :=
  WithLp.toLp 2 ![Real.cos (angle n), Real.sin (angle n), height n]

private noncomputable def verticalField (x : E₃) : E₃ := WithLp.toLp 2 ![0, 0, x 2]

private noncomputable def halfHeight (x : E₃) : E₃ := WithLp.toLp 2 ![x 0, x 1, x 2 / 2]

private noncomputable def projectionFactor (a b : ℕ) : ℝ :=
  (Real.cos (angle a - angle b) + height a * height b / 2) / (1 + height b ^ 2)

private noncomputable def radius : ℕ → ℝ
  | 0 => projectionFactor 0 0
  | n + 1 => radius n * projectionFactor n (n + 1)

private theorem projectionFactor_self_ge :
    (3 / 4 : ℝ) ≤ projectionFactor 0 0 := by
  unfold projectionFactor height
  norm_num

private theorem projectionFactor_step_ge (n : ℕ) :
    1 - (1 / 4 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ projectionFactor n (n + 1) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let d : ℝ := 1 / 4 / (a * (a + 1))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hb : height (n + 1) ≤ height n := by
    unfold height
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hdiff : (angle n - angle (n + 1)) ^ 2 ≤ height n ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_sub_comm, abs_of_pos (height_pos n)]
    exact angle_step n
  have hsq : height (n + 1) ^ 2 ≤ height n ^ 2 :=
    pow_le_pow_left₀ (height_pos (n + 1)).le hb 2
  have hcost : height n ^ 2 / 2 + height n ^ 2 ≤ d := by
    change (1 / (8 * a)) ^ 2 / 2 + (1 / (8 * a)) ^ 2 ≤ 1 / 4 / (a * (a + 1))
    have ha₁ : 0 < a + 1 := by positivity
    field_simp
    nlinarith
  rw [show (n : ℝ) + 2 = a + 1 by dsimp [a]; ring]
  change 1 - d ≤ projectionFactor n (n + 1)
  unfold projectionFactor
  apply (le_div_iff₀ (by positivity)).mpr
  have hcos := Real.one_sub_sq_div_two_le_cos (x := angle n - angle (n + 1))
  nlinarith only [hcos, hdiff, hsq, hcost, mul_nonneg hd (sq_nonneg (height (n + 1))),
    mul_nonneg (height_pos n).le (height_pos (n + 1)).le]

private theorem radius_lower (n : ℕ) :
    1 / 2 + (1 / 4 : ℝ) / ((n : ℝ) + 1) ≤ radius n := by
  induction n with
  | zero =>
      rw [show 1 / 2 + 1 / 4 / ((0 : ℕ) + 1 : ℝ) = 3 / 4 by norm_num]
      exact projectionFactor_self_ge
  | succ n ih =>
      let a : ℝ := (n : ℝ) + 1
      have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
      let d : ℝ := 1 / 4 / (a * (a + 1))
      let l : ℝ := 1 / 2 + 1 / 4 / a
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have hd' : d ≤ 1 := by
        dsimp [d]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0 ≤ a + 1)]
      have hl : l ≤ 1 := by
        have : 1 / 4 / a ≤ (1 / 4 : ℝ) := by
          apply (div_le_iff₀ ha₀).mpr
          linarith
        dsimp [l]
        linarith
      have hstep : 1 - d ≤ projectionFactor n (n + 1) := by
        unfold d a
        convert projectionFactor_step_ge n using 2; ring
      calc
        _ = l - d := by
          push_cast
          change 1 / 2 + 1 / 4 / (a + 1) = l - d
          dsimp [l, d]
          field_simp
          ring
        _ ≤ l * (1 - d) := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hl)]
        _ ≤ radius n * projectionFactor n (n + 1) :=
          mul_le_mul ih hstep (sub_nonneg.mpr hd') (by
            exact le_trans (by dsimp [l]; positivity : 0 ≤ l) ih)
        _ = _ := rfl

private theorem radius_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ radius n :=
  (le_add_of_nonneg_right (by positivity)).trans (radius_lower n)

private theorem project_halfHeight (a b : ℕ) (r : ℝ) :
    bestApprox ((ℝ ∙ direction b : Submodule ℝ E₃) : Set E₃)
        (halfHeight (r • direction a)) = (r * projectionFactor a b) • direction b := by
  let L := ℝ ∙ direction b
  have hs : direction b ∈ L := Submodule.mem_span_singleton_self _
  apply (bestApprox_eq_iff ⟨0, L.zero_mem⟩ L.isClosed_of_finiteDimensional L.convex).mpr
  refine ⟨L.smul_mem _ hs, ?_⟩
  intro v hv
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [← sub_smul, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
  suffices h :
      inner ℝ (halfHeight (r • direction a)) (direction b) =
        (r * projectionFactor a b) * inner ℝ (direction b) (direction b) by
    rw [h, sub_self, mul_zero]
  simp only [halfHeight, direction, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    PiLp.smul_apply, smul_eq_mul, projectionFactor]
  change r * Real.cos (angle a) * Real.cos (angle b) +
      r * Real.sin (angle a) * Real.sin (angle b) + r * height a / 2 * height b =
    r * ((Real.cos (angle a - angle b) + height a * height b / 2) / (1 + height b ^ 2)) *
      (Real.cos (angle b) * Real.cos (angle b) + Real.sin (angle b) * Real.sin (angle b) +
        height b * height b)
  rw [← pow_two (Real.cos (angle b)), ← pow_two (Real.sin (angle b)), Real.cos_sq_add_sin_sq,
    ← pow_two (height b), Real.cos_sub]
  field_simp

private theorem continuous_verticalField : Continuous verticalField := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2

private theorem monotone_verticalField : IsMonotoneOperatorOn verticalField univ := by
  apply isMonotoneOperatorOn_iff.mpr
  intro x _ y _
  simp only [verticalField, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_self, zero_mul, zero_add]
  exact mul_self_nonneg _

private theorem mem_normalFieldRel_univ_iff {F : E₃ → E₃} (x w : E₃) :
    (x, w) ∈ normalFieldRel univ F ↔ w = F x := by
  change (x ∈ univ ∧ w - F x ∈ normalCone (innerₗ E₃) univ x) ↔ _
  constructor
  · rintro ⟨-, hw⟩
    have h := (mem_normalCone.mp hw) (x + (w - F x)) (mem_univ _)
    change inner ℝ (x + (w - F x) - x) (w - F x) ≤ 0 at h
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
    have hnorm : ‖w - F x‖ = 0 := by nlinarith [norm_nonneg (w - F x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact ⟨mem_univ _, by rw [sub_self]; exact mem_normalCone.mpr (by simp)⟩

private noncomputable def iterates : ℕ → E₃
  | 0 => direction 0
  | n + 1 => radius n • direction n

private theorem iterates_vertical_pos (n : ℕ) : 0 < iterates n 2 := by
  cases n with
  | zero => exact height_pos 0
  | succ n =>
      change 0 < radius n * height n
      exact mul_pos (lt_of_lt_of_le (by norm_num) (radius_ge_half n)) (height_pos n)

private theorem iterates_not_convergent (b : E₃) :
    ¬ Tendsto iterates atTop (𝓝 b) := by
  intro hb
  have hs := Real.sin_pos_of_pos_of_lt_pi angleAmplitude_pos angleAmplitude_lt_pi
  have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).continuousAt.tendsto.comp hb
  let f (n : ℕ) : ℕ := 2 ^ (2 * n)
  let g (n : ℕ) : ℕ := 2 ^ (2 * n + 1)
  have hf : StrictMono f := fun _ _ hj ↦ pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)
    (by omega)
  have hg : StrictMono g := fun _ _ hj ↦ pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)
    (by omega)
  have hval (n : ℕ) :
      iterates (2 ^ n) 1 = radius (2 ^ n - 1) * Real.sin (angleAmplitude * (-1) ^ n) := by
    have hpos : 0 < (2 : ℕ) ^ n := by positivity
    conv_lhs => rw [show (2 : ℕ) ^ n = (2 ^ n - 1) + 1 by omega]
    change radius (2 ^ n - 1) * Real.sin (angle (2 ^ n - 1)) = _
    rw [angle_at_power]
  have heven (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  have hodd (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, heven, one_mul]
  have hpos : Real.sin angleAmplitude / 2 ≤ b 1 := by
    apply ge_of_tendsto (hcoord.comp hf.tendsto_atTop)
    filter_upwards with n
    change Real.sin angleAmplitude / 2 ≤ iterates (f n) 1
    dsimp only [f]
    rw [hval, heven, mul_one]
    calc
      _ = (1 / 2) * Real.sin angleAmplitude := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (radius_ge_half (2 ^ (2 * n) - 1)) hs.le
  have hneg : b 1 ≤ -(Real.sin angleAmplitude / 2) := by
    apply le_of_tendsto (hcoord.comp hg.tendsto_atTop)
    filter_upwards with n
    change iterates (g n) 1 ≤ -(Real.sin angleAmplitude / 2)
    dsimp only [g]
    rw [hval, hodd, mul_neg_one, Real.sin_neg, mul_neg]
    calc
      _ ≤ -((1 / 2) * Real.sin angleAmplitude) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (radius_ge_half (2 ^ (2 * n + 1) - 1)) hs.le)
      _ = _ := by ring
  linarith only [hs, hpos, hneg]

/-- The printed assumptions of Theorem 12.4.13(c) permit a nonconvergent
run. The two operators have full domain, the minimum norm of the sum is
locally bounded, all projection sets share the zero vector, and every
line search accepts its first trial. -/
theorem counterexample_12_4_13_c :
    let B : E₃ → E₃ := fun _ ↦ 0
    ∃ (A : SetRel E₃ E₃) (hA : IsMaximalMonotoneRel (innerₗ E₃) A)
      (X : ℕ → Set E₃) (x p : ℕ → E₃),
      IsMaximalMonotoneRel (innerₗ E₃) (normalFieldRel univ B) ∧
      IsMaximalMonotoneRel (innerₗ E₃) (addOperatorRel A B) ∧
      Prod.fst '' (A : Set (E₃ × E₃)) = univ ∧
      (∀ k, IsClosed (X k) ∧ Convex ℝ (X k) ∧ (0 : E₃) ∈ X k) ∧
      ((0 : E₃), 0) ∈ addOperatorRel A B ∧
      (∀ b : E₃, ∃ C > (0 : ℝ), ∀ z ∈ Metric.ball b 1,
        ∃ w, (z, w) ∈ addOperatorRel A B ∧ ‖w‖ ≤ C) ∧
      algorithm_12_4_10 hA B (1 / 2) X x p (fun _ ↦ 0) ∧
      (∀ b : E₃, ¬ Tendsto x atTop (𝓝 b)) := by
  let B : E₃ → E₃ := fun _ ↦ 0
  let A := normalFieldRel (univ : Set E₃) verticalField
  have hA : IsMaximalMonotoneRel (innerₗ E₃) A :=
    isMaximalMonotoneRel_normalFieldRel univ_nonempty isClosed_univ convex_univ
      continuous_verticalField.continuousOn monotone_verticalField
  let L (k : ℕ) : Submodule ℝ E₃ := ℝ ∙ direction k
  let X (k : ℕ) := (L k : Set E₃)
  have hT : addOperatorRel A B = A := by
    ext ⟨x, w⟩
    change ((x, w - 0) ∈ A) ↔ (x, w) ∈ A
    rw [sub_zero]
  have hmem (x w : E₃) : (x, w) ∈ A ↔ w = verticalField x :=
    mem_normalFieldRel_univ_iff x w
  have hz : verticalField 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  have hp (x : E₃) : modifiedForwardBackwardTrial hA B x 0 = halfHeight x := by
    change hA.resolvent (dyadicStep_pos 0) (x - dyadicStep 0 • (0 : E₃)) = halfHeight x
    rw [smul_zero, sub_zero]
    apply (hA.mem_resolventRel_iff (dyadicStep_pos 0) _ _).mp
    refine ⟨verticalField (halfHeight x), (hmem _ _).mpr rfl, ?_⟩
    change x = halfHeight x + dyadicStep 0 • verticalField (halfHeight x)
    ext i
    fin_cases i <;> simp [halfHeight, verticalField, dyadicStep, PiLp.add_apply]
  have hB : IsMaximalMonotoneRel (innerₗ E₃) (normalFieldRel univ B) :=
    isMaximalMonotoneRel_normalConeRel univ_nonempty isClosed_univ convex_univ
  have hTA : IsMaximalMonotoneRel (innerₗ E₃) (addOperatorRel A B) := by
    rw [hT]
    exact hA
  refine ⟨A, hA, X, iterates, halfHeight ∘ iterates, hB, hTA, ?_,
    fun k ↦ ⟨(L k).isClosed_of_finiteDimensional, (L k).convex, (L k).zero_mem⟩,
    ?_, ?_, ?_, iterates_not_convergent⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    exact ⟨(x, verticalField x), (hmem _ _).mpr rfl, rfl⟩
  · rw [hT, hmem, hz]
  · intro b
    refine ⟨‖b‖ + 1, by positivity, fun z hzB ↦ ⟨verticalField z, ?_, ?_⟩⟩
    · rw [hT, hmem]
    · have hv : ‖verticalField z‖ ≤ ‖z‖ := by
        exact (show ‖verticalField z‖ = ‖z 2‖ by simp [verticalField,
          EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]).le.trans (PiLp.norm_apply_le z 2)
      have hzb := Metric.mem_ball.mp hzB
      rw [dist_eq_norm] at hzb
      exact hv.trans ((norm_le_insert' z b).trans (by linarith only [hzb]))
  · refine ⟨Submodule.mem_span_singleton_self _, fun k ↦ ⟨?_, ?_⟩⟩
    · intro hk
      rw [hT, hmem] at hk
      have hzero := congrArg (fun z : E₃ ↦ z 2) hk
      change (0 : ℝ) = iterates k 2 at hzero
      exact ((iterates_vertical_pos k).ne' hzero.symm).elim
    · intro _
      refine ⟨⟨?_, fun _ _ ↦ Nat.zero_le _⟩, (hp _).symm, ?_⟩
      · change dyadicStep 0 * ‖(0 : E₃) - 0‖ ≤
          1 / 2 * ‖modifiedForwardBackwardTrial hA B (iterates k) 0 - iterates k‖
        simp only [sub_self, norm_zero, mul_zero]
        positivity
      · change iterates (k + 1) =
          bestApprox (X k) (halfHeight (iterates k) - dyadicStep 0 • ((0 : E₃) - 0))
        rw [sub_self, smul_zero, sub_zero]
        cases k with
        | zero =>
            simpa only [X, L, iterates, radius, one_smul, one_mul] using
              (project_halfHeight 0 0 1).symm
        | succ k =>
            exact (project_halfHeight k (k + 1) (radius k)).symm

end FacchineiPang.Chapter12
