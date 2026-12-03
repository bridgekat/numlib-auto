/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.Sensitivity.CompositeRange
import Numlib.Analysis.Variational.Inequality.Sensitivity.NaturalErrorBound

/-!
# Local error bounds for a composite variational inequality

A small natural residual projects to a point that minimizes a nearby
linear objective. Its optimal face is contained in the original one.
Hoffman's bound on that face gives a feasible correction to the correct
linear fiber, and strong monotonicity bounds the image error.
-/

open ConvexAnalysis Metric Set

namespace CompositeVI

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] {K : Set E} {A : E →L[ℝ] H} {G : H → H} {l : NNReal}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
private theorem norm_field_sub_le (hL : LipschitzOnWith l G (range A)) (b x y : E) :
    ‖field A G b x - field A G b y‖ ≤ ‖A.adjoint‖ * l * ‖A x - A y‖ := by
  rw [field, field, add_sub_add_right_eq_sub, ← map_sub]
  calc
    _ ≤ ‖A.adjoint‖ * ‖G (A x) - G (A y)‖ := A.adjoint.le_opNorm _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hL.norm_sub_le (mem_range_self x) (mem_range_self y)) (norm_nonneg _)

private theorem exists_local_fiber_correction (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) (hL : LipschitzOnWith l G (range A))
    (b : solvabilityRange K A G) :
    ∃ L > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : E,
      ‖variationalInequalityNaturalMap K (field A G b) x‖ ≤ δ →
      let F := field A G b
      let y := bestApprox K (x - F x)
      let r := x - y
      ∃ z, IsVariationalInequalitySolution F 0 0 K z ∧
        y ∈ linearMinimizers K (solutionFieldValue b) ∧
        y ∈ linearMinimizers K (F x - r) ∧ ‖y - z‖ ≤ L * ‖A y - solutionImage b‖ := by
  let F := field A G b
  let w := solutionFieldValue b
  let v := solutionImage b
  let C := linearMinimizers K w
  have hs := strictlyMonotone_of_strong hG
  have hsol := (isSolution_iff hs b _).mp b.property.choose_spec
  have hne : K.Nonempty := ⟨_, hsol.2.1⟩
  have hC : Polyhedral C := hK.of_isFace (isFace_linearMinimizers hK.convex w)
  obtain ⟨L, hL', hfiber⟩ := hC.exists_pos_exists_mem_fiber_dist_le A
  obtain ⟨ε, hε, hneigh⟩ :=
    Metric.eventually_nhds_iff.mp (hK.eventually_linearMinimizers_subset w)
  have hwcont : ContinuousAt solutionFieldValue b :=
    (continuous_solutionFieldValue hK hL.continuousOn hG).continuousAt
  obtain ⟨δ, hδ, hw⟩ := (Metric.continuousAt_iff.mp hwcont) ε hε
  let D := ‖A.adjoint‖ * (l : ℝ) * ‖A‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨L, hL', δ / (2 * D), div_pos hδ (by positivity), fun x hx => ?_⟩
  let y := bestApprox K (x - F x)
  let r := x - y
  let q := F x - r
  let s := q - F y
  have hyK : y ∈ K := bestApprox_mem hne hK.isClosed hK.convex _
  have hyq : y ∈ linearMinimizers K q := by
    have hy := (bestApprox_eq_iff hne hK.isClosed hK.convex).mp
      (rfl : bestApprox K (x - F x) = y)
    refine ⟨hyK, isMinOn_iff.mpr fun z hz => ?_⟩
    have h := hy.2 z hz
    have he : x - F x - y = -q := by dsimp only [q, r]; abel
    rw [he, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg] at h
    exact h
  have hq : field A G ((b : E) + s) y = q := by
    change A.adjoint (G (A y)) + ((b : E) + (q - F y)) = q
    dsimp only [F, field]
    abel
  have hyVI : IsVariationalInequalitySolution (field A G ((b : E) + s)) 0 0 K y :=
    isVariationalInequalitySolution_zero_zero_iff_isMinOn.mpr ⟨hyK, hq.symm ▸ hyq.2⟩
  let b' : solvabilityRange K A G := ⟨(b : E) + s, ⟨y, hyVI⟩⟩
  have hqv : solutionFieldValue b' = q := by
    have hAy := (isSolution_iff hs b' y).mp hyVI
    rw [← hq]
    simp only [solutionFieldValue, ← hAy.1, b', field]
  have hAxAy : ‖A x - A y‖ ≤ ‖A‖ * ‖r‖ := by
    rw [← map_sub]
    exact A.le_opNorm r
  have hs' : ‖s‖ ≤ D * ‖r‖ := by
    have he : s = (F x - F y) - r := by dsimp only [s, q]; abel
    rw [he]
    have hF := (norm_field_sub_le hL (b : E) x y).trans
      (mul_le_mul_of_nonneg_left hAxAy (by positivity))
    dsimp only [D]
    nlinarith only [norm_sub_le (F x - F y) r, hF]
  have hb' : dist b' b < δ := by
    have he : dist b' b = ‖s‖ := by
      simp only [Subtype.dist_eq, b', dist_eq_norm, add_sub_cancel_left]
    rw [he]
    have hr : ‖r‖ ≤ δ / (2 * D) := hx
    have hhalf : D * ‖r‖ ≤ δ / 2 := by
      have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp hr
      linarith only [hh]
    exact (hs'.trans hhalf).trans_lt (half_lt_self hδ)
  have hyC : y ∈ C := hneigh (by simpa only [hqv] using hw hb') hyq
  have hneFiber : ({x ∈ C | A x = v}).Nonempty := ⟨_, hsol.2, hsol.1⟩
  obtain ⟨z, hzC, hzv, hdist⟩ := hfiber v hneFiber y hyC
  exact ⟨z, (isSolution_iff hs b z).mpr ⟨hzv, hzC⟩, hyC, hyq, by
    simpa only [dist_eq_norm] using hdist⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] [FiniteDimensional ℝ H] in
private theorem norm_y_image_sub_le (x y : E) (v : H) :
    ‖A y - v‖ ≤ ‖A‖ * ‖x - y‖ + ‖A x - v‖ := by
  have he : A y - v = -(A (x - y)) + (A x - v) := by rw [map_sub]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact A.le_opNorm _) le_rfl)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] [FiniteDimensional ℝ H] in
private theorem norm_x_sub_le_of_fiber_correction {L : ℝ} (hL : 0 ≤ L)
    (x : E) {y z : E} {v : H} (hb : ‖y - z‖ ≤ L * ‖A y - v‖) :
    ‖x - z‖ ≤ (1 + L * ‖A‖) * ‖x - y‖ + L * ‖A x - v‖ := by
  have he := (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add le_rfl hb)
  have ht := mul_le_mul_of_nonneg_left (norm_y_image_sub_le (A := A) x y v) hL
  linarith only [he, ht]

/-- On a positive residual sublevel, the natural residual and linear image error
bound distance to the solution set of the composite VI. -/
theorem exists_infDist_le_norm_naturalMap_add_norm_image (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) (hL : LipschitzOnWith l G (range A))
    (b : solvabilityRange K A G) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : E,
      ‖variationalInequalityNaturalMap K (field A G b) x‖ ≤ δ →
      infDist x {z | IsVariationalInequalitySolution (field A G b) 0 0 K z} ≤
        η * (‖variationalInequalityNaturalMap K (field A G b) x‖ + ‖A x - solutionImage b‖) := by
  obtain ⟨L, hL', δ, hδ, hf⟩ := exists_local_fiber_correction hK hG hL b
  let η := 1 + L * (‖A‖ + 1)
  refine ⟨η, by dsimp [η]; positivity, δ, hδ, fun x hx => ?_⟩
  obtain ⟨z, hz, -, -, hdist⟩ := hf x hx
  have h := norm_x_sub_le_of_fiber_correction hL'.le x hdist
  refine (infDist_le_dist_of_mem hz).trans ?_
  rw [dist_eq_norm]
  refine h.trans ?_
  change (1 + L * ‖A‖) * ‖variationalInequalityNaturalMap K (field A G b) x‖ +
    L * ‖A x - solutionImage b‖ ≤ _
  dsimp only [η]
  nlinarith only [mul_nonneg hL'.le (norm_nonneg
    (variationalInequalityNaturalMap K (field A G b) x)), norm_nonneg (A x - solutionImage b),
    mul_nonneg (mul_nonneg hL'.le (norm_nonneg A)) (norm_nonneg (A x - solutionImage b))]

/-- A strongly monotone Lipschitz intermediate field on the linear range gives
a local linear error bound in the natural residual for the composite VI. -/
theorem hasLocalNaturalErrorBound (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) (hL : LipschitzOnWith l G (range A))
    (b : solvabilityRange K A G) : HasLocalNaturalErrorBound K (field A G b) := by
  obtain ⟨L, hL', δ, hδ, hf⟩ := exists_local_fiber_correction hK hG hL b
  obtain ⟨c, hc, hm⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hG
  let B := ‖A.adjoint‖ * (l : ℝ)
  let P := L + B
  let Q := L * ‖A‖
  let D := 1 + (P + Q) / c
  let η := 1 + Q + L * D
  refine ⟨η, by dsimp [η, Q, D, P, B]; positivity, δ, hδ, fun x hx => ?_⟩
  let F := field A G b
  let y := bestApprox K (x - F x)
  let r := x - y
  let d := ‖A x - solutionImage b‖
  let w := solutionFieldValue b
  obtain ⟨z, hz, hy, hyq, ht⟩ := hf x hx
  have hzx := (isSolution_iff (strictlyMonotone_of_strong hG) b z).mp hz
  have hzF : F z = w := by simp only [F, field, solutionFieldValue, w, hzx.1]
  have hw : inner ℝ w (y - z) = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm ((isMinOn_iff.mp hy.2) z hzx.2.1)
      ((isMinOn_iff.mp hzx.2.2) y hy.1)
  have hq : inner ℝ (F x - r) (y - z) ≤ 0 := by
    rw [inner_sub_right, sub_nonpos]
    exact (isMinOn_iff.mp hyq.2) z hzx.2.1
  have hg1 : inner ℝ (F x - w) (y - z) ≤ ‖r‖ * ‖y - z‖ := by
    rw [inner_sub_left, hw, sub_zero]
    rw [inner_sub_left] at hq
    exact (sub_nonpos.mp hq).trans (real_inner_le_norm r (y - z))
  have hg2 : inner ℝ (F x - w) r ≤ B * d * ‖r‖ := by
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← hzF]
    simpa only [F, B, d, hzx.1] using norm_field_sub_le hL (b : E) x z
  have hmono : c * d ^ 2 ≤ inner ℝ (F x - w) (x - z) := by
    have hm' := (isStronglyMonotoneOnWith_real_iff G (range A) c).mp hm
      (A x) (mem_range_self x) (A z) (mem_range_self z)
    rw [← hzF]
    have he : F x - F z = A.adjoint (G (A x) - G (A z)) := by simp [F, field, map_sub]
    rw [he, A.adjoint_inner_left, map_sub]
    simpa only [d, hzx.1] using hm'
  have hdecomp : x - z = (y - z) + r := by dsimp only [r]; abel
  rw [hdecomp, inner_add_right] at hmono
  have ht' : ‖y - z‖ ≤ L * (‖A‖ * ‖r‖ + d) :=
    ht.trans (mul_le_mul_of_nonneg_left (norm_y_image_sub_le x y _) hL'.le)
  have hquad : c * d ^ 2 ≤ P * ‖r‖ * d + Q * ‖r‖ ^ 2 := by
    calc
      _ ≤ ‖r‖ * ‖y - z‖ + B * d * ‖r‖ := hmono.trans (add_le_add hg1 hg2)
      _ ≤ ‖r‖ * (L * (‖A‖ * ‖r‖ + d)) + B * d * ‖r‖ :=
        add_le_add (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)) le_rfl
      _ = _ := by dsimp only [P, Q]; ring
  have hd : d ≤ D * ‖r‖ := le_one_add_div_mul_of_sq_le hc (by dsimp [P, B]; positivity)
    (by dsimp [Q]; positivity) (norm_nonneg _) hquad
  have hf' := norm_x_sub_le_of_fiber_correction hL'.le x ht
  refine (infDist_le_dist_of_mem hz).trans ?_
  rw [dist_eq_norm]
  change ‖x - z‖ ≤ η * ‖r‖
  change ‖x - z‖ ≤ (1 + Q) * ‖r‖ + L * d at hf'
  dsimp only [η]
  nlinarith only [hf', mul_le_mul_of_nonneg_left hd hL'.le]

/-- At each solvable shift, both common solution values satisfy a Lipschitz
estimate in the shift on a neighborhood within the solvability range. -/
theorem exists_pointwise_lipschitz_solution_values (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) (hL : LipschitzOnWith l G (range A))
    (b : solvabilityRange K A G) :
    ∃ δ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ b' : solvabilityRange K A G,
      ‖(b' : E) - b‖ ≤ δ →
      max ‖solutionImage b' - solutionImage b‖ ‖solutionFieldValue b' - solutionFieldValue b‖ ≤
        L * ‖(b' : E) - b‖ := by
  let F := field A G b
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  have hs := strictlyMonotone_of_strong hG
  have hS : Polyhedral S :=
    polyhedral_setOf_isVariationalInequalitySolution_composite
      (fun _ _ => rfl) hs b.property.choose_spec hK
  have hS' : S.Nonempty := ⟨_, b.property.choose_spec⟩
  have hne : K.Nonempty :=
    ⟨_, (isVariationalInequalitySolution_zero_zero_iff.mp b.property.choose_spec).1⟩
  obtain ⟨η, hη, δ, hδ, hbound⟩ := hasLocalNaturalErrorBound hK hG hL b
  let V := ‖A‖ * η
  let W := ‖A.adjoint‖ * (l : ℝ) * V
  refine ⟨δ, hδ, 1 + V + W, by dsimp [V, W]; positivity, fun b' hb' => ?_⟩
  let x := b'.property.choose
  have hx : IsVariationalInequalitySolution (field A G b') 0 0 K x := b'.property.choose_spec
  have hzero := (isVariationalInequalitySolution_iff_naturalMap_eq_zero
    hne hK.isClosed hK.convex).mp hx
  have hshift : (fun z => ((b : E) - b') + field A G b' z) = F := by
    funext z
    dsimp [F, field]
    abel
  have hr : ‖variationalInequalityNaturalMap K F x‖ ≤ ‖(b' : E) - b‖ := by
    have he := norm_naturalMap_add_const_sub_le (q := (b : E) - b')
      (F := field A G b') (x := x) hK.convex hK.isClosed hne
    simpa only [hshift, hzero, sub_zero, norm_sub_rev (b : E) (b' : E)] using he
  obtain ⟨y, hy⟩ := exists_isBestApprox_of_isClosed hS' hS.isClosed hS.convex x
  have hdist : ‖x - y‖ ≤ η * ‖(b' : E) - b‖ := by
    rw [(isBestApprox_iff_norm_sub_eq_infDist hy.1).mp hy]
    exact (hbound x (hr.trans hb')).trans (mul_le_mul_of_nonneg_left hr hη.le)
  have hyv := ((isSolution_iff hs b y).mp hy.1).1
  have hv : ‖solutionImage b' - solutionImage b‖ ≤ V * ‖(b' : E) - b‖ := by
    change ‖A x - solutionImage b‖ ≤ _
    rw [← hyv, ← map_sub, mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hw : ‖solutionFieldValue b' - solutionFieldValue b‖ ≤ (1 + W) * ‖(b' : E) - b‖ := by
    have he : solutionFieldValue b' - solutionFieldValue b =
        A.adjoint (G (solutionImage b') - G (solutionImage b)) + ((b' : E) - b) := by
      simp only [solutionFieldValue, map_sub]
      abel
    rw [he]
    have hGv := hL.norm_sub_le (mem_range_self b'.property.choose)
      (mem_range_self b.property.choose)
    change ‖G (solutionImage b') - G (solutionImage b)‖ ≤
      (l : ℝ) * ‖solutionImage b' - solutionImage b‖ at hGv
    have hA := (A.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hGv.trans (mul_le_mul_of_nonneg_left hv (NNReal.coe_nonneg l))) (norm_nonneg _))
    have hsum := (norm_add_le (A.adjoint (G (solutionImage b') - G (solutionImage b)))
      ((b' : E) - b)).trans (add_le_add hA le_rfl)
    dsimp only [W]
    nlinarith only [hsum]
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  exact max_le (hv.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

end CompositeVI
