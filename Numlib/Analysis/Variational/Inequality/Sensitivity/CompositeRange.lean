/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.Convex.Polyhedral.LinearMinimizers
import Numlib.Analysis.Variational.Inequality.Composite
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Solvability of linearly constrained composite variational inequalities

The common image of solutions under the inner linear map fixes their
linear fiber. Their common field value determines a linear optimal face.
A Hoffman bound on the finite family of faces gives bounded representatives
of the solutions as the affine shifts vary in a bounded set.
-/

open ConvexAnalysis Filter Metric Set
open scoped Topology

namespace CompositeVI

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Set E} {A : E →L[ℝ] H} {G : H → H}

/-- The composite field with intermediate map $G$ and shift $b$. -/
noncomputable def field (A : E →L[ℝ] H) (G : H → H) (b : E) (x : E) : E :=
  A.adjoint (G (A x)) + b

/-- The shifts for which the composite VI has a solution on $K$. -/
def solvabilityRange (K : Set E) (A : E →L[ℝ] H) (G : H → H) : Set E :=
  {b | ∃ x, IsVariationalInequalitySolution (field A G b) 0 0 K x}

/-- The linear image of a selected solution of the composite VI.
For strictly monotone $G$ this value is independent of the selection. -/
noncomputable def solutionImage (b : solvabilityRange K A G) : H :=
  A b.property.choose

/-- The field value corresponding to the common image of the solutions. -/
noncomputable def solutionFieldValue (b : solvabilityRange K A G) : E :=
  A.adjoint (G (solutionImage b)) + b

/-- Composite VI solutions lie in the linear fiber of the common image over
the linear optimal face defined by the common field value. -/
theorem isSolution_iff (hG : IsStrictlyMonotoneOn G (range A))
    (b : solvabilityRange K A G) (x : E) :
    IsVariationalInequalitySolution (field A G b) 0 0 K x ↔
      A x = solutionImage b ∧ x ∈ linearMinimizers K (solutionFieldValue b) :=
  isVariationalInequalitySolution_composite_iff (fun _ _ => rfl) hG b.property.choose_spec

/-- A bound by a nonnegative quadratic implies a linear estimate. -/
theorem le_one_add_div_mul_of_sq_le {c p q t r : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (h : c * t ^ 2 ≤ p * r * t + q * r ^ 2) :
    t ≤ (1 + (p + q) / c) * r := by
  have hquot : 0 ≤ (p + q) / c := div_nonneg (add_nonneg hp hq) hc.le
  by_cases htr : t ≤ r
  · exact htr.trans (le_mul_of_one_le_left hr (by linarith))
  · have hrt := lt_of_not_ge htr
    have ht' : 0 < t := hr.trans_lt hrt
    have hb : c * t * t ≤ ((p + q) * r) * t := by
      calc
        c * t * t = c * t ^ 2 := by ring
        _ ≤ p * r * t + q * r ^ 2 := h
        _ ≤ ((p + q) * r) * t := by
          have hqr : q * r * r ≤ q * r * t :=
            mul_le_mul_of_nonneg_left hrt.le (mul_nonneg hq hr)
          nlinarith only [hqr]
    have hdiv : t ≤ ((p + q) * r) / c := (le_div_iff₀ hc).mpr (by
      rw [mul_comm t c]
      exact le_of_mul_le_mul_right hb ht')
    have hmul : t ≤ (p + q) / c * r := by
      convert hdiv using 1
      ring
    exact hmul.trans (by linarith [mul_nonneg hquot hr])

omit [CompleteSpace E] [CompleteSpace H] in
/-- A strongly monotone intermediate map is strictly monotone on its linear range. -/
theorem strictlyMonotone_of_strong (hG : IsStronglyMonotoneOn G (range A)) :
    IsStrictlyMonotoneOn G (range A) := by
  obtain ⟨c, hc, hm⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hG
  intro u hu v hv hne
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).trans_le
    ((isStronglyMonotoneOnWith_real_iff G (range A) c).mp hm u hu v hv)

private theorem strong_image_compare {c : ℝ} (hG : IsStronglyMonotoneOnWith ℝ G (range A) c)
    {b q x y : E} (hx : IsVariationalInequalitySolution (field A G b) 0 0 K x)
    (hy : IsVariationalInequalitySolution (field A G q) 0 0 K y) :
    c * ‖A x - A y‖ ^ 2 ≤ ‖b - q‖ * ‖x - y‖ := by
  obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  obtain ⟨hyK, hyvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hy
  have hx' := hxvi y hyK
  have hy' := hyvi x hxK
  rw [← neg_sub x y, inner_neg_right, neg_nonneg] at hx'
  have hs := (isStronglyMonotoneOnWith_real_iff G (range A) c).mp hG
    (A x) (mem_range_self x) (A y) (mem_range_self y)
  have he : inner ℝ (field A G b x - field A G q y) (x - y) =
      inner ℝ (G (A x) - G (A y)) (A x - A y) + inner ℝ (b - q) (x - y) := by
    rw [show field A G b x - field A G q y =
      A.adjoint (G (A x) - G (A y)) + (b - q) by simp only [field, map_sub]; abel,
      inner_add_left, A.adjoint_inner_left, map_sub]
  have hp := real_inner_le_norm (q - b) (x - y)
  rw [← neg_sub b q, inner_neg_left, norm_neg] at hp
  rw [inner_sub_left] at he
  linarith only [he, hx', hy', hp, hs]

private theorem continuous_field_pair (hG : ContinuousOn G (range A)) :
    Continuous (fun p : E × E => field A G p.1 p.2) :=
  (A.adjoint.continuous.comp
    (hG.comp_continuous (A.continuous.comp continuous_snd) (fun p => mem_range_self p.2))).add
      continuous_fst

/-- The composite field is continuous if its intermediate map is continuous on the linear
range. -/
theorem continuous_field (hG : ContinuousOn G (range A)) (b : E) :
    Continuous (field A G b) := by
  have hGA : Continuous (fun x : E => G (A x)) :=
    hG.comp_continuous A.continuous (fun x => mem_range_self x)
  exact (A.adjoint.continuous.comp hGA).add continuous_const

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

/-- A uniform bound for a solution representative depends affinely on the norm
of its common linear image. -/
theorem exists_solution_norm_le (hK : Polyhedral K)
    (hG : IsStrictlyMonotoneOn G (range A)) :
    ∃ L > (0 : ℝ), ∃ C > (0 : ℝ), ∀ b : solvabilityRange K A G,
      ∃ x, IsVariationalInequalitySolution (field A G b) 0 0 K x ∧
        ‖x‖ ≤ L * ‖solutionImage b‖ + C := by
  classical
  let T := {C : Set E | IsFace K C}
  have hper (C : T) : ∃ L > (0 : ℝ), ∃ D > (0 : ℝ), ∀ v : H,
      ({x ∈ C.1 | A x = v}).Nonempty → ∃ x ∈ C.1, A x = v ∧ ‖x‖ ≤ L * ‖v‖ + D := by
    by_cases hne : C.1.Nonempty
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨L, hL, hb⟩ := (hK.of_isFace C.2).exists_pos_exists_mem_fiber_dist_le A
      refine ⟨L, hL, ‖u‖ + L * ‖A u‖ + 1, by positivity, fun v hv => ?_⟩
      obtain ⟨x, hx, he, hdist⟩ := hb v hv u hu
      have hsub := norm_sub_le (A u) v
      have hdist' : ‖x - u‖ ≤ L * ‖A u - v‖ := by
        simpa only [dist_eq_norm, norm_sub_rev x u] using hdist
      refine ⟨x, hx, he, ?_⟩
      calc
        ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - u) u
        _ ≤ L * ‖v‖ + (‖u‖ + L * ‖A u‖ + 1) := by
          linarith only [hdist', mul_le_mul_of_nonneg_left hsub hL.le]
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun v hv => ?_⟩
      obtain ⟨x, hx⟩ := hv
      exact (hne ⟨x, hx.1⟩).elim
  choose L hL D hD hbound using hper
  let : Finite T := hK.finite_setOf_isFace
  obtain ⟨C, hC⟩ := (finite_range (fun C : T => max (L C) (D C))).bddAbove
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b => ?_⟩
  let F : T := ⟨linearMinimizers K (solutionFieldValue b), isFace_linearMinimizers hK.convex _⟩
  have hne : ({x ∈ F.1 | A x = solutionImage b}).Nonempty := by
    obtain ⟨he, hm⟩ := (isSolution_iff hG b _).mp b.property.choose_spec
    exact ⟨_, hm, he⟩
  obtain ⟨x, hx, hxA, hnx⟩ := hbound F _ hne
  have hCF : max (L F) (D F) ≤ max 1 C :=
    (hC (mem_range_self F)).trans (le_max_right _ _)
  refine ⟨x, (isSolution_iff hG b x).mpr ⟨hxA, hx⟩, hnx.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCF) (norm_nonneg _))
    ((le_max_right _ _).trans hCF)

private theorem exists_bounded_representatives (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) (b : solvabilityRange K A G) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B > (0 : ℝ), ∀ q : solvabilityRange K A G, ‖(q : E) - b‖ ≤ R →
      ∃ x, IsVariationalInequalitySolution (field A G q) 0 0 K x ∧ ‖x‖ ≤ B := by
  let u := b.property.choose
  have hu : IsVariationalInequalitySolution (field A G b) 0 0 K u := b.property.choose_spec
  have hstrict := strictlyMonotone_of_strong hG
  obtain ⟨c, hc, hm⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hG
  obtain ⟨L, hL, D, hD, hreps⟩ := exists_solution_norm_le hK hstrict
  let C := L * ‖A u‖ + D
  let M := 1 + (R * L + R * (C + ‖u‖)) / c
  refine ⟨L * M + C, by dsimp [M, C]; positivity, fun q hq => ?_⟩
  obtain ⟨x, hx, hnx⟩ := hreps q
  have he := (isSolution_iff hstrict q x).mp hx
  let t := ‖A x - A u‖
  have hAx : ‖A x‖ ≤ t + ‖A u‖ := by
    simpa only [t, sub_add_cancel] using norm_add_le (A x - A u) (A u)
  have hnx' : ‖x‖ ≤ L * t + C := by
    rw [← he.1] at hnx
    have ha := mul_le_mul_of_nonneg_left hAx hL.le
    dsimp only [C]
    linarith only [hnx, ha]
  have hd : ‖x - u‖ ≤ L * t + (C + ‖u‖) := by
    linarith only [norm_sub_le x u, hnx']
  have hh : c * t ^ 2 ≤ (R * L) * 1 * t + R * (C + ‖u‖) * 1 ^ 2 := by
    calc
      _ ≤ ‖(q : E) - b‖ * ‖x - u‖ := strong_image_compare hm hx hu
      _ ≤ R * (L * t + (C + ‖u‖)) :=
        (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hd hR)
      _ = _ := by ring
  have ht : t ≤ M := by
    simpa only [M, mul_one] using le_one_add_div_mul_of_sq_le hc (mul_nonneg hR hL.le)
      (by dsimp [C]; positivity) zero_le_one hh
  exact ⟨x, hx, hnx'.trans (add_le_add (mul_le_mul_of_nonneg_left ht hL.le) le_rfl)⟩

/-- Continuous strongly monotone intermediate fields on the linear range
give a closed set of solvable shifts. -/
theorem isClosed_solvabilityRange (hK : Polyhedral K)
    (hcont : ContinuousOn G (range A)) (hG : IsStronglyMonotoneOn G (range A)) :
    IsClosed (solvabilityRange K A G) := by
  apply isSeqClosed_iff_isClosed.mp
  intro q b hq hb
  let q₀ : solvabilityRange K A G := ⟨q 0, hq 0⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto q hb)
  have hR' : 0 ≤ R := (norm_nonneg (q 0)).trans (hR _ (mem_range_self 0))
  obtain ⟨B, -, hbnd⟩ := exists_bounded_representatives hK hG q₀
    (add_nonneg hR' (norm_nonneg (q 0)))
  have hall (n : ℕ) : ∃ x, IsVariationalInequalitySolution (field A G (q n)) 0 0 K x ∧
      ‖x‖ ≤ B :=
    hbnd ⟨q n, hq n⟩ ((norm_sub_le _ _).trans (add_le_add (hR _ (mem_range_self n)) le_rfl))
  choose x hx hnorm using hall
  obtain ⟨u, -, φ, hφ, hφlim⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq
    (fun n => by simpa only [mem_closedBall, dist_zero_right] using hnorm n)
  have hne : K.Nonempty := ⟨x 0, (isVariationalInequalitySolution_zero_zero_iff.mp (hx 0)).1⟩
  let N (p : E × E) := variationalInequalityNaturalMap K (field A G p.1) p.2
  have hN : Continuous N := continuous_snd.sub
    ((lipschitzWith_bestApprox hne hK.isClosed hK.convex).continuous.comp
      (continuous_snd.sub (continuous_field_pair hcont)))
  have hlim : Tendsto (fun n => N (q (φ n), x (φ n))) atTop (𝓝 (N (b, u))) :=
    (hN.tendsto (b, u)).comp ((hb.comp hφ.tendsto_atTop).prodMk_nhds hφlim)
  have hzero : (fun n => N (q (φ n), x (φ n))) = fun _ => 0 := by
    funext n
    exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp
      (hx (φ n))
  rw [hzero] at hlim
  exact ⟨u, (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mpr
    (tendsto_nhds_unique hlim tendsto_const_nhds)⟩

/-- The common linear image of the composite VI solutions is continuous on the
solvability range. -/
theorem continuous_solutionImage (hK : Polyhedral K)
    (hG : IsStronglyMonotoneOn G (range A)) :
    Continuous (solutionImage (K := K) (A := A) (G := G)) := by
  rw [continuous_iff_continuousAt]
  intro b
  let u := b.property.choose
  have hu : IsVariationalInequalitySolution (field A G b) 0 0 K u := b.property.choose_spec
  obtain ⟨B, hB, hbnd⟩ := exists_bounded_representatives hK hG b zero_le_one
  obtain ⟨c, hc, hm⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hG
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M := B + ‖u‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (c * ε ^ 2 / M), lt_min zero_lt_one (div_pos (by positivity) hM), fun q hq => ?_⟩
  have hq' : ‖(q : E) - b‖ < min 1 (c * ε ^ 2 / M) := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hq
  obtain ⟨x, hx, hxn⟩ := hbnd q ((lt_of_lt_of_le hq' (min_le_left _ _)).le)
  have hqM : ‖(q : E) - b‖ * M < c * ε ^ 2 :=
    (lt_div_iff₀ hM).mp (lt_of_lt_of_le hq' (min_le_right _ _))
  have hxu : ‖x - u‖ ≤ M := by
    dsimp only [M]
    linarith only [norm_sub_le x u, hxn]
  have hcmp := (strong_image_compare hm hx hu).trans_lt
    ((mul_le_mul_of_nonneg_left hxu (norm_nonneg _)).trans_lt hqM)
  have hlt : ‖A x - A u‖ < ε := by
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((mul_lt_mul_iff_of_pos_left hc).mp hcmp)
  have he := (isSolution_iff (strictlyMonotone_of_strong hG) q x).mp hx
  rw [dist_eq_norm, ← he.1]
  exact hlt

/-- The common field value of the composite VI solutions is continuous on the
solvability range. -/
theorem continuous_solutionFieldValue (hK : Polyhedral K)
    (hcont : ContinuousOn G (range A)) (hG : IsStronglyMonotoneOn G (range A)) :
    Continuous (solutionFieldValue (K := K) (A := A) (G := G)) :=
  (A.adjoint.continuous.comp
    (hcont.comp_continuous (continuous_solutionImage hK hG)
      (fun b => mem_range_self b.property.choose))).add continuous_subtype_val

end CompositeVI
