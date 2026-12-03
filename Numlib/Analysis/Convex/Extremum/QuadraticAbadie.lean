/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Analysis.Convex.Extremum.MetricRegularity
import Numlib.Analysis.Convex.Extremum.QuadraticGradientUniformity
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import Numlib.Analysis.Convex.Set.RelativeInterior
import Numlib.Analysis.InnerProductSpace.Projection.Angle

/-!
# Relative interiors and error bounds for convex quadratic inequalities
-/

open ContinuousLinearMap Filter InnerProductSpace Metric Optimization Set Topology
open scoped BigOperators ContDiff

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_two_sided_step_of_mem_intrinsicInterior {S : Set E} {a d : E}
    (ha : a ∈ intrinsicInterior ℝ S) (hd : d ∈ (affineSpan ℝ S).direction) :
    ∃ t > (0 : ℝ), a + t • d ∈ S ∧ a + (-t) • d ∈ S := by
  obtain ⟨hspan, ε, hε, hball⟩ := mem_intrinsicInterior_iff.mp ha
  let t := ε / (‖d‖ + 1)
  have hden : 0 < ‖d‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hden
  have htε : t * ‖d‖ < ε := by
    calc
      t * ‖d‖ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ht
      _ = ε := (div_mul_cancel₀ _ hden.ne')
  have hstep (r : ℝ) (hr : |r| = t) : a + r • d ∈ S := by
    apply hball
    · rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hd) hspan
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hr]
      exact htε
  exact ⟨t, ht, hstep t (abs_of_pos ht), hstep (-t) (by rw [abs_neg, abs_of_pos ht])⟩

/-- At a relative interior point the normal cone is the orthogonal complement
of the direction of the affine hull. -/
theorem normalCone_eq_direction_orthogonal_of_mem_intrinsicInterior {S : Set E} {a : E}
    (ha : a ∈ intrinsicInterior ℝ S) :
    normalCone (innerₗ E) S a = ((affineSpan ℝ S).directionᗮ : Set E) := by
  let L := (affineSpan ℝ S).direction
  ext v
  constructor
  · intro hv
    apply (L.mem_orthogonal' _).mpr
    intro d hd
    obtain ⟨t, ht, hp, hm⟩ := exists_two_sided_step_of_mem_intrinsicInterior ha hd
    have h₁ := mem_normalCone.mp hv _ hp
    have h₂ := mem_normalCone.mp hv _ hm
    simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at h₁ h₂
    rw [real_inner_comm d v]
    exact (mul_eq_zero.mp (by linarith : t * inner ℝ d v = 0)).resolve_left ht.ne'
  · intro hv
    apply mem_normalCone.mpr
    intro z hz
    have hd : z - a ∈ L := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hz)
      (subset_affineSpan ℝ S (intrinsicInterior_subset ha))
    change inner ℝ (z - a) v ≤ 0
    rw [real_inner_comm, (L.mem_orthogonal' _).mp hv _ hd]

variable [FiniteDimensional ℝ E]

/-- A positive quadratic that is active at a relative interior point of a
feasible set is flat along the direction of the affine hull. -/
theorem quadraticConstraint_flat_on_affine_direction {A : E →L[ℝ] E} {b : E} {c : ℝ}
    (hA : A.IsPositive) {S : Set E} {a : E} (ha : a ∈ intrinsicInterior ℝ S)
    (hfeas : ∀ x ∈ S, quadraticConstraint A b c x ≤ 0)
    (hzero : quadraticConstraint A b c a = 0) {d : E}
    (hd : d ∈ (affineSpan ℝ S).direction) : A d = 0 ∧ inner ℝ (A a + b) d = 0 := by
  obtain ⟨t, ht, hp, hm⟩ := exists_two_sided_step_of_mem_intrinsicInterior ha hd
  have hformula (r : ℝ) : quadraticConstraint A b c (a + r • d) =
      r ^ 2 / 2 * inner ℝ (A d) d + r * inner ℝ (A a + b) d := by
    rw [quadraticConstraint_translate hA.isSymmetric, hzero]
    simp only [quadraticConstraint, map_smul, real_inner_smul_left, real_inner_smul_right,
      neg_zero, sub_zero]
    ring
  have h₁ := hfeas _ hp
  have h₂ := hfeas _ hm
  rw [hformula] at h₁ h₂
  have hE : inner ℝ (A d) d = 0 := by
    have hn := hA.inner_nonneg_left d
    by_contra hne
    have hpos := mul_pos (sq_pos_of_pos ht) (lt_of_le_of_ne hn (Ne.symm hne))
    nlinarith only [h₁, h₂, hpos]
  refine ⟨?_, ?_⟩
  · obtain ⟨M, _, hM⟩ := hA.exists_norm_sq_le_mul_inner
    have h := hM d
    rw [hE, mul_zero] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A d)])
  · rw [hE, mul_zero, zero_add] at h₁ h₂
    exact (mul_eq_zero.mp (by linarith : t * inner ℝ (A a + b) d = 0)).resolve_left ht.ne'

/-- A quadratic with positive Hessian is convex. -/
theorem convexOn_quadraticConstraint {A : E →L[ℝ] E} (hA : A.IsPositive) (b : E) (c : ℝ) :
    ConvexOn ℝ univ (quadraticConstraint A b c) := by
  apply convexOn_of_add_lineDeriv_le (f' := fun x => (toDual ℝ E) (A x + b)) convex_univ
  intro x _ y _
  have he := quadraticConstraint_translate hA.isSymmetric b c x (y - x)
  rw [show x + (y - x) = y by abel] at he
  change quadraticConstraint A b c x + inner ℝ (A x + b) (y - x) ≤ quadraticConstraint A b c y
  rw [he]
  change _ ≤ (1 / 2) * inner ℝ (A (y - x)) (y - x) + inner ℝ (A x + b) (y - x) -
    (-quadraticConstraint A b c x)
  linarith [hA.inner_nonneg_left (y - x)]

private theorem clarkeSubgradient_quadraticConstraint {A : E →L[ℝ] E} (hA : A.IsSymmetric)
    (b : E) (c : ℝ) (x : E) : clarkeSubgradient (quadraticConstraint A b c) x = {A x + b} := by
  have hq : ContDiff ℝ 1 (fun x : E => inner ℝ (A x) x) :=
    ContDiff.inner ℝ A.contDiff contDiff_id
  have hb : ContDiff ℝ 1 (fun x : E => inner ℝ b x) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  have hc : ContDiff ℝ 1 (quadraticConstraint A b c) :=
    ((contDiff_const.mul hq).add hb).sub contDiff_const
  have hd := hc.hasStrictFDerivAt (x := x) one_ne_zero
  rw [(hasGradientAt_quadraticConstraint hA b c x).hasFDerivAt.fderiv] at hd
  ext v
  constructor
  · intro hv
    change ∀ d, inner ℝ v d ≤ clarkeDerivative (quadraticConstraint A b c) x d at hv
    have h := hv (v - (A x + b))
    rw [clarkeDerivative_eq_of_hasStrictFDerivAt hd, toDual_apply_apply] at h
    have hzero : inner ℝ (v - (A x + b)) (v - (A x + b)) ≤ 0 := by
      rw [inner_sub_left]
      exact sub_nonpos.mpr h
    exact mem_singleton_iff.mpr (sub_eq_zero.mp (real_inner_self_nonpos.mp hzero))
  · rintro rfl d
    rw [clarkeDerivative_eq_of_hasStrictFDerivAt hd, toDual_apply_apply]

/-- The active Clarke subgradients of convex quadratic constraints are the
corresponding affine gradients. -/
theorem activeConstraintSubgradients_quadraticConstraint {ι : Type*}
    (A : ι → E →L[ℝ] E) (b : ι → E) (c : ι → ℝ) (hA : ∀ i, (A i).IsPositive) (x : E) :
    activeConstraintSubgradients (fun i => quadraticConstraint (A i) (b i) (c i)) x =
      range (fun i : {i // quadraticConstraint (A i) (b i) (c i) x = 0} => A i.1 x + b i.1) := by
  ext u
  simp only [activeConstraintSubgradients, mem_iUnion, mem_range]
  exact exists_congr fun i => by
    rw [clarkeSubgradient_quadraticConstraint (hA i.1).isSymmetric, mem_singleton_iff, eq_comm]

private theorem exists_norm_weighted_affine_le_of_compression {ι : Type*} [Fintype ι]
    (A : ι → E →L[ℝ] E) (b : ι → E) (hA : ∀ i, (A i).IsPositive)
    (L : Submodule ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M > (0 : ℝ), ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ R → ∀ x : L,
      ‖L.orthogonalProjectionOnto (∑ i, w i • (A i (x : E) + b i))‖ ≤ 1 →
      ‖∑ i, w i • (A i (x : E) + b i)‖ ≤ M := by
  let P := L.orthogonalProjectionOnto
  let B (i : ι) := (_root_.compression (A i).toLinearMap L).toContinuousLinearMap
  have hB (i : ι) : (B i).IsPositive := (hA i).compression L
  obtain ⟨C, hC, hC'⟩ := exists_norm_weighted_apply_le_mul_norm_sum_of_positive B hB
  choose D hD hD' using fun i => (hA i).exists_norm_apply_le_mul_norm_compression L
  let M₀ := 1 + R * ∑ i, ‖b i‖
  have hM₀ : 0 < M₀ := by
    dsimp only [M₀]
    positivity
  let M := 1 + ∑ i, (D i * (C * M₀) + R * ‖b i‖)
  have hM : 0 < M := by
    have hs : 0 ≤ ∑ i, (D i * (C * M₀) + R * ‖b i‖) := by
      apply Finset.sum_nonneg
      intro i _
      exact add_nonneg (mul_nonneg (hD i).le (mul_nonneg hC.le hM₀.le))
        (mul_nonneg hR (norm_nonneg _))
    dsimp only [M]
    linarith
  refine ⟨M, hM, fun w hw hwR x hx => ?_⟩
  have hwi (i : ι) : w i ≤ R :=
    (Finset.single_le_sum (s := Finset.univ) (fun j _ => hw j) (Finset.mem_univ i)).trans hwR
  have hBsum : ‖∑ i, w i • B i x‖ ≤ M₀ := by
    have he : (∑ i, w i • B i x) =
        P (∑ i, w i • (A i (x : E) + b i)) - ∑ i, w i • P (b i) := by
      simp only [map_sum, map_smul, map_add, smul_add, Finset.sum_add_distrib, add_sub_cancel_right]
      rfl
    rw [he]
    apply (norm_sub_le _ _).trans
    refine add_le_add hx ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
    exact (mul_le_mul_of_nonneg_right (hwi i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (L.norm_orthogonalProjectionOnto_apply_le _) hR)
  have hBi (i : ι) : ‖w i • B i x‖ ≤ C * M₀ :=
    (norm_le_pi_norm (fun i => w i • B i x) i).trans
      ((hC' w hw x).trans (mul_le_mul_of_nonneg_left hBsum hC.le))
  have hAi (i : ι) : ‖w i • A i (x : E)‖ ≤ D i * (C * M₀) := by
    have h := mul_le_mul_of_nonneg_left (hD' i x) (norm_nonneg (w i))
    have he : ‖w i • A i (x : E)‖ ≤ D i * ‖w i • B i x‖ := by
      rw [norm_smul, norm_smul, mul_left_comm (D i)]
      exact h
    exact he.trans (mul_le_mul_of_nonneg_left (hBi i) (hD i).le)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (D i * (C * M₀) + R * ‖b i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [smul_add]
      refine (norm_add_le _ _).trans (add_le_add (hAi i) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_right (hwi i) (norm_nonneg _)
    _ ≤ M := by dsimp only [M]; linarith

private theorem halfspace_set_eq_submodule_of_positive_hull_eq_orthogonal {ι : Type*} [Finite ι]
    (L : Submodule ℝ E) (a : ι → E)
    (ha : (PointedCone.hull ℝ (range a) : Set E) = (Lᗮ : Set E)) :
    {x : E | ∀ i, inner ℝ x (a i) ≤ 0} = (L : Set E) := by
  let : Fintype ι := Fintype.ofFinite ι
  ext x
  constructor
  · intro hx
    have hinner (v : E) (hv : v ∈ Lᗮ) : inner ℝ x v ≤ 0 := by
      have hv' : v ∈ PointedCone.hull ℝ (range a) := by
        change v ∈ (PointedCone.hull ℝ (range a) : Set E)
        rwa [ha]
      obtain ⟨l, hl, he⟩ := mem_pointedCone_hull_range_iff.mp hv'
      rw [← he, inner_sum]
      simp only [real_inner_smul_right]
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hx i)
    change x ∈ L
    rw [← L.orthogonal_orthogonal]
    apply (Lᗮ.mem_orthogonal' _).mpr
    intro v hv
    have h := hinner (-v) (Submodule.neg_mem _ hv)
    rw [inner_neg_right] at h
    exact le_antisymm (hinner v hv) (neg_nonpos.mp h)
  · intro hx i
    have hi : a i ∈ Lᗮ := by
      change a i ∈ (Lᗮ : Set E)
      rw [← ha]
      exact PointedCone.subset_hull (Set.mem_range_self i)
    rw [real_inner_comm, (L.mem_orthogonal' _).mp hi _ hx]

omit [FiniteDimensional ℝ E] in
/-- Convex quadratic inequalities with Abadie's condition at every feasible
point admit a global linear bound in terms of their maximum positive residual. -/
theorem exists_uniform_metric_bound_of_quadraticAbadie {ι : Type*}
    [FiniteDimensional ℝ E] [Fintype ι]
    (A : ι → E →L[ℝ] E) (b : ι → E) (c : ι → ℝ) (hA : ∀ i, (A i).IsPositive)
    (hne : (convexConstraintSet (fun i => quadraticConstraint (A i) (b i) (c i))).Nonempty)
    (hCQ : ∀ x ∈ convexConstraintSet (fun i => quadraticConstraint (A i) (b i) (c i)),
      HasConvexAbadieCQ (fun i => quadraticConstraint (A i) (b i) (c i)) x) :
    ∃ η > (0 : ℝ), ∀ y,
      infDist y (convexConstraintSet (fun i => quadraticConstraint (A i) (b i) (c i))) ≤
        η * maxConstraintResidual (fun i => quadraticConstraint (A i) (b i) (c i)) y := by
  classical
  let g (i : ι) := quadraticConstraint (A i) (b i) (c i)
  let G (x : E) (i : ι) := A i x + b i
  let S := convexConstraintSet g
  have hg (i : ι) : ConvexOn ℝ univ (g i) := convexOn_quadraticConstraint (hA i) (b i) (c i)
  obtain ⟨a, ha⟩ := (intrinsicInterior_nonempty (convex_convexConstraintSet hg)).mpr hne
  have haS := intrinsicInterior_subset ha
  let L := (affineSpan ℝ S).direction
  let P := L.orthogonalProjectionOnto
  let I := {i : ι // g i a = 0}
  let J := {i : ι // ¬ g i a = 0}
  have hflat (i : I) (v : L) : A i.1 (v : E) = 0 ∧ inner ℝ (G a i.1) (v : E) = 0 :=
    quadraticConstraint_flat_on_affine_direction (hA i.1) ha (fun x hx => hx i.1) i.2 v.2
  have horth (i : I) : G a i.1 ∈ Lᗮ :=
    (L.mem_orthogonal' _).mpr fun v hv => (hflat i ⟨v, hv⟩).2
  have hPzero (i : I) : P (G a i.1) = 0 := L.orthogonalProjectionOnto_eq_zero_iff.mpr (horth i)
  have hIhull : (PointedCone.hull ℝ (range fun i : I => G a i.1) : Set E) = (Lᗮ : Set E) := by
    have h := hCQ a haS
    change normalCone (innerₗ E) S a = ↑(PointedCone.hull ℝ (activeConstraintSubgradients g a)) at h
    rw [activeConstraintSubgradients_quadraticConstraint A b c hA] at h
    exact h.symm.trans (normalCone_eq_direction_orthogonal_of_mem_intrinsicInterior ha)
  have hhalf :=
    halfspace_set_eq_submodule_of_positive_hull_eq_orthogonal L (fun i : I => G a i.1) hIhull
  obtain ⟨Hc, hHc, hHc'⟩ := exists_pos_infDist_halfspaces_le (fun i : I => G a i.1)
  have hH (v : E) (r : ℝ) (hr : 0 ≤ r) (hv : ∀ i : I, inner ℝ v (G a i.1) ≤ r) :
      infDist v (L : Set E) ≤ Hc * r := by
    have h := hHc' (fun _ => 0) ⟨0, by simp⟩ v r hr (by simpa only [sub_zero] using hv)
    rwa [hhalf] at h
  let A' (j : J) := (_root_.compression (A j.1).toLinearMap L).toContinuousLinearMap
  let b' (j : J) := P (G a j.1)
  let c' (j : J) := -g j.1 a
  let g' (j : J) := quadraticConstraint (A' j) (b' j) (c' j)
  have hA' (j : J) : (A' j).IsPositive := (hA j.1).compression L
  have hStrict (j : J) : g' j 0 < 0 := by
    have hlt : g j.1 a < 0 := lt_of_le_of_ne (haS _) j.2
    simpa [g', quadraticConstraint, c'] using hlt
  have htranslated (i : ι) (v : L) : g i (a + (v : E)) =
      quadraticConstraint ((_root_.compression (A i).toLinearMap L).toContinuousLinearMap)
        (P (G a i)) (-g i a) v := by
    have h := quadraticConstraint_translate (hA i).isSymmetric (b i) (c i) a (v : E)
    change g i (a + (v : E)) = _ at h
    rw [h]
    simp only [quadraticConstraint]
    have he := _root_.compression.inner_apply (A i).toLinearMap L v v
    have hb := L.inner_orthogonalProjectionOnto_eq_of_mem_right v (G a i)
    change inner ℝ ((_root_.compression (A i).toLinearMap L).toContinuousLinearMap v) v =
      inner ℝ (A i (v : E)) (v : E) at he
    rw [he, hb]
    rfl
  obtain ⟨ξ, hξ, hξ'⟩ := exists_lower_norm_active_quadratic_gradient_of_strict A' b' c' hA' hStrict
  let R := ξ⁻¹
  have hR : 0 ≤ R := inv_nonneg.mpr hξ.le
  obtain ⟨M, hM, hM'⟩ := exists_norm_weighted_affine_le_of_compression
    (fun j : J => A j.1) (fun j => G a j.1) (fun j => hA j.1) L hR
  let η := R + (1 + M) * Hc + 1
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη, metric_bound_of_normalCone_unit_support hg hne hη ?_⟩
  intro z hz u hu hun
  have hza : z - a ∈ L := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hz)
    (subset_affineSpan ℝ S haS)
  let d : L := ⟨z - a, hza⟩
  have had : a + (d : E) = z := by change a + (z - a) = z; abel
  have hdiff (i : ι) : G z i = A i (d : E) + G a i := by
    change A i z + b i = A i (z - a) + (A i a + b i)
    rw [map_sub, ← add_assoc, sub_add_cancel]
  have hIz (i : I) : g i.1 z = 0 := by
    have h := quadraticConstraint_translate (hA i.1).isSymmetric (b i.1) (c i.1) a (d : E)
    change g i.1 (a + (d : E)) = _ at h
    rw [had] at h
    rw [h, quadraticConstraint, (hflat i d).1, inner_zero_left, (hflat i d).2, mul_zero,
      add_zero, zero_sub, neg_neg]
    exact i.2
  have hGI (i : I) : G z i.1 = G a i.1 := by rw [hdiff, (hflat i d).1, zero_add]
  have hCQz := hCQ z hz
  change normalCone (innerₗ E) S z =
    ↑(PointedCone.hull ℝ (activeConstraintSubgradients g z)) at hCQz
  rw [activeConstraintSubgradients_quadraticConstraint A b c hA] at hCQz
  let Iz := {i : ι // g i z = 0}
  obtain ⟨l, hl, hlsum⟩ := mem_pointedCone_hull_range_iff.mp (hCQz ▸ hu)
  change (∀ i : Iz, 0 ≤ l i) at hl
  change (∑ i : Iz, l i • G z i.1) = u at hlsum
  let w (i : ι) := if hi : g i z = 0 then l ⟨i, hi⟩ else 0
  have hw (i : ι) : 0 ≤ w i := by
    by_cases hi : g i z = 0 <;> simp [w, hi, hl]
  have hwz (i : ι) (hi : g i z ≠ 0) : w i = 0 := by simp [w, hi]
  have hwind (i : Iz) : w i.1 = l i := by simp [w, i.2]
  have hsum : (∑ i, w i • G z i) = u := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => g i z = 0) (fun i => w i • G z i)]
    have hS : (∑ i : Iz, w i.1 • G z i.1) = u := by simpa only [hwind] using hlsum
    rw [hS, Finset.sum_eq_zero (fun i _ => by rw [hwz _ i.2, zero_smul]), add_zero]
  let v := ∑ j : J, w j.1 • G z j.1
  let wperp := u - v
  have hsplit : (∑ i : I, w i.1 • G a i.1) + v = u := by
    have he : (∑ i : I, w i.1 • G z i.1) + v = u := by
      simpa only [I, J, v] using
        (Fintype.sum_subtype_add_sum_subtype (fun i => g i a = 0) (fun i => w i • G z i)).trans hsum
    have he' : (∑ i : I, w i.1 • G z i.1) = ∑ i : I, w i.1 • G a i.1 :=
      Finset.sum_congr rfl (fun i _ => by rw [hGI])
    rwa [he'] at he
  have hvP : P v = P u := by
    have he := congrArg P hsplit
    rw [map_add, map_sum, Finset.sum_eq_zero (fun i _ => by rw [map_smul, hPzero, smul_zero]),
      zero_add] at he
    exact he
  have hvPBound : ‖P v‖ ≤ 1 := by
    rw [hvP, ← hun]
    exact L.norm_orthogonalProjectionOnto_apply_le u
  have hperp : wperp ∈ Lᗮ := by
    apply L.orthogonalProjectionOnto_eq_zero_iff.mp
    change P (u - v) = 0
    rw [map_sub, hvP, sub_self]
  have hgj (j : J) : g' j d = g j.1 z := by
    have h := htranslated j.1 d
    rw [had] at h
    exact h.symm
  have hgjGrad (j : J) : gradient (g' j) d = P (G z j.1) := by
    change gradient (quadraticConstraint (A' j) (b' j) (c' j)) d = P (G z j.1)
    rw [(hasGradientAt_quadraticConstraint (hA' j).isSymmetric (b' j) (c' j) d).gradient,
      hdiff, map_add]
    rfl
  let JA := Finset.univ.filter (fun j : J => g' j d = 0)
  have hwInactive (j : J) (hj : j ∉ JA) : w j.1 = 0 := by
    apply hwz
    intro he
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgj j).trans he⟩)
  have hfilter (F : J → E) : (∑ j ∈ JA, w j.1 • F j) = ∑ j, w j.1 • F j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [hwInactive j hj, zero_smul]
  have hfilterR : (∑ j ∈ JA, w j.1) = ∑ j : J, w j.1 :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hwInactive j hj)
  have hfilterL : (∑ j ∈ JA, w j.1 • gradient (g' j) d) = P v := by
    simp only [hgjGrad]
    have he : (∑ j ∈ JA, w j.1 • G z j.1) = v := hfilter fun j => G z j.1
    rw [← he, map_sum]
    exact Finset.sum_congr rfl (fun _ _ => (map_smul P _ _).symm)
  have hweights : (∑ j : J, w j.1) ≤ R := by
    have h := hξ' d (fun j : J => w j.1) (fun j => hw j.1)
    change ξ * (∑ j ∈ JA, w j.1) ≤ ‖∑ j ∈ JA, w j.1 • gradient (g' j) d‖ at h
    rw [hfilterR, hfilterL] at h
    change (∑ j : J, w j.1) ≤ ξ⁻¹
    rw [← one_div]
    exact (le_div_iff₀ hξ).mpr (by rw [mul_comm]; exact h.trans hvPBound)
  have hvBound : ‖v‖ ≤ M := by
    have hvEq : v = ∑ j : J, w j.1 • (A j.1 (d : E) + G a j.1) := by
      simp only [v, hdiff]
    rw [hvEq] at hvPBound ⊢
    exact hM' (fun j : J => w j.1) (fun j => hw j.1) hweights d hvPBound
  have hwBound : ‖wperp‖ ≤ 1 + M :=
    (norm_sub_le u v).trans (add_le_add (le_of_eq hun) hvBound)
  rw [activeConstraintSubgradients_quadraticConstraint A b c hA]
  by_contra! hno
  have hPair (i : ι) (hi : g i z = 0) : inner ℝ (G z i) u ≤ η⁻¹ :=
    (hno _ (mem_range_self (⟨i, hi⟩ : Iz))).le
  have hHoff : infDist u (L : Set E) ≤ Hc * η⁻¹ := by
    apply hH u _ (inv_nonneg.mpr hη.le)
    intro i
    rw [real_inner_comm, ← hGI i]
    exact hPair _ (hIz i)
  have hvU : inner ℝ v u ≤ R * η⁻¹ := by
    rw [show v = ∑ j : J, w j.1 • G z j.1 from rfl, sum_inner]
    simp only [real_inner_smul_left]
    calc
      _ ≤ ∑ j : J, w j.1 * η⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : g j.1 z = 0
        · exact mul_le_mul_of_nonneg_left (hPair _ hj) (hw _)
        · rw [hwz _ hj, zero_mul, zero_mul]
      _ ≤ R * η⁻¹ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hweights (inv_nonneg.mpr hη.le)
  have hwU : inner ℝ wperp u ≤ (1 + M) * (Hc * η⁻¹) := by
    have h0 : inner ℝ wperp (L.starProjection u) = 0 :=
      (L.mem_orthogonal' _).mp hperp _ (L.starProjection_apply_mem u)
    have he : inner ℝ wperp u = inner ℝ wperp (u - L.starProjection u) := by
      rw [inner_sub_right, h0, sub_zero]
    rw [he]
    refine (real_inner_le_norm _ _).trans ?_
    rw [L.norm_sub_starProjection_eq_infDist]
    exact mul_le_mul hwBound hHoff infDist_nonneg (by positivity)
  have hnorm : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hun, one_pow]
  have h := add_le_add hvU hwU
  rw [← inner_add_left, show v + wperp = u by dsimp only [wperp]; abel, hnorm] at h
  have hle : η ≤ R + (1 + M) * Hc := by
    calc
      η = (1 : ℝ) * η := (one_mul _).symm
      _ ≤ (R * η⁻¹ + (1 + M) * (Hc * η⁻¹)) * η := mul_le_mul_of_nonneg_right h hη.le
      _ = R + (1 + M) * Hc := by field_simp
  dsimp only [η] at hle
  linarith

end ConvexAnalysis
