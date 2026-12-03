/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.ConstrainedLineSearch

/-!
# A two-point cycle of the constrained regularized-gap algorithm
-/

open ConvexAnalysis Filter Set Topology
open LineSearch

namespace FacchineiPang.Chapter10

private abbrev cycleInterval : Set ℝ := Icc 0 3
private noncomputable abbrev firstPoint : ℝ := 5 / 4
private noncomputable abbrev secondPoint : ℝ := 17 / 16

private noncomputable def cycleField (t : ℝ) : ℝ := (t - 1)^2 + 1 / 32

private noncomputable def cycleFallback (t : ℝ) : ℝ :=
  if t = secondPoint then firstPoint else 0

private noncomputable def cycleIterate (k : ℕ) : ℝ :=
  if k % 2 = 0 then firstPoint else secondPoint

private noncomputable def cycleMerit : ℝ → ℝ :=
  RegularizedGap.value cycleInterval ((1 : ℝ) • LinearMap.id) cycleField

private theorem cycleField_hasDerivAt (t : ℝ) : HasDerivAt cycleField (2 * (t - 1)) t := by
  unfold cycleField
  simpa [Pi.pow_apply] using
    (((hasDerivAt_id t).sub_const 1).pow 2).add_const (1 / 32)

private theorem cycleMerit_eq (t : ℝ) (ht : t - cycleField t ∈ cycleInterval) :
    cycleMerit t = (cycleField t)^2 / 2 := by
  have hne : cycleInterval.Nonempty := ⟨0, by norm_num [cycleInterval]⟩
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  have hcv : Convex ℝ cycleInterval := convex_Icc _ _
  unfold cycleMerit
  rw [RegularizedGap.value_eq_objective_maximizer hne isClosed_Icc hcv
    (RegularizedGap.isCoercive_smul hI.isCoercive one_pos)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric 1)]
  change RegularizedGap.objective ((1 : ℝ) • LinearMap.id) cycleField t
    (DGap.point hne isClosed_Icc hcv hI.isCoercive one_pos cycleField t) = _
  rw [DGap.point_eq_bestApprox hne isClosed_Icc hcv one_pos]
  change RegularizedGap.objective ((1 : ℝ) • LinearMap.id) cycleField t
    (bestApprox cycleInterval (t - (1 : ℝ)⁻¹ • cycleField t)) = _
  simp only [inv_one, one_smul]
  rw [bestApprox_eq_self_of_mem hcv ht]
  simp only [RegularizedGap.objective, LinearMap.id_apply, Real.inner_apply]
  ring

private theorem cycleMerit_hasDerivAt (t : ℝ) (ht : t - cycleField t ∈ Ioo 0 3) :
    HasDerivAt cycleMerit (cycleField t * (2 * (t - 1))) t := by
  have h := ((cycleField_hasDerivAt t).pow 2).div_const 2
  have h' : HasDerivAt (fun z => (cycleField z) ^ 2 / 2)
      (cycleField t * (2 * (t - 1))) t := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  have hF : Continuous (fun s => s - cycleField s) := by unfold cycleField; fun_prop
  filter_upwards [hF.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with z hz
  exact cycleMerit_eq z ⟨hz.1.le, hz.2.le⟩

private theorem cycle_first_proj : firstPoint - cycleField firstPoint ∈ Ioo (0 : ℝ) 3 := by
  norm_num [firstPoint, cycleField]

private theorem cycle_second_proj : secondPoint - cycleField secondPoint ∈ Ioo (0 : ℝ) 3 := by
  norm_num [secondPoint, cycleField]

private theorem cycle_nonstationary (t : ℝ) (ht : 0 < t)
    (hproj : t - cycleField t ∈ Ioo 0 3) (hgrad : 0 < cycleField t * (2 * (t - 1))) :
    ¬ RegularizedGap.IsStationary cycleInterval ((1 : ℝ) • LinearMap.id) cycleField t := by
  intro hst
  have hsign := (isVariationalInequalitySolution_zero_zero_iff.mp hst).2 0 (by simp [cycleInterval])
  change 0 ≤ inner ℝ (gradient cycleMerit t) (0 - t) at hsign
  rw [gradient_eq_deriv', (cycleMerit_hasDerivAt t hproj).deriv, Real.inner_apply] at hsign
  exact (not_le_of_gt (mul_neg_of_pos_of_neg hgrad (sub_neg.mpr ht))) hsign

private theorem cycle_first_nonstationary :
    ¬ RegularizedGap.IsStationary cycleInterval ((1 : ℝ) • LinearMap.id) cycleField firstPoint :=
  cycle_nonstationary firstPoint (by norm_num [firstPoint]) cycle_first_proj
    (by norm_num [firstPoint, cycleField])

private theorem cycle_second_nonstationary :
    ¬ RegularizedGap.IsStationary cycleInterval ((1 : ℝ) • LinearMap.id) cycleField secondPoint :=
  cycle_nonstationary secondPoint (by norm_num [secondPoint]) cycle_second_proj
    (by norm_num [secondPoint, cycleField])

private theorem cycle_linearized (t z : ℝ) :
    DGap.linearizedField cycleField t z = cycleField t + (2 * (t - 1)) * (z - t) := by
  rw [DGap.linearizedField, fderiv_eq_smul_deriv, (cycleField_hasDerivAt t).deriv, smul_eq_mul]
  ring

private theorem cycle_first_subproblem :
    IsVariationalInequalitySolution (DGap.linearizedField cycleField firstPoint)
      0 0 cycleInterval secondPoint := by
  refine isVariationalInequalitySolution_zero_zero_iff.mpr
    ⟨by norm_num [cycleInterval, secondPoint], fun z _ => ?_⟩
  rw [cycle_linearized]
  norm_num [firstPoint, secondPoint, cycleField]

private theorem cycle_second_subproblem :
    IsVariationalInequalitySolution (DGap.linearizedField cycleField secondPoint)
      0 0 cycleInterval (25 / 32) := by
  refine isVariationalInequalitySolution_zero_zero_iff.mpr
    ⟨by norm_num [cycleInterval], fun z _ => ?_⟩
  rw [cycle_linearized]
  norm_num [secondPoint, cycleField]

private theorem cycle_merit_first_value : cycleMerit firstPoint = (3 / 32 : ℝ) ^ 2 / 2 := by
  rw [cycleMerit_eq firstPoint ⟨cycle_first_proj.1.le, cycle_first_proj.2.le⟩]
  norm_num [cycleField, firstPoint]

private theorem cycle_merit_second_value : cycleMerit secondPoint = (9 / 256 : ℝ) ^ 2 / 2 := by
  rw [cycleMerit_eq secondPoint ⟨cycle_second_proj.1.le, cycle_second_proj.2.le⟩]
  norm_num [cycleField, secondPoint]

private theorem cycle_deriv_first (d : ℝ) :
    fderiv ℝ cycleMerit firstPoint d = d * (3 / 64 : ℝ) := by
  rw [fderiv_eq_smul_deriv, smul_eq_mul, (cycleMerit_hasDerivAt firstPoint cycle_first_proj).deriv]
  norm_num [cycleField, firstPoint]

private theorem cycle_deriv_second (d : ℝ) :
    fderiv ℝ cycleMerit secondPoint d = d * (9 / 2048 : ℝ) := by
  rw [fderiv_eq_smul_deriv, smul_eq_mul,
    (cycleMerit_hasDerivAt secondPoint cycle_second_proj).deriv]
  norm_num [cycleField, secondPoint]

private theorem cycle_run :
    RegularizedGap.ConstrainedNewtonLineSearchRun cycleInterval cycleField cycleFallback
      1 (1 / 4) 3 (1 / 4) cycleIterate (fun _ => secondPoint - firstPoint)
      (fun _ => 0) (fun k => decide (k % 2 = 0)) := by
  have hnext (k : ℕ) : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · unfold cycleIterate
    split <;> norm_num [cycleInterval, firstPoint, secondPoint]
  · unfold cycleIterate
    split
    · exact cycle_first_nonstationary
    · exact cycle_second_nonstationary
  · have hk' : k % 2 ≠ 0 := by simpa using hk
    simp only [cycleIterate, ite_eq_right hk', ite_eq_left ((hnext k).mpr hk')]
    refine ⟨by simp [cycleFallback], Or.inr ⟨25 / 32, cycle_second_subproblem, ?_⟩⟩
    change ¬ (1 / 4 : ℝ) * ‖25 / 32 - secondPoint‖ ^ ((3 : ℕ) : ℝ) ≤
      -fderiv ℝ cycleMerit secondPoint (25 / 32 - secondPoint)
    rw [cycle_deriv_second, Real.rpow_natCast]
    norm_num [secondPoint, Real.norm_eq_abs]
  · have hk' : k % 2 = 0 := by simpa using hk
    have hn : ¬ ((k + 1) % 2 = 0) := fun he => (hnext k).mp he hk'
    simp only [cycleIterate, ite_eq_left hk', ite_eq_right hn]
    have hsum : firstPoint + (secondPoint - firstPoint) = secondPoint := by ring
    refine ⟨by rw [hsum]; exact cycle_first_subproblem, ?_, ?_, ?_⟩
    · change (1 / 4 : ℝ) * ‖secondPoint - firstPoint‖ ^ ((3 : ℕ) : ℝ) ≤
        -fderiv ℝ cycleMerit firstPoint (secondPoint - firstPoint)
      rw [cycle_deriv_first, Real.rpow_natCast]
      norm_num [firstPoint, secondPoint, Real.norm_eq_abs]
    · refine ⟨?_, fun _ _ => Nat.zero_le _⟩
      change cycleMerit (firstPoint + dyadicStep 0 • (secondPoint - firstPoint)) ≤
        cycleMerit firstPoint - min ((1 / 4 : ℝ) * dyadicStep 0 *
          (-fderiv ℝ cycleMerit firstPoint (secondPoint - firstPoint)))
          ((1 - 1 / 4) * cycleMerit firstPoint)
      rw [show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul, hsum,
        cycle_deriv_first, cycle_merit_first_value, cycle_merit_second_value]
      norm_num [firstPoint, secondPoint]
    · rw [show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul, hsum]

private theorem cycleFallback_orbit (t : ℝ) :
    Tendsto (fun k => (cycleFallback^[k]) t) atTop (𝓝 0) := by
  have hfix : cycleFallback 0 = 0 := by norm_num [cycleFallback, secondPoint]
  have htwo : cycleFallback (cycleFallback t) = 0 := by
    by_cases h : t = secondPoint
    · rw [h]
      norm_num [cycleFallback, firstPoint, secondPoint]
    · rw [show cycleFallback t = 0 from ite_eq_right h]
      exact hfix
  have htail (j : ℕ) : (cycleFallback^[2 + j]) t = 0 := by
    induction j with
    | zero =>
      change (cycleFallback^[1 + 1]) t = 0
      rw [Function.iterate_succ_apply', show (1 : ℕ) = 0 + 1 by decide,
        Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact htwo
    | succ j ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hfix]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (htail j).symm

private theorem cycle_stationary_zero :
    RegularizedGap.IsStationary cycleInterval ((1 : ℝ) • LinearMap.id) cycleField 0 := by
  have hne : cycleInterval.Nonempty := ⟨0, by simp [cycleInterval]⟩
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  apply RegularizedGap.isStationary_of_isSolution hne isClosed_Icc (convex_Icc _ _)
    (RegularizedGap.isCoercive_smul hI.isCoercive one_pos)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric 1)
    (cycleField_hasDerivAt 0).hasFDerivAt
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨by norm_num [cycleInterval], ?_⟩
  intro z hz
  simp only [sub_zero, Real.inner_apply]
  exact mul_nonneg (by norm_num [cycleField]) hz.1

private theorem cycle_first_adjoint_criterion :
    let T := RegularizedGap.pairCone cycleInterval (cycleField firstPoint) firstPoint
      (bestApprox cycleInterval (DGap.projectedInput cycleField 1 firstPoint))
    ∀ v ∈ T, -(fderiv ℝ cycleField firstPoint).adjoint v ∈ PointedCone.dual (innerₗ ℝ) T →
      inner ℝ (cycleField firstPoint) v = 0 := by
  let q := DGap.projectedInput cycleField 1 firstPoint
  have hq : q = (37 / 32 : ℝ) := by
    norm_num [q, DGap.projectedInput, cycleField, firstPoint]
  have hcv : Convex ℝ cycleInterval := convex_Icc _ _
  have hqK : q ∈ cycleInterval := by norm_num [hq, cycleInterval]
  have hpoint := bestApprox_eq_self_of_mem hcv hqK
  let T := RegularizedGap.pairCone cycleInterval (cycleField firstPoint) firstPoint q
  have hneg : (-1 : ℝ) ∈ T := by
    refine ⟨?_, ?_, ?_⟩
    · have h₁ : firstPoint ∈ cycleInterval := by norm_num [firstPoint, cycleInterval]
      have h₂ : firstPoint - 1 ∈ cycleInterval := by norm_num [firstPoint, cycleInterval]
      have he := sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset h₁ h₂)
      convert he using 1
      ring
    · have h₂ : q + 1 ∈ cycleInterval := by norm_num [hq, cycleInterval]
      have he := sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hqK h₂)
      convert he using 1
      ring
    · norm_num [cycleField, firstPoint, Real.inner_apply]
  have hD : fderiv ℝ cycleField firstPoint (-1) = (-1 / 2 : ℝ) := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, (cycleField_hasDerivAt firstPoint).deriv]
    norm_num [firstPoint]
  change ∀ v ∈ RegularizedGap.pairCone cycleInterval (cycleField firstPoint) firstPoint
      (bestApprox cycleInterval q),
    -(fderiv ℝ cycleField firstPoint).adjoint v ∈ PointedCone.dual (innerₗ ℝ)
      (RegularizedGap.pairCone cycleInterval (cycleField firstPoint) firstPoint
        (bestApprox cycleInterval q)) → inner ℝ (cycleField firstPoint) v = 0
  rw [hpoint]
  intro v hv hdual
  have hupper := hv.2.2
  rw [Real.inner_apply] at hupper
  norm_num [cycleField, firstPoint] at hupper
  have hlower := PointedCone.mem_dual.mp hdual hneg
  change 0 ≤ inner ℝ (-1 : ℝ) (-(fderiv ℝ cycleField firstPoint).adjoint v) at hlower
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hD, Real.inner_apply] at hlower
  have hvzero : v = 0 := by linarith only [hupper, hlower]
  simp [hvzero]

private theorem cycle_first_not_solution :
    ¬ IsVariationalInequalitySolution cycleField 0 0 cycleInterval firstPoint := by
  intro h
  have he := (isVariationalInequalitySolution_zero_zero_iff.mp h).2 0 (by simp [cycleInterval])
  norm_num [cycleField, firstPoint, Real.inner_apply] at he

private theorem cycle_subsequences (k : ℕ) :
    cycleIterate (2 * k) = firstPoint ∧ cycleIterate (2 * k + 1) = secondPoint := by
  have h₁ : (2 * k) % 2 = 0 := by omega
  have h₂ : (2 * k + 1) % 2 ≠ 0 := by omega
  exact ⟨ite_eq_left h₁, ite_eq_right h₂⟩

private theorem cycle_cluster_first :
    MapClusterPt firstPoint atTop cycleIterate := by
  have hη : StrictMono (fun k : ℕ => 2 * k) := strictMono_nat_of_lt_succ fun k => by omega
  have h : Tendsto (fun k => cycleIterate (2 * k)) atTop (𝓝 firstPoint) :=
    tendsto_const_nhds.congr (fun k => (cycle_subsequences k).1.symm)
  exact MapClusterPt.of_comp hη.tendsto_atTop h.mapClusterPt

private theorem cycle_cluster_second :
    MapClusterPt secondPoint atTop cycleIterate := by
  have hη : StrictMono (fun k : ℕ => 2 * k + 1) := strictMono_nat_of_lt_succ fun k => by omega
  have h : Tendsto (fun k => cycleIterate (2 * k + 1)) atTop (𝓝 secondPoint) :=
    tendsto_const_nhds.congr (fun k => (cycle_subsequences k).2.symm)
  exact MapClusterPt.of_comp hη.tendsto_atTop h.mapClusterPt

private theorem cycle_clusters {z : ℝ} (hz : MapClusterPt z atTop cycleIterate) :
    z = firstPoint ∨ z = secondPoint := by
  obtain ⟨η, _, hη⟩ := hz.tendsto_subseq
  have hclosed : IsClosed ({firstPoint, secondPoint} : Set ℝ) :=
    (Set.finite_singleton secondPoint).insert firstPoint |>.isClosed
  have hz' := hclosed.mem_of_tendsto hη (Eventually.of_forall fun k => by
    change cycleIterate (η k) ∈ ({firstPoint, secondPoint} : Set ℝ)
    unfold cycleIterate
    split <;> simp)
  simpa only [mem_insert_iff, mem_singleton_iff] using hz'

/-- The conclusions of **Theorem 10.4.24(a–c)** of [facchinei2003finite] fail for
the stipulated pure-orbit fallback. The pure fallback always reaches a stationary
point, while the hybrid revisits two distinct nonstationary points in alternation.
The first cluster point passes the adjoint test (10.2.7) and fails the VI. -/
theorem theorem_10_4_24_abc_counterexample :
    ∃ (F M : ℝ → ℝ) (x d : ℕ → ℝ) (i : ℕ → ℕ) (u : ℕ → Bool),
      ContDiff ℝ 1 F ∧
      MapsTo M (Icc 0 3) (Icc 0 3) ∧
      (∀ z ∈ Icc (0 : ℝ) 3, Tendsto (fun k => (M^[k]) z) atTop (𝓝 0)) ∧
      RegularizedGap.IsStationary (Icc 0 3) ((1 : ℝ) • LinearMap.id) F 0 ∧
      RegularizedGap.ConstrainedNewtonLineSearchRun (Icc 0 3) F M 1 (1 / 4) 3 (1 / 4) x d i u ∧
      (∀ k, x (2 * k) = (5 / 4 : ℝ) ∧ x (2 * k + 1) = (17 / 16 : ℝ)) ∧
      MapClusterPt (5 / 4 : ℝ) atTop x ∧
      (∃ r > (0 : ℝ), ∀ z, dist z (5 / 4 : ℝ) < r → MapClusterPt z atTop x → z = 5 / 4) ∧
      ¬ Tendsto x atTop (𝓝 (5 / 4 : ℝ)) ∧
      (∀ z, MapClusterPt z atTop x →
        (z = (5 / 4 : ℝ) ∨ z = (17 / 16 : ℝ)) ∧
        ¬ RegularizedGap.IsStationary (Icc 0 3) ((1 : ℝ) • LinearMap.id) F z) ∧
      (let a : ℝ := 5 / 4
       let T := RegularizedGap.pairCone (Icc 0 3) (F a) a
         (bestApprox (Icc 0 3) (DGap.projectedInput F 1 a))
       (∀ v ∈ T, -(fderiv ℝ F a).adjoint v ∈ PointedCone.dual (innerₗ ℝ) T →
          inner ℝ (F a) v = 0) ∧ ¬ IsVariationalInequalitySolution F 0 0 (Icc 0 3) a) := by
  refine ⟨cycleField, cycleFallback, cycleIterate, fun _ => secondPoint - firstPoint,
    fun _ => 0, fun k => decide (k % 2 = 0), ?_, ?_, fun z _ => cycleFallback_orbit z,
    cycle_stationary_zero, cycle_run, cycle_subsequences, cycle_cluster_first, ?_, ?_, ?_,
    ⟨cycle_first_adjoint_criterion, cycle_first_not_solution⟩⟩
  · unfold cycleField
    fun_prop
  · intro z _
    unfold cycleFallback
    split <;> norm_num [firstPoint]
  · refine ⟨1 / 8, by norm_num, fun z hz hclus => ?_⟩
    rcases cycle_clusters hclus with h | h
    · exact h
    · rw [h] at hz
      norm_num [Real.dist_eq, firstPoint, secondPoint, abs_of_neg] at hz
  · intro h
    obtain ⟨η, hη, hlim⟩ := cycle_cluster_second.tendsto_subseq
    have he := tendsto_nhds_unique (h.comp hη.tendsto_atTop) hlim
    norm_num [firstPoint, secondPoint] at he
  · intro z hz
    rcases cycle_clusters hz with h | h
    · subst z
      exact ⟨Or.inl rfl, cycle_first_nonstationary⟩
    · subst z
      exact ⟨Or.inr rfl, cycle_second_nonstationary⟩

end FacchineiPang.Chapter10
