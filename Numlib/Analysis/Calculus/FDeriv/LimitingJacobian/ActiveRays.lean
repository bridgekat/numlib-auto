/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

/-!
# Limiting Jacobian transfer along active smooth rays
-/

open Filter Set Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f D : E → F} {a : E} {U : Set E}

/-- The limiting Jacobian depends only on the domain near its base point. -/
theorem limitingJacobianWithin_eq_univ_of_mem_nhds (hU : U ∈ 𝓝 a) :
    limitingJacobianWithin f U a = limitingJacobianWithin f univ a := by
  apply subset_antisymm
  · rintro A ⟨v, hv, hvlim, hA⟩
    exact ⟨v, fun j ↦ ⟨mem_univ _, (hv j).2⟩, hvlim, hA⟩
  · rintro A ⟨v, hv, hvlim, hA⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hvlim.eventually hU)
    let w (k : ℕ) := v (k + N)
    exact ⟨w, fun k ↦ ⟨hN _ (by omega), (hv _).2⟩,
      hvlim.comp (tendsto_add_atTop_nat N), hA.comp (tendsto_add_atTop_nat N)⟩

private theorem hasFDerivAt_dilation_of_eqOn_open
    (hD : HasBouligandDerivativeAt f D a) {V : Set E} (hV : IsOpen V)
    {A : E →L[ℝ] F} (heq : EqOn D A V) {d : E} (hd : d ∈ V) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt D A (t • d) := by
  let W := (fun v : E ↦ t⁻¹ • v) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.smul continuous_id)
  have hw : t • d ∈ W := by
    change t⁻¹ • (t • d) ∈ V
    simpa only [inv_smul_smul₀ ht.ne'] using hd
  apply A.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hw] with v hv
  change t⁻¹ • v ∈ V at hv
  calc
    D v = t • D (t⁻¹ • v) := by
      rw [← hD.map_nonneg_smul ht.le, smul_inv_smul₀ ht.ne']
    _ = t • A (t⁻¹ • v) := by rw [heq hv]
    _ = A v := by rw [← map_smul, smul_inv_smul₀ ht.ne']

/-- A locally effective smooth piece contributes a limiting Jacobian to the
directional model if it is active arbitrarily close to the base along every ray
in a nonempty open set of directions. -/
theorem IsPiecewiseC1WithOn.limitingJacobianWithin_subset_bouligandDerivative_of_effective_rays
    [Finite ι] [BaireSpace E] {P : ι → E → F} (hf : IsPiecewiseC1WithOn f P U)
    (hU : IsOpen U) (ha : a ∈ U)
    (hrays : ∀ i ∈ locallyEffectivePieces f P U a, ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧
      ∀ d ∈ V, ∃ᶠ t in 𝓝[>] (0 : ℝ), f (a + t • d) = P i (a + t • d)) :
    limitingJacobianWithin f U a ⊆ limitingJacobianWithin (bouligandDerivative f a) univ 0 := by
  have hP (i : ι) : HasFDerivAt (P i) (fderiv ℝ (P i) a) a :=
    ((hf.2 i a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  obtain ⟨hD, -⟩ := hf.hasBouligandDerivativeAt
    (J := fun i x ↦ fderiv ℝ (P i) x) hU ha hP
  rw [hf.limitingJacobianWithin_eq hU ha]
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨V, hV, ⟨d, hd⟩, hVray⟩ := hrays i hi
  let A := fderiv ℝ (P i) a
  have hi' := hf.1.locallyEffectivePieces_subset_activePieces
    (fun j ↦ (hf.2 j).continuousOn) ha hi
  have hbase : f a = P i a := hi'
  have heq : EqOn (bouligandDerivative f a) A V := by
    intro v hv
    have hr := (hVray v hv).mono fun t ht ↦
      show rightLineSlope f a t v = rightLineSlope (P i) a t v by
        simp only [rightLineSlope, ht, hbase]
    exact tendsto_nhds_unique_of_frequently_eq (hasRightLineDerivAt_iff_tendsto.mp (hD.2 v))
      (hasRightLineDerivAt_iff_tendsto.mp ((hP i).hasRightLineDerivAt v)) hr
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have hseq (k : ℕ) : HasFDerivAt (bouligandDerivative f a) A (t k • d) :=
    hasFDerivAt_dilation_of_eqOn_open hD hV heq hd (ht k)
  refine ⟨fun k ↦ t k • d, fun k ↦ ⟨mem_univ _, (hseq k).differentiableAt⟩, ?_, ?_⟩
  · have h : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_smul] using h.smul_const d
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hseq k).fderiv.symm)
