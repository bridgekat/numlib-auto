/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementStability

/-!
# Compact families of normalized Stokes macroelements

The normalized geometry and the coefficient unit sphere form a compact
parameter space. The pressure mean constraint can vary continuously with
the geometry. Minimizing the divergence dual norm on the closed gauged
part of this space gives the uniform constant used in Lemma 3.7 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {J P X : Type*} [TopologicalSpace J] [T2Space J]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X]

section CompactGauge

variable [NormedSpace ℝ X]

/-- A continuous family of divergence rows on a compact normalized geometry
has a common positive lower bound when its kernel meets each pressure
mean-zero space only at zero. The mean row may vary with the patch geometry. -/
theorem compactPressureGauge_uniform_dualNorm
    (K : Set J) (hK : IsCompact K) (g : J → P →L[ℝ] ℝ)
    (B : J → P →L[ℝ] X →L[ℝ] ℝ) (hg : ContinuousOn g K) (hB : ContinuousOn B K)
    (hstable : ∀ j ∈ K, ∀ q, g j q = 0 → B j q = 0 → q = 0) :
    ∃ γ > 0, ∀ j ∈ K, ∀ q, g j q = 0 → γ * ‖q‖ ≤ ‖B j q‖ := by
  let _ : ProperSpace P := FiniteDimensional.proper ℝ P
  let S := K ×ˢ Metric.sphere (0 : P) 1
  let G : J × P → ℝ := fun x => g x.1 x.2
  let F : J × P → ℝ := fun x => ‖B x.1 x.2‖
  let A := S ∩ G ⁻¹' {0}
  have hS : IsCompact S := hK.prod (isCompact_sphere (0 : P) 1)
  have hmaps : MapsTo Prod.fst S K := fun _ h => h.1
  have hG : ContinuousOn G S :=
    (hg.comp continuous_fst.continuousOn hmaps).clm_apply continuous_snd.continuousOn
  have hF : ContinuousOn F S :=
    ((hB.comp continuous_fst.continuousOn hmaps).clm_apply continuous_snd.continuousOn).norm
  have hA : IsCompact A := hS.of_isClosed_subset
    (hG.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨γ, hγ, hbound⟩ := hA.exists_forall_le' (hF.mono inter_subset_left) (fun x hx => by
    have hxnorm : ‖x.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx.1.2
    have hx0 : G x = 0 := hx.2
    exact norm_pos_iff.mpr fun he => by
      rw [hstable x.1 hx.1.1 x.2 hx0 he, norm_zero] at hxnorm
      exact zero_ne_one hxnorm)
  refine ⟨γ, hγ, fun j hj q hq => ?_⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let q' := ‖q‖⁻¹ • q
  have hq' : ‖q'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have hm : (j, q') ∈ A := by
    refine ⟨⟨hj, ?_⟩, ?_⟩
    · simpa only [Metric.mem_sphere, dist_zero_right] using hq'
    · change g j q' = 0
      rw [map_smul, hq, smul_zero]
  have h := hbound (j, q') hm
  change γ ≤ ‖B j q'‖ at h
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
    ← div_eq_inv_mul, le_div_iff₀ hnorm] at h
  exact h

end CompactGauge

section Physical

variable [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {d : ℕ}

/-- **Lemma 3.7** of [elman2014finite] for a compact normalized family with
continuous coefficient rows for the pressure mean and velocity–pressure pairing.
The pressure mass and velocity gradient norms have common upper bounds in these
coordinates. Stability at every parameter gives the uniform physical local test. -/
theorem macroelementStability_uniform_localDivergenceTest_of_compact
    (K : Set J) (hK : IsCompact K) (D : J → Opens (FlowSpace d))
    [∀ j, IsFiniteMeasure (volume.restrict (D j : Set (FlowSpace d)))]
    (Vj : ∀ j, Submodule ℝ (StokesVelocity (D j)))
    (Qj : ∀ j, Submodule ℝ (StokesPressure (D j)))
    (velocity : ∀ j, X ≃ₗ[ℝ] Vj j) (pressure : ∀ j, P ≃ₗ[ℝ] Qj j)
    (g : J → P →L[ℝ] ℝ) (B : J → P →L[ℝ] X →L[ℝ] ℝ)
    (hg : ContinuousOn g K) (hB : ContinuousOn B K)
    (hstable : ∀ j ∈ K, macroelementStability (D j) (Vj j) (Qj j))
    (hgauge : ∀ j ∈ K, ∀ p, g j p = 0 ↔
      (pressure j p : StokesPressure (D j)) ∈ stokesMeanZeroPressure (D j))
    (hpair : ∀ j ∈ K, ∀ p v, B j p v =
      stokesPressureForm (D j) (pressure j p : StokesPressure (D j)) (velocity j v))
    {Cₚ Cᵥ : ℝ} (hCₚ : 0 < Cₚ) (hCᵥ : 0 < Cᵥ)
    (hpressure : ∀ j ∈ K, ∀ p, ‖pressure j p‖ ≤ Cₚ * ‖p‖)
    (hvelocity : ∀ j ∈ K, ∀ v,
      stokesVelocityGradientNorm (velocity j v : StokesVelocity (D j)) ≤ Cᵥ * ‖v‖) :
    ∃ β > 0, ∀ j ∈ K, ∀ q : ↥(Qj j ⊓ stokesMeanZeroPressure (D j)), ∃ v : Vj j,
      stokesVelocityGradientNorm (v : StokesVelocity (D j)) ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ stokesPressureForm (D j) (q : StokesPressure (D j)) v := by
  let _ : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hker (j : J) (hj : j ∈ K) (p : P) (hgp : g j p = 0) (hBp : B j p = 0) : p = 0 := by
    let Q := StokesPressure (D j)
    let u : Q := pressure j p
    have hpv (v : Vj j) : stokesPressureForm (D j) u v = 0 := by
      obtain ⟨v, rfl⟩ := (velocity j).surjective v
      rw [← hpair j hj p, hBp, zero_apply]
    obtain ⟨c, hc⟩ := (macroelementStability_iff (D j) (Vj j) (Qj j)).mp (hstable j hj) u
      |>.mp ⟨(pressure j p).property, hpv⟩
    have ho := (mem_stokesMeanZeroPressure_iff_inner (D j) u).mp ((hgauge j hj p).mp hgp)
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at ho
    have hu : u = 0 := by
      rcases mul_eq_zero.mp ho with rfl | h
      · rw [← hc, zero_smul]
      · have he : stokesConstantPressure (D j) = 0 := norm_eq_zero.mp
          ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h)
        rw [← hc, he, smul_zero]
    apply (pressure j).injective
    rw [map_zero]
    exact Subtype.ext hu
  obtain ⟨γ, hγ, hdir⟩ := compactPressureGauge_uniform_dualNorm K hK g B hg hB hker
  refine ⟨γ / (Cᵥ * Cₚ), by positivity, fun j hj q => ?_⟩
  by_cases hq0 : q = 0
  · refine ⟨0, ?_, by simp [hq0]⟩
    exact (stokesVelocityGradientNorm_le _).trans_eq (by simp [hq0])
  let u : Qj j := ⟨q.val, q.property.1⟩
  let p := (pressure j).symm u
  have hpu : pressure j p = u := (pressure j).apply_symm_apply u
  have hp : g j p = 0 := (hgauge j hj p).mpr (by rw [hpu]; exact q.property.2)
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hpq : ‖q‖ ≤ Cₚ * ‖p‖ := by
    have h := hpressure j hj p
    rwa [hpu] at h
  have hgas : γ * ‖q‖ ≤ Cₚ * ‖B j p‖ := by
    calc
      _ ≤ γ * (Cₚ * ‖p‖) := mul_le_mul_of_nonneg_left hpq hγ.le
      _ = Cₚ * (γ * ‖p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdir j hj p hp) hCₚ.le
  let w : X := (InnerProductSpace.toDual ℝ X).symm (B j p)
  have hw : ‖w‖ = ‖B j p‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map _
  have hwpos : 0 < ‖w‖ := by
    by_contra! h
    rw [← hw] at hgas
    exact (mul_pos hγ hqn).not_ge (hgas.trans (mul_nonpos_of_nonneg_of_nonpos hCₚ.le h))
  have hwB : B j p w = ‖w‖ ^ 2 := by
    calc
      _ = InnerProductSpace.toDual ℝ X w w :=
        DFunLike.congr_fun ((InnerProductSpace.toDual ℝ X).apply_symm_apply (B j p)).symm w
      _ = _ := real_inner_self_eq_norm_sq w
  let a := ‖q‖ / (Cᵥ * ‖w‖)
  have ha : 0 ≤ a := div_nonneg hqn.le (mul_pos hCᵥ hwpos).le
  refine ⟨velocity j (a • w), ?_, ?_⟩
  · refine (hvelocity j hj (a • w)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg ha]
    dsimp only [a]
    field_simp
  · have h := hpair j hj p (a • w)
    rw [hpu] at h
    change B j p (a • w) = stokesPressureForm (D j) q.val (velocity j (a • w)) at h
    rw [← h, map_smul, smul_eq_mul, hwB]
    have hrow : a * ‖w‖ ^ 2 = ‖q‖ * ‖w‖ / Cᵥ := by
      dsimp only [a]
      field_simp
    rw [hrow]
    rw [← hw] at hgas
    have ht : γ * ‖q‖ / Cₚ ≤ ‖w‖ :=
      (div_le_iff₀ hCₚ).mpr (hgas.trans_eq (mul_comm _ _))
    calc
      _ = (γ * ‖q‖ / Cₚ * ‖q‖) / Cᵥ := by field_simp
      _ ≤ (‖w‖ * ‖q‖) / Cᵥ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hqn.le) hCᵥ.le
      _ = _ := by rw [mul_comm ‖w‖]

end Physical


end
end ElmanSilvesterWathen.Chapter03
