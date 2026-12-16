/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-!
# Elman, Silvester and Wathen, Chapter 3: Local enclosed Stokes macroelement stability

This module accompanies Chapter 3 of [elman2014finite]. The local enclosed Stokes macroelement is
stable when the transpose pressure kernel consists exactly of the physical constant pressures. The
velocity and pressure subspaces are those of the local enclosed problem.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {d : ℕ} (M : Opens (FlowSpace d))
variable [IsFiniteMeasure (volume.restrict (M : Set (FlowSpace d)))]

/-- The local enclosed Stokes macroelement is stable when the transpose
pressure kernel consists exactly of the physical constant pressures. The
velocity and pressure subspaces are those of the local enclosed problem. -/
def macroelementStability (X : Submodule ℝ (StokesVelocity M))
    (Q : Submodule ℝ (StokesPressure M)) : Prop :=
  (discretePressureKernel M X Q).map Q.subtype = ℝ ∙ stokesConstantPressure M

/-- The local kernel criterion in its pointwise form, allowing the constant
pressure to be identified in the ambient $L^2$ space. -/
theorem macroelementStability_iff (X : Submodule ℝ (StokesVelocity M))
    (Q : Submodule ℝ (StokesPressure M)) :
    macroelementStability M X Q ↔
      ∀ p : StokesPressure M,
        (p ∈ Q ∧ ∀ v : X, stokesPressureForm M p v = 0) ↔
          ∃ c : ℝ, c • stokesConstantPressure M = p := by
  have hker (p : StokesPressure M) :
      p ∈ (discretePressureKernel M X Q).map Q.subtype ↔
        p ∈ Q ∧ ∀ v : X, stokesPressureForm M p v = 0 := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, (mem_discretePressureKernel_iff M q).1 hq⟩
    · rintro ⟨hp, htest⟩
      exact ⟨⟨p, hp⟩, (mem_discretePressureKernel_iff M ⟨p, hp⟩).2 htest, rfl⟩
  unfold macroelementStability
  constructor
  · intro h p
    rw [← hker, h, Submodule.mem_span_singleton]
  · intro h
    apply Submodule.ext
    intro p
    rw [hker, h, Submodule.mem_span_singleton]

set_option maxHeartbeats 3000000 in
-- Both the velocity Riesz map and pressure gauge use the Sobolev product space.
/-- A stable finite-dimensional macroelement supplies the local test in
(3.121)–(3.122). The constant here is for the fixed physical patch. -/
theorem macroelementStability_exists_localDivergenceTest
    (X : Submodule ℝ (StokesVelocity M)) [FiniteDimensional ℝ X]
    (Q : Submodule ℝ (StokesPressure M)) [FiniteDimensional ℝ Q]
    (hstable : macroelementStability M X Q) :
    ∃ β > 0, ∀ q : ↥(Q ⊓ stokesMeanZeroPressure M), ∃ v : X,
      stokesVelocityGradientNorm (v : StokesVelocity M) ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ stokesPressureForm M (q : StokesPressure M) v := by
  let Q₀ := Q ⊓ stokesMeanZeroPressure M
  let : FiniteDimensional ℝ Q₀ := Submodule.finiteDimensional_of_le
    (show Q₀ ≤ Q from inf_le_left)
  let F : Q₀ →L[ℝ] X →L[ℝ] ℝ :=
    (stokesPressureForm M).bilinearComp Q₀.subtypeL X.subtypeL
  have hinj : LinearMap.ker F.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨c, hc⟩ := (macroelementStability_iff M X Q).1 hstable (q : StokesPressure M)
      |>.mp ⟨q.property.1, fun v => DFunLike.congr_fun hq v⟩
    have horth : ⟪stokesConstantPressure M, (q : StokesPressure M)⟫_ℝ = 0 :=
      (mem_stokesMeanZeroPressure_iff_inner M _).mp q.property.2
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at horth
    apply Subtype.ext
    rw [← hc]
    rcases mul_eq_zero.mp horth with rfl | hz
    · exact zero_smul ℝ _
    · have hone : stokesConstantPressure M = 0 :=
        norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)
      rw [hone, smul_zero]
      rfl
  obtain ⟨K, hK, hanti⟩ := F.toLinearMap.exists_antilipschitzWith hinj
  let β := ((K : ℝ) + 1)⁻¹
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ, fun q => ?_⟩
  by_cases hq : q = 0
  · refine ⟨0, ?_, by simp [hq]⟩
    exact (stokesVelocityGradientNorm_le (0 : StokesVelocity M)).trans_eq (by simp [hq])
  have hnorm : ‖q‖ ≤ (K : ℝ) * ‖F q‖ :=
    ZeroHomClass.bound_of_antilipschitz F.toLinearMap hanti q
  have hF : F q ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hnorm
    exact hq (norm_eq_zero.mp (hnorm.antisymm (norm_nonneg _)))
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let w := (InnerProductSpace.toDual ℝ X).symm (F q)
  have hw : ‖w‖ = ‖F q‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map _
  have hwpos : 0 < ‖w‖ := hw ▸ norm_pos_iff.mpr hF
  have hwF : F q w = ‖w‖ ^ 2 := by
    calc
      _ = InnerProductSpace.toDual ℝ X w w :=
        DFunLike.congr_fun ((InnerProductSpace.toDual ℝ X).apply_symm_apply (F q)).symm w
      _ = _ := real_inner_self_eq_norm_sq w
  let v := (‖q‖ / ‖w‖) • w
  have hv : ‖v‖ = ‖q‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hwpos.le),
      div_mul_cancel₀ _ hwpos.ne']
  refine ⟨v, (stokesVelocityGradientNorm_le _).trans hv.le, ?_⟩
  have hβq : β * ‖q‖ ≤ ‖w‖ := by
    rw [show β * ‖q‖ = ‖q‖ / ((K : ℝ) + 1) by simp [β, div_eq_inv_mul],
      div_le_iff₀ (by positivity)]
    rw [← hw] at hnorm
    nlinarith only [hnorm, norm_nonneg w]
  change β * ‖q‖ ^ 2 ≤ F q v
  rw [show F q v = ‖q‖ * ‖w‖ by
    dsimp only [v]
    rw [map_smul, hwF, smul_eq_mul, pow_two, ← mul_assoc, div_mul_cancel₀ _ hwpos.ne']]
  nlinarith only [mul_le_mul_of_nonneg_right hβq (norm_nonneg q)]

set_option maxHeartbeats 3000000 in
-- The reference patch and each physical patch have separate Sobolev instances.
/-- **Lemma 3.7** of [elman2014finite], in a normalized reference
form. If the normalized pressure map preserves the volume norm, the
velocity map contracts the gradient norm and the pairing scales by a
uniformly positive factor, a stable reference patch gives one positive
constant for the entire family. -/
theorem macroelementStability_uniform_localDivergenceTest_of_reference
    (X : Submodule ℝ (StokesVelocity M)) [FiniteDimensional ℝ X]
    (Q : Submodule ℝ (StokesPressure M)) [FiniteDimensional ℝ Q]
    (hstable : macroelementStability M X Q)
    {J : Type*} (D : J → Opens (FlowSpace d))
    [∀ j, IsFiniteMeasure (volume.restrict (D j : Set (FlowSpace d)))]
    (Xj : ∀ j, Submodule ℝ (StokesVelocity (D j)))
    (Qj : ∀ j, Submodule ℝ (StokesPressure (D j)))
    (pull : ∀ j, ↥(Qj j ⊓ stokesMeanZeroPressure (D j)) →
      ↥(Q ⊓ stokesMeanZeroPressure M))
    (push : ∀ j, X → Xj j)
    {s : ℝ} (hs : 0 < s) (scale : J → ℝ) (hscale : ∀ j, s ≤ scale j)
    (hP : ∀ j q, ‖pull j q‖ = ‖q‖)
    (hX : ∀ j (v : X), stokesVelocityGradientNorm (push j v : StokesVelocity (D j)) ≤
      stokesVelocityGradientNorm (v : StokesVelocity M))
    (hB : ∀ j (q : ↥(Qj j ⊓ stokesMeanZeroPressure (D j))) (v : X),
      stokesPressureForm (D j) (q : StokesPressure (D j)) (push j v) =
        scale j * stokesPressureForm M (pull j q : StokesPressure M) v) :
    ∃ β > 0, ∀ j (q : ↥(Qj j ⊓ stokesMeanZeroPressure (D j))), ∃ v : Xj j,
      stokesVelocityGradientNorm (v : StokesVelocity (D j)) ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ stokesPressureForm (D j) (q : StokesPressure (D j)) v := by
  obtain ⟨β, hβ, href⟩ := macroelementStability_exists_localDivergenceTest M X Q hstable
  refine ⟨s * β, mul_pos hs hβ, fun j q => ?_⟩
  obtain ⟨v, hv, hb⟩ := href (pull j q)
  rw [hP] at hv hb
  refine ⟨push j v, (hX j v).trans hv, ?_⟩
  rw [hB]
  calc
    _ = s * (β * ‖q‖ ^ 2) := mul_assoc _ _ _
    _ ≤ scale j * (β * ‖q‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hscale j) (mul_nonneg hβ.le (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (hs.le.trans (hscale j))

omit [IsFiniteMeasure (volume.restrict (M : Set (FlowSpace d)))] in
/-- **Remark 3.4** of [elman2014finite]. The Stokes energy has coercivity
constant one in the velocity gradient seminorm. -/
theorem stokesVelocityForm_self_eq_gradientNorm_sq (u : StokesVelocity M) :
    stokesVelocityForm M u u = stokesVelocityGradientNorm u ^ 2 := by
  rw [stokesVelocityGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]

set_option maxHeartbeats 2200000 in
-- The zero row is evaluated in the ambient Sobolev spaces and their discrete subtypes.
omit [IsFiniteMeasure (volume.restrict (M : Set (FlowSpace d)))] in
/-- **Remark 3.4** of [elman2014finite]. A nonzero pressure in the
discrete nullspace precludes any positive mixed stability constant. -/
theorem stokesBStability_nonpos_of_pressureKernel
    (X : Submodule ℝ (StokesVelocity M)) (Q : Submodule ℝ (StokesPressure M))
    {γ : ℝ} (hB : stokesBStability M X Q γ) (q : Q)
    (hq : q ≠ 0) (hkernel : q ∈ discretePressureKernel M X Q) : γ ≤ 0 := by
  let z : StokesDiscretePair M X Q := WithLp.toLp 1 (0, q)
  have hz : z ≠ 0 := fun h => hq (congrArg WithLp.snd h)
  have hzero : stokesDiscreteMixedForm M X Q z = 0 := by
    ext w
    rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    change stokesVelocityForm M 0 (w.fst : StokesVelocity M) -
      stokesPressureForm M (w.snd : StokesPressure M) 0 -
      stokesPressureForm M (q : StokesPressure M) w.fst = 0
    rw [map_zero, zero_apply, map_zero, sub_zero,
      (mem_discretePressureKernel_iff M q).mp hkernel w.fst, sub_zero]
  have h := hB z
  change γ * ‖z‖ ≤ ‖stokesDiscreteMixedForm M X Q z‖ at h
  rw [hzero, norm_zero] at h
  exact nonpos_of_mul_nonpos_left h (norm_pos_iff.mpr hz)

end
end ElmanSilvesterWathen.Chapter03
