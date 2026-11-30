/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1UniformInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Local Taylor–Hood tests on rectangular patches with a shared vertex

The center and tangential midpoint rows control the pressure differences from the shared vertex in
every cell. The mean-zero gauge gives the pressure norm bound. A weighted sum of the same
homogeneous velocity tests then proves the local gradient-norm inf–sup estimate. This material
accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

private theorem cellConstant_expansion (c : ℝ) :
    stokesRectanglePZeroExpansion M (fun _ => c) = c • stokesConstantPressure Ω := by
  apply Lp.ext
  have h₀ : (stokesConstantPressure Ω : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      fun _ => (1 : ℝ) := Lp.coeFn_const 2 _ 1
  have h₁ : (stokesRectanglePZeroExpansion M (fun _ => c) : V → ℝ) =ᵐ[
      volume.restrict (⋃ i, ((M.cells i).cell : Set V))] fun _ => c :=
    (ae_eq_restrict_iUnion_iff _ _ _).mpr fun i =>
      stokesRectanglePZeroExpansion_ae_cell (M := M) (fun _ => c) i
  exact (h₁.filter_mono (ae_mono (Measure.restrict_congr_set M.ae_union).ge)).trans
    ((Lp.coeFn_smul c (stokesConstantPressure Ω)).trans
      (h₀.mono fun _ h => by simp [h])).symm

private theorem meanZero_sq_le_sub_constant (p : StokesPressure Ω)
    (hp : p ∈ stokesMeanZeroPressure Ω) (c : ℝ) :
    ‖p‖ ^ 2 ≤ ‖p - c • stokesConstantPressure Ω‖ ^ 2 := by
  have h := (mem_stokesMeanZeroPressure_iff_inner Ω p).mp hp
  rw [norm_sub_sq_real, real_inner_comm (c • stokesConstantPressure Ω) p,
    real_inner_smul_left, h, mul_zero, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [Fintype I] in
private theorem q1MeanZero_data (q : stokesRectangleQ1MeanZero M) :
    ∃ u : V → ℝ, stokesRectQ1PressureOfData M u = q.val := by
  obtain ⟨p, hp, hq⟩ := q.property.1
  obtain ⟨u, rfl⟩ := hp
  exact ⟨u, hq⟩

private theorem pressure_row_square_sum {R : PoissonRectangleSideRefinement M}
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (pick : I → StokesRectangleInteriorSide M R)
    (hpick : ∀ i, (pick i).val.1 = i)
    (x : V) (hx : ∀ i, ∃ k, (M.cells i).vertex k = x)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (q : stokesRectangleQ1MeanZero M) :
    let w (i : I) : Fin 3 → stokesRectangleQ2VelocitySpace M :=
      ![stokesRectQ2Q1CenterTest M i 0, stokesRectQ2Q1CenterTest M i 1,
        stokesRectQ2Q1TangentialTest hreg (pick i)]
    ‖q‖ ^ 2 ≤ (512 * ρ) *
      ∑ e : I × Fin 3, stokesPressureForm Ω q.val (w e.1 e.2) ^ 2 := by
  intro w
  obtain ⟨u, hu⟩ := q1MeanZero_data M q
  let m (i : I) (a : Fin 3) := stokesPressureForm Ω q.val (w i a)
  let W (i : I) := 128 * ρ * (m i 0 ^ 2 + m i 1 ^ 2 + m i 2 ^ 2)
  let c (i : I) := q2q1CornerAverage (fun k => u ((M.cells i).vertex k))
  have hW (i : I) : 0 ≤ W i := by dsimp only [W]; positivity
  have hlocal (i : I) (k : Fin 4) :
      ((M.cells i).width * (M.cells i).height) * (u ((M.cells i).vertex k) - c i) ^ 2 ≤ W i := by
    let e := pick i
    have he : e.val.1 = i := hpick i
    have hrow := q2q1CornerDeviation_sq_le (M.cells i)
      (M.cells (stokesRectangleInteriorSidePartner e).val.1) e.val.2
      (stokesRectangleInteriorSidePartner e).val.2 (hshape i)
      (fun k => u ((M.cells i).vertex k)) k
    change _ ≤ 128 * ρ * (m i 0 ^ 2 + m i 1 ^ 2 + m i 2 ^ 2)
    rw [← neg_sq (m i 0), ← neg_sq (m i 1), ← neg_sq (m i 2)]
    dsimp [m, w]
    rw [← hu, stokesRectQ2Q1CenterTest_row, stokesRectQ2Q1CenterTest_row,
      stokesRectQ2Q1TangentialTest_row, he]
    exact hrow
  have hanchor (i : I) (k : Fin 4) :
      ((M.cells i).width * (M.cells i).height) *
        (u ((M.cells i).vertex k) - u x) ^ 2 ≤ 4 * W i := by
    obtain ⟨j, hj⟩ := hx i
    have ha := hlocal i k
    have hb := hlocal i j
    rw [hj] at hb
    let A := (M.cells i).width * (M.cells i).height
    have hA : 0 ≤ A := mul_nonneg (M.cells i).width_pos.le (M.cells i).height_pos.le
    have hsq := mul_nonneg hA (sq_nonneg (u ((M.cells i).vertex k) + u x - 2 * c i))
    nlinarith only [ha, hb, hsq]
  have hnorm := stokesRectQ1Pressure_sub_cellConstant_sq_le (M := M) u (fun _ => u x)
    (fun i => 4 * W i) (fun i => mul_nonneg (by norm_num) (hW i)) hanchor
  rw [hu, cellConstant_expansion] at hnorm
  have hq := (meanZero_sq_le_sub_constant q.val q.property.2 (u x)).trans hnorm
  calc
    _ ≤ ∑ i, 4 * W i := hq
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, W, ← Finset.mul_sum, m]
      ring

set_option maxHeartbeats 3500000 in
-- Keep the finite stencil, the physical pressure pairing, and the gradient seminorm aligned.
/-- A bounded-size fitted rectangular patch with a common vertex has a
uniform Taylor–Hood local test when every rectangle has an interior side.
The bound uses the aspect ratio and the number of rectangles. -/
theorem stokesRectQ2Q1_localDivergenceTest_of_commonVertex
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hside : ∀ i : I, ∃ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a))
    (x : V) (hx : ∀ i, ∃ k, (M.cells i).vertex k = x)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    {N : ℕ} (hN : 0 < N) (hcard : Fintype.card I ≤ N)
    (q : stokesRectangleQ1MeanZero M) :
    ∃ v : stokesRectangleQ2VelocitySpace M,
      stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖q‖ ∧
      (Real.sqrt (512 * ρ) * Real.sqrt ((3 * (N : ℝ)) * (8 * ρ)))⁻¹ * ‖q‖ ^ 2 ≤
        stokesPressureForm Ω q.val v := by
  by_cases hq : q = 0
  · refine ⟨0, ?_, by simp [hq]⟩
    exact (stokesVelocityGradientNorm_le _).trans_eq (by simp [hq])
  let pick (i : I) : StokesRectangleInteriorSide M R :=
    ⟨(i, (hside i).choose), (hside i).choose_spec⟩
  let Y := stokesRectangleQ2VelocitySpace M
  let rows (e : I × Fin 3) : Y :=
    ![stokesRectQ2Q1CenterTest M e.1 0, stokesRectQ2Q1CenterTest M e.1 1,
      stokesRectQ2Q1TangentialTest hreg (pick e.1)] e.2
  let m (e : I × Fin 3) := stokesPressureForm Ω q.val (rows e)
  let S := ∑ e : I × Fin 3, m e ^ 2
  let W := 512 * ρ
  let E := (3 * (N : ℝ)) * (8 * ρ)
  have hW : 0 < W := by positivity
  have hE : 0 < E := by positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqSq : ‖q‖ ^ 2 ≤ W * S :=
    pressure_row_square_sum M hreg pick (fun _ => rfl) x hx hρ hshape q
  have hSpos : 0 < S := by
    by_contra! hn
    have h := hqSq.trans (mul_nonpos_of_nonneg_of_nonpos hW.le hn)
    exact (sq_pos_of_pos hqpos).not_ge h
  have hrow (e : I × Fin 3) :
      stokesVelocityForm Ω (rows e) (rows e) ≤ 8 * ρ := by
    rcases e with ⟨i, a⟩
    fin_cases a
    · exact (stokesRectQ2Q1CenterTest_energy i 0).trans (by linarith only [hshape i, hρ])
    · exact (stokesRectQ2Q1CenterTest_energy i 1).trans (by linarith only [hshape i, hρ])
    · let f := stokesRectangleInteriorSidePartner (pick i)
      exact (stokesRectQ2Q1TangentialTest_energy hreg (pick i)).trans
        (by linarith only [hshape i, hshape f.val.1])
  let w : Y := ∑ e, m e • rows e
  have hcap : (Finset.univ : Finset (I × Fin 3)).card ≤ 3 * N := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 3 hcard
  have henergy : stokesVelocityGradientNorm (w : StokesVelocity Ω) ^ 2 ≤ E * S := by
    rw [← stokesVelocityForm_self_eq_gradientNorm_sq]
    have h := stokesRectangle_patchEnergy_sum_le M (fun _ => Finset.univ) (3 * N)
      (fun _ => hcap) (fun e => (rows e : StokesVelocity Ω))
      (fun _ e he => (he (Finset.mem_univ e)).elim) (8 * ρ) hrow m
    simpa only [w, Submodule.coe_sum, Submodule.coe_smul, Nat.cast_mul, Nat.cast_ofNat] using h
  have hw : stokesVelocityGradientNorm (w : StokesVelocity Ω) ≤ Real.sqrt E * Real.sqrt S := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rwa [mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hS]
  have hqNorm : ‖q‖ ≤ Real.sqrt W * Real.sqrt S := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rwa [mul_pow, Real.sq_sqrt hW.le, Real.sq_sqrt hS]
  have hES : 0 < Real.sqrt E * Real.sqrt S := by positivity
  let t := ‖q‖ / (Real.sqrt E * Real.sqrt S)
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hES.le
  let v := t • w
  refine ⟨v, ?_, ?_⟩
  · have he : stokesVelocityGradientNorm (v : StokesVelocity Ω) ^ 2 ≤ ‖q‖ ^ 2 := by
      calc
        _ = t ^ 2 * stokesVelocityGradientNorm (w : StokesVelocity Ω) ^ 2 := by
          simp only [← stokesVelocityForm_self_eq_gradientNorm_sq, v, Submodule.coe_smul,
            map_smul, smul_apply, smul_eq_mul]
          ring
        _ ≤ t ^ 2 * (Real.sqrt E * Real.sqrt S) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (Real.sqrt_nonneg _) hES.le).mpr hw) (sq_nonneg _)
        _ = _ := by rw [← mul_pow, div_mul_cancel₀ _ hES.ne']
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp he
  · have hval : stokesPressureForm Ω q.val (v : StokesVelocity Ω) = t * S := by
      simp only [v, w, Submodule.coe_smul, Submodule.coe_sum, map_smul, map_sum,
        smul_eq_mul, S, pow_two, m]
    rw [hval]
    change (Real.sqrt W * Real.sqrt E)⁻¹ * ‖q‖ ^ 2 ≤ t * S
    have hW' : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
    have hE' : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
    have hb : ‖q‖ / Real.sqrt W ≤ Real.sqrt S := (div_le_iff₀ hW').mpr
      (hqNorm.trans_eq (mul_comm _ _))
    calc
      _ = (‖q‖ / Real.sqrt E) * (‖q‖ / Real.sqrt W) := by field_simp
      _ ≤ (‖q‖ / Real.sqrt E) * Real.sqrt S :=
        mul_le_mul_of_nonneg_left hb (div_nonneg (norm_nonneg _) hE'.le)
      _ = t * (Real.sqrt S) ^ 2 := by
        dsimp only [t]
        have hS' := (Real.sqrt_pos.mpr hSpos).ne'
        field_simp
      _ = t * S := by rw [Real.sq_sqrt hS]

/-- **Lemma 3.7** of [elman2014finite] for the two-rectangle patch
of Figure 3.7. A whole common side and a common aspect bound give a
uniform local estimate even when the two transverse lengths differ. -/
theorem stokesRectQ2Q1_twoCell_localDivergenceTest
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hcard : Fintype.card I = 2) (e : StokesRectangleInteriorSide M R)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (q : stokesRectangleQ1MeanZero M) :
    ∃ v : stokesRectangleQ2VelocitySpace M,
      stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖q‖ ∧
      (Real.sqrt (512 * ρ) * Real.sqrt (48 * ρ))⁻¹ * ‖q‖ ^ 2 ≤
        stokesPressureForm Ω q.val v := by
  classical
  let f := stokesRectangleInteriorSidePartner e
  have hpair := poissonRectanglePartner_endpoints M R e.val e.property
  have hne : f.val.1 ≠ e.val.1 := hpair.2
  have hall : ({e.val.1, f.val.1} : Finset I) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_pair hne.symm).trans hcard.symm)
  have hcells (i : I) : i = e.val.1 ∨ i = f.val.1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hall.symm ▸ Finset.mem_univ i : i ∈ ({e.val.1, f.val.1} : Finset I))
  have hside (i : I) : ∃ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a) := by
    rcases hcells i with rfl | rfl
    · exact ⟨e.val.2, e.property⟩
    · exact ⟨f.val.2, f.property⟩
  let x := (poissonRectangleSideEndpoints M e.val).1
  have hx (i : I) : ∃ k, (M.cells i).vertex k = x := by
    rcases hcells i with rfl | rfl
    · exact ⟨PoissonRectangle.edgeStart e.val.2, rfl⟩
    · exact ⟨PoissonRectangle.edgeStart f.val.2, congrArg Prod.fst hpair.1⟩
  have h := stokesRectQ2Q1_localDivergenceTest_of_commonVertex M R hreg hside
    x hx hρ hshape (by decide : 0 < 2) hcard.le q
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 * (8 * ρ) = 48 * ρ by ring] using h

end
end ElmanSilvesterWathen.Chapter03
