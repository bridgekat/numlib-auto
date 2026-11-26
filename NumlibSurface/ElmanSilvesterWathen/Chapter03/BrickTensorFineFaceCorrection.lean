/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTensorFineFaceResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickQ2LocalizedEnergy

/-! # Stable normalized Q₂ corrections on all physical fine-brick faces -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace StokesBrickTaylorHoodTensorGrid

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx ny nz
local notation "C[" j "]" => G.cartesianCell j (e := G.cells j) rfl
local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "U" => stokesZeroBoundaryVelocity Ω
local notation "K[" i "]" => (M.partition.cell i : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "w[" e "]" => (Subtype.val
  (stokesBrickTaylorHoodScalarHat M (G.interiorFineFaceNode e)))

private theorem face_ne (e : F) : e.low ≠ e.high := by
  have h := e.coord_eq e.axis
  rw [ite_eq_left rfl] at h
  intro he
  rw [he] at h
  omega

private theorem eq_of_high_axis (e f : F) (hh : e.high = f.high)
    (ha : e.axis = f.axis) : e = f := by
  have he (k : Fin 3) :
      stokesBrickFineTensorCoord e.low k = stokesBrickFineTensorCoord f.low k := by
    have h := e.coord_eq k
    rw [hh, ha, f.coord_eq] at h
    omega
  apply StokesBrickInteriorFineFace.eq_of_low_axis (e := e) (f := f) _ ha
  exact Prod.ext (Fin.ext (he 0)) (Prod.ext (Fin.ext (he 1)) (Fin.ext (he 2)))

private def incident (j : J) : Finset F := by
  classical
  exact Finset.univ.filter fun e => j = e.low ∨ j = e.high

private theorem incident_card_le (j : J) : (incident j).card ≤ 6 := by
  classical
  let tag (e : ↥(incident j)) : Fin 3 × Bool := (e.val.axis, decide (j = e.val.low))
  have hi : Function.Injective tag := by
    intro e f h
    have htag : e.val.axis = f.val.axis ∧ decide (j = e.val.low) = decide (j = f.val.low) :=
      Prod.mk.inj h
    apply Subtype.ext
    by_cases he : j = e.val.low
    · have hf : j = f.val.low := of_decide_eq_true (htag.2.symm.trans (decide_eq_true he))
      exact StokesBrickInteriorFineFace.eq_of_low_axis (e := e.val) (f := f.val)
        (he.symm.trans hf) htag.1
    · have hf : j ≠ f.val.low := fun hf => he (of_decide_eq_true (htag.2.trans (decide_eq_true hf)))
      have eh : j = e.val.high := ((Finset.mem_filter.mp e.property).2).resolve_left he
      have fh : j = f.val.high := ((Finset.mem_filter.mp f.property).2).resolve_left hf
      exact eq_of_high_axis e.val f.val (eh.symm.trans fh) htag.1
  simpa using Fintype.card_le_of_injective tag hi

set_option maxHeartbeats 2500000 in
-- Use the actual volume of the two incident bricks before dividing by the face flux.
/-- A prescribed oriented face flux has squared gradient cost bounded by
`486 * ρ³ * t² / h³` under the common fine-width bounds. -/
theorem fineFaceCorrection_grad_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ j : J, ∀ k, h ≤ G.width j k ∧ G.width j k ≤ ρ * h) (e : F) (t : ℝ) :
    stokesVelocityGradientNorm (G.interiorFineFaceCorrection e t).val ^ 2 ≤
      486 * ρ ^ 3 * t ^ 2 / h ^ 3 := by
  classical
  let S : Finset I := {G.cells e.low, G.cells e.high}
  let C (i : I) := G.cartesianCell (G.cells.symm i) (G.cells.apply_symm_apply i).symm
  have hw (i : I) (_ : i ∈ S) (k : Fin 3) : h ≤ (C i).width k :=
    (hs (G.cells.symm i) k).1
  have hon (i : I) (hi : i ∈ S) : ∃ b, (M.nodalAssembly poissonQ2BrickFamily).node i b =
      (G.interiorFineFaceNode e : V) := by
    rcases (Finset.mem_insert.mp hi) with rfl | he
    · exact ⟨_, G.interiorFineFaceNode_low e⟩
    · have he' := Finset.mem_singleton.mp he
      subst i
      exact ⟨_, G.interiorFineFaceNode_high e⟩
  have hoff (i : I) (hi : i ∉ S) (k : Fin 3) :
      (weakDeriv w[e] (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict K[i]] 0 := by
    obtain ⟨j, rfl⟩ := G.cells.surjective i
    exact G.interiorFineFace_partial_off e j (fun h => hi (by simp [S, h]))
      (fun h => hi (by simp [S, h])) k
  have hg := stokesBrickScalarHat_grad_sq_le M (G.interiorFineFaceNode e) S C hh hw hon hoff
  have hne : G.cells e.low ∉ ({G.cells e.high} : Finset I) := by
    simpa only [Finset.mem_singleton] using G.cells.injective.ne (face_ne e)
  have hv (j : J) : volume.real K[G.cells j] ≤ (ρ * h) ^ 3 := by
    rw [C[j].volumeReal_eq]
    calc
      _ ≤ ∏ _ : Fin 3, ρ * h :=
        Finset.prod_le_prod₀ (fun k _ => (G.width_pos j k).le) (fun k _ => (hs j k).2)
      _ = _ := by simp
  have hE : gradNorm w[e] ^ 2 ≤ 96 * ρ ^ 3 * h := by
    refine hg.trans ?_
    rw [show S = insert (G.cells e.low) {G.cells e.high} from rfl,
      Finset.sum_insert hne, Finset.sum_singleton]
    apply (div_le_iff₀ (sq_pos_of_pos hh)).2
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (hv e.low) (hv e.high))
      (by norm_num : (0 : ℝ) ≤ 48)]
  have harea : h ^ 2 ≤ ∏ k ∈ Finset.univ.erase e.axis, G.width e.low k := by
    have hc : (Finset.univ.erase e.axis).card = 2 := by simp
    calc
      _ = ∏ _k ∈ Finset.univ.erase e.axis, h := by rw [Finset.prod_const, hc]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hh.le) (fun k _ => (hs e.low k).1)
  have hflux : (4 / 9 : ℝ) * h ^ 2 ≤ G.interiorFineFaceMass e :=
    mul_le_mul_of_nonneg_left harea (by norm_num)
  have ht : (t / G.interiorFineFaceMass e) ^ 2 ≤ t ^ 2 / ((4 / 9 : ℝ) * h ^ 2) ^ 2 := by
    rw [div_pow]
    exact div_le_div₀ (sq_nonneg t) le_rfl (by positivity)
      ((sq_le_sq₀ (by positivity) (G.interiorFineFaceMass_pos e).le).2 hflux)
  have he : stokesVelocityGradientNorm (G.interiorFineFaceCorrection e t).val ^ 2 =
      (t / G.interiorFineFaceMass e) ^ 2 * gradNorm w[e] ^ 2 :=
    stokesBrickScalarComponent_gradient_sq w[e] (t / G.interiorFineFaceMass e) e.axis
  rw [he]
  refine (mul_le_mul ht hE (sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp [hh.ne']
  ring

/-- Sum the normalized conforming Q₂ face corrections over all interior fine faces. -/
def fineFaceCorrectionSum (t : F → ℝ) : X := ∑ e, G.interiorFineFaceCorrection e (t e)

set_option maxHeartbeats 1800000 in
-- Six actual Cartesian face slots bound the support multiplicity.
/-- The assembled correction gradient bound is independent of the number of fine bricks. -/
theorem fineFaceCorrectionSum_grad_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ j : J, ∀ k, h ≤ G.width j k ∧ G.width j k ≤ ρ * h) (t : F → ℝ) :
    stokesVelocityGradientNorm (G.fineFaceCorrectionSum t).val ^ 2 ≤
      2916 * ρ ^ 3 * ∑ e, (t e) ^ 2 / h ^ 3 := by
  let v (e : F) := (G.interiorFineFaceCorrection e (t e)).val
  let S (i : I) := incident (G.cells.symm i)
  have hoff (i : I) (e : F) (hi : e ∉ S i) (k l : Fin 3) :
      (stokesBrickVelocityPartial k l (v e) : V → ℝ) =ᵐ[volume.restrict K[i]] 0 := by
    obtain ⟨j, rfl⟩ := G.cells.surjective i
    have hn : ¬(j = e.low ∨ j = e.high) := fun he => hi (by simp [S, incident, he])
    exact stokesBrickScalarComponent_partial_off M w[e] _ e.axis (G.cells j) l
      (G.interiorFineFace_partial_off e j (fun h => hn (.inl h)) (fun h => hn (.inr h)) l) k
  simp only [fineFaceCorrectionSum, Submodule.coe_sum]
  calc
    _ ≤ 6 * ∑ e, stokesVelocityGradientNorm (v e) ^ 2 :=
      stokesBrickVelocityFamily_gradient_sq_le M v S 6
        (fun i => incident_card_le (G.cells.symm i)) hoff
    _ ≤ 6 * ∑ e, 486 * ρ ^ 3 * (t e) ^ 2 / h ^ 3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => G.fineFaceCorrection_grad_sq_le
        hh hρ hs e (t e)) (by norm_num)
    _ = _ := by simp_rw [mul_div_assoc, ← Finset.mul_sum]; ring

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
