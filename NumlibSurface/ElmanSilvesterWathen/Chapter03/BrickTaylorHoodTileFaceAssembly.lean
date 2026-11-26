/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceEnergy

/-! # Assembly of normalized Q₂ brick face corrections -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I A E : Type*} [Finite I] {M : PoissonBrickMesh Ω I}
  {T : StokesBrickTaylorHoodTilePartition (A := A) M}

local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "K" i => (M.partition.cell i : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)

/-- One geometric tile interface per selected physical free face-center node. -/
structure StokesBrickTaylorHoodTileFaceFamily
    (T : StokesBrickTaylorHoodTilePartition (A := A) M) (E : Type*) where
  face : E → StokesBrickTaylorHoodTileInterface T
  node_injective : Function.Injective fun e => (face e).node

namespace StokesBrickTaylorHoodTileFaceFamily

variable (G : StokesBrickTaylorHoodTileFaceFamily T E) [Fintype E]

/-- The selected interfaces incident to this actual fine brick. -/
def incident (i : I) : Finset E := by
  classical
  exact Finset.univ.filter fun e => i = (G.face e).lowCell ∨ i = (G.face e).highCell

omit [Finite I] in
/-- Membership in the fine-brick support of the selected face correction. -/
theorem mem_incident (i : I) (e : E) :
    e ∈ G.incident i ↔ i = (G.face e).lowCell ∨ i = (G.face e).highCell := by
  classical
  simp [incident]

omit [Finite I] in
/-- A fine brick supports at most six corrections, one per Cartesian face slot. -/
theorem incident_card_le (i : I) : (G.incident i).card ≤ 6 := by
  classical
  let L (e : ↥(G.incident i)) : Fin 3 × Bool :=
    ((G.face e).axis, decide (i = (G.face e).lowCell))
  have hnode (e : ↥(G.incident i)) :
      (M.nodalAssembly poissonQ2BrickFamily).node i
        (stokesBrickFaceQ2Slot (L e).1 (L e).2) = ((G.face e).node : V) := by
    rcases (G.mem_incident i e).1 e.property with hl | hr
    · simpa only [L, hl, decide_true] using (G.face e).low_node
    · have hn := (G.face e).lowCell_ne_highCell.symm
      simpa only [L, hr, decide_eq_false_iff_not.2 hn] using (G.face e).high_node
  have hinj : Function.Injective L := by
    intro e f h
    apply Subtype.ext
    apply G.node_injective
    apply Subtype.ext
    rw [← hnode e, ← hnode f, h]
  simpa using Fintype.card_le_of_injective L hinj

/-- Sum of the actual no-slip Q₂ corrections with the given oriented fluxes. -/
def correction (t : E → ℝ) : X :=
  ∑ e : E, (G.face e).fluxCorrection (t e)

variable (T)

private def tileIndicator (a : A) : A → ℝ := by
  classical
  exact fun b => if b = a then 1 else 0

variable [Fintype A]

/-- The actual integrated weak divergence on all the physical tiles. -/
def tileMoments : StokesVelocity Ω →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun a => (stokesPressureForm Ω (T.coarseExpansion (tileIndicator a))).toLinearMap

/-- Each tile moment is its physical weak divergence integral. -/
theorem tileMoments_apply (u : StokesVelocity Ω) (a : A) :
    tileMoments T u a = ∫ x in (T.tile a : Set V), stokesDivergence Ω u x := by
  classical
  change stokesPressureForm Ω (T.coarseExpansion (tileIndicator a)) u = _
  rw [T.pressureForm_coarseExpansion, Finset.sum_eq_single a]
  · simp [tileIndicator]
  · intro b _ hb
    simp [tileIndicator, hb]
  · simp

variable {T}

/-- These assembled corrections give the signed incidence sum on every actual tile. -/
theorem correction_tileMoments (t : E → ℝ) (a : A) :
    tileMoments T (G.correction t).val a = ∑ e : E, t e * (G.face e).incidence a := by
  simp only [correction, Submodule.coe_sum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ =>
    (tileMoments_apply T _ _).trans ((G.face e).fluxCorrection_tile_flux (t e) a)

omit [Fintype A]

private def partialL (k l : Fin 3) : StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)).comp
    (PiLp.proj 2 (fun _ : Fin 3 => SobolevEuclidean 3 1 2 Ω) k)

private theorem partialL_apply (u : StokesVelocity Ω) (k l : Fin 3) :
    partialL k l u = weakDeriv (u k) (MultiIndexLE.single l) := rfl

private theorem partial_sq_le (t : E → ℝ) (i : I) (k l : Fin 3) :
    ∀ᵐ x ∂volume.restrict (K i),
      (partialL k l (G.correction t).val x) ^ 2 ≤
        6 * ∑ e : E, (partialL k l ((G.face e).fluxCorrection (t e)).val x) ^ 2 := by
  classical
  let S := G.incident i
  let d (e : E) := partialL k l ((G.face e).fluxCorrection (t e)).val
  have he : partialL k l (G.correction t).val = ∑ e, d e := by
    simp only [correction, Submodule.coe_sum, map_sum, d]
  have hle : volume.restrict (K i) ≤ mΩ :=
    Measure.restrict_mono (M.partition.cell_le i) le_rfl
  have hz (e : E) : ∀ᵐ x ∂volume.restrict (K i), e ∉ S → d e x = 0 := by
    by_cases h : e ∈ S
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have hn : ¬ (i = (G.face e).lowCell ∨ i = (G.face e).highCell) :=
        fun hi => h ((G.mem_incident i e).2 hi)
      exact ((G.face e).fluxCorrection_partial_off (t e) i (fun hi => hn (.inl hi))
        (fun hi => hn (.inr hi)) k l).mono fun x hx _ => hx
  rw [he]
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d), ae_all_iff.2 hz] with x hx hxz
  rw [hx]
  change (∑ e : E, d e x) ^ 2 ≤ 6 * ∑ e : E, (d e x) ^ 2
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ h => hxz e h)]
  have hc : (S.card : ℝ) ≤ 6 := by exact_mod_cast G.incident_card_le i
  calc
    _ ≤ (S.card : ℝ) * ∑ e ∈ S, (d e x) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 6 * ∑ e ∈ S, (d e x) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _))
      (by norm_num)

set_option maxHeartbeats 1900000 in
-- The square summation uses support pointwise before returning to the whole domain.
private theorem partial_norm_sq_le (t : E → ℝ) (k l : Fin 3) :
    ‖partialL k l (G.correction t).val‖ ^ 2 ≤
      6 * ∑ e : E, ‖partialL k l ((G.face e).fluxCorrection (t e)).val‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let D := partialL k l (G.correction t).val
  let d (e : E) := partialL k l ((G.face e).fluxCorrection (t e)).val
  have hglobal : ∀ᵐ x ∂mΩ, D x ^ 2 ≤ 6 * ∑ e : E, (d e x) ^ 2 := by
    let P (x : V) : Prop := D x ^ 2 ≤ 6 * ∑ e : E, (d e x) ^ 2
    change ∀ᵐ x ∂mΩ, P x
    rw [M.partition.volume_restrict_eq_sum, ae_finsetSum_measure_iff]
    exact fun i _ => G.partial_sq_le t i k l
  simp only [L2.norm_sq_eq_integral_sq]
  change (∫ x, D x ^ 2 ∂mΩ) ≤ 6 * ∑ e : E, ∫ x, (d e x) ^ 2 ∂mΩ
  have hi (e : E) : Integrable (fun x => (d e x) ^ 2) mΩ :=
    (Lp.memLp (d e)).integrable_sq
  rw [← integral_finsetSum Finset.univ (fun e _ => hi e), ← integral_const_mul]
  exact integral_mono_ae (Lp.memLp D).integrable_sq
    ((integrable_finsetSum Finset.univ fun e _ => hi e).const_mul 6) hglobal

private theorem gradient_eq_sum (u : StokesVelocity Ω) :
    stokesVelocityGradientNorm u ^ 2 = ∑ k : Fin 3, ∑ l : Fin 3, ‖partialL k l u‖ ^ 2 := by
  unfold stokesVelocityGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [gradNorm, PiLp.norm_sq_eq_of_L2, grad_apply, partialL_apply]

/-- Summed corrections have squared gradient cost at most six times the sum
of individual squared gradient costs, uniformly in the number of fine bricks. -/
theorem correction_grad_sq_le (t : E → ℝ) :
    stokesVelocityGradientNorm (G.correction t).val ^ 2 ≤
      6 * ∑ e : E, stokesVelocityGradientNorm ((G.face e).fluxCorrection (t e)).val ^ 2 := by
  simp only [gradient_eq_sum]
  calc
    _ ≤ ∑ k : Fin 3, ∑ l : Fin 3,
        6 * ∑ e : E, ‖partialL k l ((G.face e).fluxCorrection (t e)).val‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => G.partial_norm_sq_le t k l
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ k : Fin 3, ∑ e : E, ∑ l : Fin 3,
            ‖partialL k l ((G.face e).fluxCorrection (t e)).val‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

/-- The whole-mesh energy bound with a possibly different scale on each selected face. -/
theorem correction_grad_sq_le_of_shape {ρ : ℝ} (hρ : 0 < ρ) (h : E → ℝ) (hh : ∀ e, 0 < h e)
    (hl : ∀ e k, h e ≤ (G.face e).lowerCell.width k ∧ (G.face e).lowerCell.width k ≤ ρ * h e)
    (hr : ∀ e k, h e ≤ (G.face e).upperCell.width k ∧ (G.face e).upperCell.width k ≤ ρ * h e)
    (t : E → ℝ) :
    stokesVelocityGradientNorm (G.correction t).val ^ 2 ≤
      2916 * ρ ^ 3 * ∑ e : E, (t e) ^ 2 / (h e) ^ 3 := by
  refine (G.correction_grad_sq_le t).trans ?_
  calc
    _ ≤ 6 * ∑ e : E, 486 * ρ ^ 3 * (t e) ^ 2 / (h e) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e _ => (G.face e).fluxCorrection_grad_sq_le
          (hh e) hρ (hl e) (hr e) (t e)) (by norm_num)
    _ = _ := by simp_rw [mul_div_assoc, ← Finset.mul_sum]; ring

end StokesBrickTaylorHoodTileFaceFamily
end
end ElmanSilvesterWathen.Chapter03
