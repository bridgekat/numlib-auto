/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodConnected
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureNumericalFlux

/-! # Cell pressure matrices with natural exterior flux -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Matrix TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)

local notation "Interior" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)

/-- The homogeneous exterior Robin pressure row is linear in the cell coefficients. -/
def pcdRectangleCellPressureMap (ν : ℝ) (W : I → Fin 2 → V → ℝ) : (I → ℝ) →ₗ[ℝ] I → ℝ where
  toFun p := pcdRectanglePressureFluxRow M R ν W p 0
  map_add' p q := by
    ext i
    unfold pcdRectanglePressureFluxRow
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp
    · simp only [pcdRectangleInteriorPressureFlux, Pi.add_apply]
      ring
  map_smul' c p := by
    ext i
    unfold pcdRectanglePressureFluxRow
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp
    · simp only [pcdRectangleInteriorPressureFlux, Pi.smul_apply, smul_eq_mul]
      ring

/-- The cell-pressure matrix for the chosen fitted numerical flux and homogeneous
exterior Robin data. -/
def pcdRectangleCellPressureMatrix (ν : ℝ) (W : I → Fin 2 → V → ℝ) : Matrix I I ℝ := by
  classical
  exact (pcdRectangleCellPressureMap M R ν W).toMatrix'

/-- Matrix multiplication reproduces the assembled cell pressure rows. -/
theorem pcdRectangleCellPressureMatrix_mulVec (ν : ℝ) (W : I → Fin 2 → V → ℝ)
    (p : I → ℝ) :
    pcdRectangleCellPressureMatrix M R ν W *ᵥ p = pcdRectanglePressureFluxRow M R ν W p 0 := by
  classical
  change (pcdRectangleCellPressureMap M R ν W).toMatrix' *ᵥ p = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

local instance auxiliaryMatrixSideDecidable (e : I × Fin 4) :
    Decidable (poissonRectangleIsBoundarySide M R e) := Classical.propDecidable _

/-- The zero-wind auxiliary matrix has the weighted pressure-jump energy,
with one term per physical face after counting both orientations. -/
theorem pcdRectangleCellPressureMatrix_diffusionEnergy (ν : ℝ) (p : I → ℝ) :
    p ⬝ᵥ (pcdRectangleCellPressureMatrix M R ν 0 *ᵥ p) =
      (∑ e : Interior, ν * pcdRectanglePressureTransmissibility M R e *
        (p e.val.1 - p (opp e).val.1) ^ 2) / 2 := by
  rw [pcdRectangleCellPressureMatrix_mulVec, dotProduct,
    pcdRectanglePressureFluxRow_pairing]
  simp only [Pi.zero_apply, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pcdRectangleInteriorPressureFlux_zeroWind]
  ring

/-- Positive diffusion annihilates a cell vector exactly when each whole-side jump vanishes. -/
theorem pcdRectangleCellPressureMatrix_diffusionKernel_iff_faces {ν : ℝ} (hν : 0 < ν)
    (p : I → ℝ) : pcdRectangleCellPressureMatrix M R ν 0 *ᵥ p = 0 ↔
      ∀ e : Interior, p e.val.1 = p (opp e).val.1 := by
  constructor
  · intro hp
    have henergy := pcdRectangleCellPressureMatrix_diffusionEnergy M R ν p
    rw [hp, dotProduct_zero] at henergy
    let E (e : Interior) :=
      ν * pcdRectanglePressureTransmissibility M R e * (p e.val.1 - p (opp e).val.1) ^ 2
    have hs : ∑ e, E e = 0 := by dsimp [E]; linarith
    have hnonneg (e : Interior) : 0 ≤ E e :=
      mul_nonneg (mul_nonneg hν.le (pcdRectanglePressureTransmissibility_pos M R e).le)
        (sq_nonneg _)
    intro e
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => hnonneg f)).mp hs
      e (Finset.mem_univ e)
    dsimp [E] at hzero
    have hcoef : 0 < ν * pcdRectanglePressureTransmissibility M R e :=
      mul_pos hν (pcdRectanglePressureTransmissibility_pos M R e)
    have hsq : (p e.val.1 - p (opp e).val.1) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hcoef.ne'
    exact sub_eq_zero.mp (by simpa [pow_two] using hsq)
  · intro h
    rw [pcdRectangleCellPressureMatrix_mulVec]
    funext i
    unfold pcdRectanglePressureFluxRow
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with he
    · rfl
    · rw [pcdRectangleInteriorPressureFlux_zeroWind, h ⟨(i, a), he⟩, sub_self, mul_zero]

omit [Fintype I] in
-- The connected triangle dual descends to the owner rectangles through physical incidences.
/-- Cell data agreeing on each shared whole side are constant over a connected fitted domain. -/
theorem pcdRectangleCellPressure_eq_of_faceAgreement (hD : IsConnected (D : Set V))
    (p : I → ℝ) (h : ∀ e : Interior, p e.val.1 = p (opp e).val.1) :
    ∀ i j, p i = p j := by
  have hstep {s t : M.triangulation.elems}
      (hst : (stokesTriangleDualGraph M.triangulation).Adj s t) :
      p (M.owner s) = p (M.owner t) := by
    by_cases ho : M.owner s = M.owner t
    · rw [ho]
    obtain ⟨a, b, hab⟩ := hst
    let E : {e : M.triangulation.elems × Fin 3 // M.IsPhysicalIncidence e} :=
      ⟨(s, a), (poissonRectanglePhysicalIncidence_iff_of_partner M hab).2 ho⟩
    let e := R.side.symm E
    have heq : R.side e = E := R.side.apply_symm_apply E
    have he : ¬ poissonRectangleIsBoundarySide M R e := by
      change ¬ M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2
      rw [heq]
      exact hab.not_isBoundaryEdge
    let f := poissonRectanglePartner M R e he
    have hf : (R.side f).val = (t, b) := by
      unfold f poissonRectanglePartner
      rw [Equiv.apply_symm_apply]
      have hp := M.triangulation.isPartner_partner (R.side e).val.1 (R.side e).val.2 he
      have h' : M.triangulation.IsPartner (R.side e).val.1 (R.side e).val.2 t b := by
        rw [heq]
        exact hab
      exact Prod.ext (M.triangulation.partner_unique hp h').1.symm
        (M.triangulation.partner_unique hp h').2.symm
    have hs : M.owner s = e.1 := by simpa only [heq] using R.owner_side e
    have ht : M.owner t = f.1 := by simpa only [hf] using R.owner_side f
    rw [hs, ht]
    exact h ⟨e, he⟩
  have howner : Function.Surjective M.owner := by
    intro i
    obtain ⟨t, ht, _⟩ := M.cell_covered i ((M.cells i).vertex 0)
      ((M.cells i).vertex_mem_closure_cell 0)
    exact ⟨t, ht⟩
  intro i j
  obtain ⟨s, rfl⟩ := howner i
  obtain ⟨t, rfl⟩ := howner j
  have hpath := (SimpleGraph.reachable_iff_reflTransGen s t).mp
    ((stokesTriangleDualGraph_connected M.triangulation hD).preconnected s t)
  induction hpath with
  | refl => rfl
  | tail _ h' ih => exact ih.trans (hstep h')

/-- The homogeneous exterior zero-wind matrix has precisely the global
constant pressure kernel on a physical connected domain. -/
theorem pcdRectangleCellPressureMatrix_diffusionKernel_iff_constant
    (hD : IsConnected (D : Set V)) {ν : ℝ} (hν : 0 < ν) (p : I → ℝ) :
    pcdRectangleCellPressureMatrix M R ν 0 *ᵥ p = 0 ↔ ∀ i j, p i = p j := by
  rw [pcdRectangleCellPressureMatrix_diffusionKernel_iff_faces M R hν]
  exact ⟨pcdRectangleCellPressure_eq_of_faceAgreement M R hD p,
    fun h e => h e.val.1 (opp e).val.1⟩

end

end ElmanSilvesterWathen.Chapter09
