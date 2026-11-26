/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorFineFaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorKnotNodes

/-! # Actual normal Q₂ velocity tests on every interior fine face -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff

noncomputable section

namespace StokesBrickTaylorHoodTensorGrid

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx ny nz
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "ord[" i "]" => stokesBrickFineTensorCoord i
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily
local notation "slot[" a "," s "]" => stokesBrickFaceQ2Slot a s

private theorem index_inj : Function.Injective (stokesBrickFineTensorCoord (nx := nx)
    (ny := ny) (nz := nz)) := fun _ _ h =>
  Prod.ext (Fin.ext (congrFun h 0)) (Prod.ext (Fin.ext (congrFun h 1)) (Fin.ext (congrFun h 2)))

private theorem low_ne_high (e : F) : e.low ≠ e.high := by
  have h := e.coord_eq e.axis
  rw [ite_eq_left rfl] at h
  intro he
  rw [he] at h
  omega

private theorem normal_index (e : F) : ord[e.high] e.axis = ord[e.low] e.axis + 1 :=
  (e.coord_eq e.axis).trans (by rw [ite_eq_left rfl])

/-- The shared face center is an actual free Q₂ node, including faces inside a plate. -/
def interiorFineFaceNode (e : F) : (E₂).freeNodes :=
  ⟨C[e.low].faceCenter e.axis true,
    ⟨⟨⟨G.cells e.low, slot[e.axis, true]⟩, C[e.low].node_face_eq e.axis true⟩,
      fun h => h.2 (by
        rw [Ω.isOpen.interior_eq]
        exact G.faceCenter_mem (e := G.cells e.low) rfl (normal_index e))⟩⟩

/-- The lower brick supplies the upper-face slot of the actual test node. -/
theorem interiorFineFaceNode_low (e : F) :
    (E₂).node (G.cells e.low) slot[e.axis, true] = (G.interiorFineFaceNode e : V) :=
  C[e.low].node_face_eq e.axis true

/-- The upper brick supplies the lower-face slot of the same actual test node. -/
theorem interiorFineFaceNode_high (e : F) :
    (E₂).node (G.cells e.high) slot[e.axis, false] = (G.interiorFineFaceNode e : V) := by
  rw [← G.interiorFineFaceNode_low e]
  ext k
  rw [G.q2_node_coordinate, G.q2_node_coordinate, e.coord_eq]
  by_cases hk : k = e.axis
  · simp [hk, stokesBrickFaceQ2Slot]
    congr 1
  · simp [hk, stokesBrickFaceQ2Slot]

/-- No other fine brick contains the face node among its actual Q₂ slots. -/
theorem interiorFineFaceNode_off (e : F) (i : J) (hl : i ≠ e.low) (hh : i ≠ e.high)
    (b : Fin 3 → Fin 3) : (E₂).node (G.cells i) b ≠ (G.interiorFineFaceNode e : V) := by
  rw [← G.interiorFineFaceNode_low e]
  intro h
  have ht (k : Fin 3) (hk : k ≠ e.axis) : ord[i] k = ord[e.low] k := by
    have he := G.q2_node_ordinal_eq h k
    simp only [stokesBrickFaceQ2Slot, ite_eq_right hk] at he
    have hb := (b k).isLt
    omega
  have hn := G.q2_node_ordinal_eq h e.axis
  simp only [stokesBrickFaceQ2Slot, eq_self, ite_true] at hn
  change 2 * ord[i] e.axis + (b e.axis).val = 2 * ord[e.low] e.axis + 2 at hn
  have hb := (b e.axis).isLt
  by_cases he : ord[i] e.axis = ord[e.low] e.axis
  · apply hl (index_inj (funext fun k => ?_))
    by_cases hk : k = e.axis
    · simpa only [hk] using he
    · exact ht k hk
  · apply hh (index_inj (funext fun k => ?_))
    rw [e.coord_eq]
    by_cases hk : k = e.axis
    · subst k
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right hk, Nat.add_zero]
      exact ht k hk

variable [Finite I]

/-- The physical element partition written in the fine tensor numbering. -/
def fineElementPartition : StokesElementPartition Ω J where
  cell := fun i => M.partition.cell (G.cells i)
  cell_le i := M.partition.cell_le _
  cover := by
    have h : (⋃ i : J, K[i]) = ⋃ i : I, (M.partition.cell i : Set V) :=
      G.cells.surjective.iUnion_comp (fun i : I => (M.partition.cell i : Set V))
    rw [h]
    exact M.partition.iUnion_cell_ae_eq
  disjoint i j h := (M.partition.cell_disjoint (G.cells.injective.ne h)).aedisjoint

local notation "w[" e "]" => (Subtype.val
  (stokesBrickTaylorHoodScalarHat M (G.interiorFineFaceNode e)))

/-- The actual assembled homogeneous Q₂ test directed along the positive normal. -/
def interiorFineFaceVelocity (e : F) : stokesBrickTaylorHoodVelocity M :=
  ⟨PiLp.single 2 e.axis w[e], stokesBrickTaylorHoodScalarHat_single_mem M _ e.axis⟩

private theorem partial_on (e : F) (i : J) (b : Fin 3 → Fin 3)
    (hb : (E₂).node (G.cells i) b = (G.interiorFineFaceNode e : V)) (k : Fin 3) :
    (weakDeriv w[e] (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict K[i]]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape b ∘
        stokesBrickUnitCoordinates C[i].lower C[i].width) x (single k 1) := by
  apply G.fineElementPartition.weakDeriv_eq_fderiv i w[e]
    (stokesBrickScaledQ2Shape_contDiff _ _ _).contDiffOn _ k
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M _ (G.cells i)).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell (G.cells i)).isOpen.measurableSet] with x hx
  exact C[i].hat_eqOn_closure_of_node (G.interiorFineFaceNode e) b hb (subset_closure hx)

/-- All weak partials of the scalar normal test vanish on other fine cells. -/
theorem interiorFineFace_partial_off (e : F) (i : J) (hl : i ≠ e.low) (hh : i ≠ e.high)
    (k : Fin 3) : (weakDeriv w[e] (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict K[i]] 0 := by
  apply G.fineElementPartition.weakDeriv_eq_zero i w[e] _ k
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M _ (G.cells i)).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell (G.cells i)).isOpen.measurableSet] with x hx
  exact stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M _ _ none
    (fun b => iff_of_false (G.interiorFineFaceNode_off e i hl hh b) (fun h => by cases h)) hx

/-- The positive flux of the unnormalized fine-face test is four ninths of its area. -/
def interiorFineFaceMass (e : F) : ℝ := (4 / 9) * ∏ k ∈ Finset.univ.erase e.axis, G.width e.low k

omit [Finite I] in
/-- The flux of the physical normal test is strictly positive. -/
theorem interiorFineFaceMass_pos (e : F) : 0 < G.interiorFineFaceMass e :=
  mul_pos (by norm_num) (Finset.prod_pos fun k _ => G.width_pos e.low k)

open Classical in
/-- The exact weak divergence moments of the fine-face test. Both incident
bricks carry equal and opposite flux, and every other fine moment is zero. -/
theorem interiorFineFaceVelocity_cellFlux (e : F) (i : J) :
    (∫ x in K[i], stokesDivergence Ω (G.interiorFineFaceVelocity e).val x) =
      (if i = e.low then G.interiorFineFaceMass e else 0) -
        if i = e.high then G.interiorFineFaceMass e else 0 := by
  change (∫ x in K[i], stokesDivergence Ω (PiLp.single 2 e.axis w[e]) x) = _
  rw [stokesDivergence_single]
  by_cases hl : i = e.low
  · subst i
    rw [ite_eq_left rfl, ite_eq_right (low_ne_high e), sub_zero,
      integral_congr_ae (G.partial_on e _ _ (G.interiorFineFaceNode_low e) e.axis),
      G.cell_eq]
    exact stokesBrickFaceQ2_integral_partial _ _ (G.width_pos e.low) _ true
  · rw [ite_eq_right hl, zero_sub]
    by_cases hh : i = e.high
    · subst i
      rw [ite_eq_left rfl,
        integral_congr_ae (G.partial_on e _ _ (G.interiorFineFaceNode_high e) e.axis),
        G.cell_eq]
      simp only [cartesianCell]
      rw [stokesBrickFaceQ2_integral_partial _ _ (G.width_pos e.high)]
      simp only [Bool.false_eq_true, ite_false, interiorFineFaceMass, neg_mul]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      exact ((G.tangent_eq ((e.coord_eq k).trans
        (by rw [ite_eq_right (Finset.mem_erase.mp hk).1, add_zero]))).2).symm
    · rw [ite_eq_right hh, neg_zero]
      exact integral_eq_zero_of_ae (G.interiorFineFace_partial_off e i hl hh _)

/-- A correction with prescribed oriented flux through one actual fine face. -/
def interiorFineFaceCorrection (e : F) (t : ℝ) : stokesBrickTaylorHoodVelocity M :=
  (t / G.interiorFineFaceMass e) • G.interiorFineFaceVelocity e

open Classical in
/-- The normalized correction preserves all other fine-cell divergence moments. -/
theorem interiorFineFaceCorrection_cellFlux (e : F) (t : ℝ) (i : J) :
    (∫ x in K[i], stokesDivergence Ω (G.interiorFineFaceCorrection e t).val x) =
      (if i = e.low then t else 0) - if i = e.high then t else 0 := by
  let d := stokesDivergence Ω (G.interiorFineFaceVelocity e).val
  let r := t / G.interiorFineFaceMass e
  have he : stokesDivergence Ω (G.interiorFineFaceCorrection e t).val = r • d :=
    (stokesDivergence Ω).map_smul _ _
  rw [he]
  calc
    _ = ∫ x in K[i], r * d x := by
      apply integral_congr_ae
      have hm := Measure.restrict_mono (M.partition.cell_le (G.cells i)) (le_refl volume)
      filter_upwards [ae_mono hm (Lp.coeFn_smul r d)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [integral_const_mul]
      change r * (∫ x in K[i], stokesDivergence Ω (G.interiorFineFaceVelocity e).val x) = _
      rw [G.interiorFineFaceVelocity_cellFlux, mul_sub]
      have hr : r * G.interiorFineFaceMass e = t :=
        div_mul_cancel₀ _ (G.interiorFineFaceMass_pos e).ne'
      simp [mul_ite, hr]

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
