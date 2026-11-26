/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodStability

/-!
# Coarse divergence transfer across fitted triangular interfaces

A transverse quadratic midpoint velocity gives equal and opposite divergence integrals
on the two cells sharing its edge. Across two macroelements, a sum of these velocities
gives the exact coarse pressure test of (3.126) under an interface area bound.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {T : Triangulation Ω}

namespace StokesTriangleInteriorEdge

variable (e : StokesTriangleInteriorEdge T)

private theorem exists_opposite (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  have h : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  exact h a b

/-- The vector from the opposite vertex of the left cell to the start of the edge. -/
def transverseDirection : V :=
  e.left.val e.leftStart - e.left.val (exists_opposite e.leftStart e.leftEnd).choose

/-- The normalized midpoint velocity in the transverse direction. -/
def transverseTest (hfront : T.FrontierSubsetEdges) : stokesTriangleP2Velocity T hfront :=
  e.normalizedMidpointVelocity hfront e.transverseDirection

/-- The positive left-cell divergence integral of the normalized transverse test. -/
def transverseFlux : ℝ :=
  (Real.sqrt e.weight)⁻¹ * (2 * stokesTriangleTwiceArea T e.left / 3)

/-- The transverse flux is strictly positive. -/
theorem transverseFlux_pos : 0 < e.transverseFlux := by
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 e.weight_pos))
    (div_pos (mul_pos two_pos (stokesTriangleTwiceArea_pos T _)) (by norm_num))

private theorem normalizedMidpointVelocity_integral (hfront : T.FrontierSubsetEdges) (direction : V)
    (i : T.elems) :
    (∫ x in T.K i, stokesDivergence Ω (e.normalizedMidpointVelocity hfront direction).val x) =
      (Real.sqrt e.weight)⁻¹ *
        (∫ x in T.K i, stokesDivergence Ω
          (e.midpointVelocity hfront direction).val x) := by
  let v := (e.midpointVelocity hfront direction).val
  let r := (Real.sqrt e.weight)⁻¹
  change (∫ x in T.K i, stokesDivergence Ω (r • v) x) = _
  rw [map_smul, ← integral_const_mul]
  apply integral_congr_ae
  exact (Lp.coeFn_smul r (stokesDivergence Ω v)).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))

/-- The integrated weak divergence on the left triangle equals the transverse flux. -/
theorem transverseTest_integral_left (hfront : T.FrontierSubsetEdges) :
    (∫ x in T.K e.left, stokesDivergence Ω (e.transverseTest hfront).val x) =
      e.transverseFlux := by
  rw [transverseTest, e.normalizedMidpointVelocity_integral,
    integral_congr_ae (e.midpointVelocity_divergence_ae_left hfront _)]
  unfold transverseDirection transverseFlux
  rw [stokesTriangleMidpoint_integral_fderiv_transverse T e.left e.left_ne
    (exists_opposite e.leftStart e.leftEnd).choose_spec.1
    (exists_opposite e.leftStart e.leftEnd).choose_spec.2]

/-- Every cell off the two-cell support has zero integrated weak divergence. -/
theorem transverseTest_integral_zero (hfront : T.FrontierSubsetEdges) (i : T.elems)
    (hi : i ≠ e.left) (hj : i ≠ e.right) :
    (∫ x in T.K i, stokesDivergence Ω (e.transverseTest hfront).val x) = 0 := by
  rw [transverseTest, e.normalizedMidpointVelocity_integral, integral_congr_ae
    (e.midpointVelocity_divergence_ae_zero hfront _ i hi hj)]
  simp

private theorem sum_incidentCells (f : T.elems → ℝ)
    (hf : ∀ i, i ≠ e.left → i ≠ e.right → f i = 0) :
    ∑ i, f i = f e.left + f e.right := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({e.left, e.right} : Finset T.elems))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using e.ne_cells),
      Finset.sum_singleton]
  · intro i _ hi
    exact hf i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))

private theorem normalizedTest_integral_left_zero (hfront : T.FrontierSubsetEdges) :
    (∫ x in T.K e.left, stokesDivergence Ω (e.normalizedTest hfront).val x) = 0 := by
  have h := stokesTriangleMidpoint_tangential_cell T e.left e.left_ne (fun _ => 1)
  simp only [one_mul, stokesTriangleLocalBarycentric_sum, sub_self, mul_zero] at h
  rw [normalizedTest, e.normalizedMidpointVelocity_integral,
    integral_congr_ae (e.midpointVelocity_divergence_ae_left hfront _), tangent, h, mul_zero]

private theorem normalizedTest_integral_off_edge (hfront : T.FrontierSubsetEdges) (i : T.elems)
    (hl : i ≠ e.left) (hr : i ≠ e.right) :
    (∫ x in T.K i, stokesDivergence Ω (e.normalizedTest hfront).val x) = 0 := by
  rw [normalizedTest, e.normalizedMidpointVelocity_integral,
    integral_congr_ae (e.midpointVelocity_divergence_ae_zero hfront _ i hl hr)]
  simp

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- Zero exterior trace balances the two incident fluxes. The signed right-cell
divergence integral is the negative of the left-cell integral. -/
theorem transverseTest_integral_right (hfront : T.FrontierSubsetEdges) :
    (∫ x in T.K e.right, stokesDivergence Ω (e.transverseTest hfront).val x) =
      -e.transverseFlux := by
  let v := (e.transverseTest hfront).val
  have hm := stokesDivergence_mem_meanZero_of_zeroBoundary (Ω := Ω)
    ⟨v, stokesTriangleP2Velocity_le_zeroBoundary T hfront (e.transverseTest hfront).property⟩
  have hzero : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
    (mem_stokesMeanZeroPressure_iff_inner Ω (stokesDivergence Ω v)).mp hm
  rw [← stokesTriangleMacroExpansion_one T (fun _ => ()),
    stokesPressureForm_triangleMacroExpansion] at hzero
  simp only [one_mul] at hzero
  rw [e.sum_incidentCells _ (e.transverseTest_integral_zero hfront),
    e.transverseTest_integral_left] at hzero
  linarith only [hzero]

/-- The normalized tangential test has zero weak divergence moment on
each triangle. It therefore tests the continuous part of an enriched pressure
without coupling to its cell-constant part. -/
theorem normalizedTest_integral_eq_zero (hfront : T.FrontierSubsetEdges) (i : T.elems) :
    (∫ x in T.K i, stokesDivergence Ω (e.normalizedTest hfront).val x) = 0 := by
  by_cases hl : i = e.left
  · exact hl ▸ e.normalizedTest_integral_left_zero hfront
  by_cases hr : i = e.right
  · subst i
    let v := (e.normalizedTest hfront).val
    have hm := stokesDivergence_mem_meanZero_of_zeroBoundary (Ω := Ω)
      ⟨v, stokesTriangleP2Velocity_le_zeroBoundary T hfront (e.normalizedTest hfront).property⟩
    have hzero : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
      (mem_stokesMeanZeroPressure_iff_inner Ω (stokesDivergence Ω v)).mp hm
    rw [← stokesTriangleMacroExpansion_one T (fun _ => ()),
      stokesPressureForm_triangleMacroExpansion] at hzero
    simp only [one_mul] at hzero
    rwa [e.sum_incidentCells _ (e.normalizedTest_integral_off_edge hfront),
      e.normalizedTest_integral_left_zero hfront, zero_add] at hzero
  · exact e.normalizedTest_integral_off_edge hfront i hl hr

/-- Every cell-constant pressure annihilates a normalized tangential midpoint test. -/
theorem normalizedTest_cellConstant_pairing_zero (hfront : T.FrontierSubsetEdges)
    (q : stokesTriangleMacroPressure T id) :
    stokesPressureForm Ω q.val (e.normalizedTest hfront).val = 0 := by
  obtain ⟨c, hc⟩ := q.property
  rw [← hc, stokesPressureForm_triangleMacroExpansion]
  simp [e.normalizedTest_integral_eq_zero hfront]

/-- For any grouping, the transverse test couples the signed coarse pressure
jump across its edge to the positive flux through that edge. -/
theorem transverseTest_pairing (hfront : T.FrontierSubsetEdges) {M : Type*}
    (owner : T.elems → M) (c : M → ℝ) :
    stokesPressureForm Ω (stokesTriangleMacroExpansion T owner c) (e.transverseTest hfront).val =
      (c (owner e.left) - c (owner e.right)) * e.transverseFlux := by
  rw [stokesPressureForm_triangleMacroExpansion, e.sum_incidentCells,
    e.transverseTest_integral_left, e.transverseTest_integral_right]
  · ring
  · intro i hi hj
    rw [e.transverseTest_integral_zero hfront i hi hj, mul_zero]

end StokesTriangleInteriorEdge

/-- A finite weighted sum of transverse midpoint velocities pairs with physical
coarse pressures through the signed jumps across its selected edges. -/
theorem stokesTriangle_transverseTest_sum_pairing
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] {M E : Type*} [Fintype E]
    (owner : T.elems → M) (side : E → StokesTriangleInteriorEdge T)
    (hfront : T.FrontierSubsetEdges) (c : M → ℝ) (a : E → ℝ) :
    stokesPressureForm Ω (stokesTriangleMacroExpansion T owner c)
      (∑ e, a e • ((side e).transverseTest hfront).val) =
      ∑ e, a e * ((c (owner (side e).left) - c (owner (side e).right)) *
        (side e).transverseFlux) := by
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, StokesTriangleInteriorEdge.transverseTest_pairing]

/-- The selected interface edges incident to a cell. -/
def stokesTriangleInterfaceIncidentEdges {E : Type*} [Fintype E]
    (side : E → StokesTriangleInteriorEdge T) (i : T.elems) : Finset E := by
  classical
  exact Finset.univ.filter fun e => i = (side e).left ∨ i = (side e).right

/-- Membership in the selected incident edges means the cell is one of the two neighbors. -/
@[simp]
theorem mem_stokesTriangleInterfaceIncidentEdges {E : Type*} [Fintype E]
    (side : E → StokesTriangleInteriorEdge T) (i : T.elems) (e : E) :
    e ∈ stokesTriangleInterfaceIncidentEdges side i ↔
      i = (side e).left ∨ i = (side e).right := by
  classical
  simp [stokesTriangleInterfaceIncidentEdges]

/-- The reduced area of two groups is their area product divided by their total area. -/
def stokesTriangleTwoGroupReducedArea (T : Triangulation Ω) (owner : T.elems → Fin 2) : ℝ :=
  let A := stokesTriangleMacroArea T owner 0
  let B := stokesTriangleMacroArea T owner 1
  A * B / (A + B)

/-- A selected interface from group zero to group one, with bounds on the direction
scaling, cell incidence, and the reduced area relative to its squared fluxes. -/
structure StokesTriangleTwoGroupInterface (T : Triangulation Ω) (owner : T.elems → Fin 2)
    (E : Type*) [Fintype E] (ρ κ : ℝ) (N : ℕ) where
  side : E → StokesTriangleInteriorEdge T
  left_owner : ∀ e, owner (side e).left = 0
  right_owner : ∀ e, owner (side e).right = 1
  shape : ∀ e, let s := side e
    ‖s.transverseDirection‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
      ‖s.transverseDirection‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ
  incidence : ∀ i, (stokesTriangleInterfaceIncidentEdges side i).card ≤ N
  area_le : stokesTriangleTwoGroupReducedArea T owner ≤ κ * ∑ e, (side e).transverseFlux ^ 2

private theorem area_pos_of_cell {M : Type*} (owner : T.elems → M) (i : T.elems) :
    0 < stokesTriangleMacroArea T owner (owner i) := by
  classical
  have hi : 0 < volume.real (T.K i) := by
    have h := stokesTriangleTwiceArea_pos T i
    rw [stokesTriangleTwiceArea_eq_measure] at h
    linarith only [h]
  apply hi.trans_le
  exact Finset.single_le_sum (fun _ _ => measureReal_nonneg) (by simp)

/-- A single crossing edge supplies a two-group interface when the area of group zero
and the two-cell area factor are each bounded by multiples of the left cell's determinant
factor. The incidence bound is one. -/
def StokesTriangleTwoGroupInterface.of_singleEdge (owner : T.elems → Fin 2)
    (e : StokesTriangleInteriorEdge T) (hl : owner e.left = 0) (hr : owner e.right = 1)
    {ρ ℓ μ : ℝ} (hℓ : 0 ≤ ℓ)
    (hshape :
      ‖e.transverseDirection‖ * ‖(T.linearPart e.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
      ‖e.transverseDirection‖ * ‖(T.linearPart e.right).symm.toContinuousLinearMap‖ ≤ ρ)
    (harea : stokesTriangleMacroArea T owner 0 ≤ ℓ * stokesTriangleTwiceArea T e.left)
    (hweight : e.weight ≤ μ * stokesTriangleTwiceArea T e.left) :
    StokesTriangleTwoGroupInterface T owner Unit ρ (9 * ℓ * μ / 4) 1 where
  side := fun _ => e
  left_owner := fun _ => hl
  right_owner := fun _ => hr
  shape := fun _ => hshape
  incidence i := (Finset.card_le_univ _).trans_eq (Fintype.card_unit)
  area_le := by
    let A := stokesTriangleMacroArea T owner 0
    let B := stokesTriangleMacroArea T owner 1
    let D := stokesTriangleTwiceArea T e.left
    have hA : 0 < A := by
      simpa only [A, hl] using area_pos_of_cell owner e.left
    have hB : 0 < B := by
      simpa only [B, hr] using area_pos_of_cell owner e.right
    have hD : 0 < D := stokesTriangleTwiceArea_pos T e.left
    have hflux : e.transverseFlux ^ 2 * e.weight = 4 / 9 * D ^ 2 := by
      rw [StokesTriangleInteriorEdge.transverseFlux, mul_pow, inv_pow,
        Real.sq_sqrt e.weight_pos.le]
      field_simp [e.weight_pos.ne']
      ring
    change A * B / (A + B) ≤ (9 * ℓ * μ / 4) * ∑ _ : Unit, e.transverseFlux ^ 2
    simp only [Fintype.sum_unique]
    calc
      _ ≤ A := by
        apply (div_le_iff₀ (add_pos hA hB)).2
        nlinarith only [sq_nonneg A]
      _ ≤ ℓ * D := harea
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ hD
        have h := mul_le_mul_of_nonneg_right hweight (sq_nonneg e.transverseFlux)
        have he : e.weight * e.transverseFlux ^ 2 = 4 / 9 * D ^ 2 :=
          (mul_comm _ _).trans hflux
        rw [he] at h
        nlinarith only [mul_le_mul_of_nonneg_left h
          (show 0 ≤ 9 * ℓ / 4 by positivity)]

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

private theorem twoGroups_norm_sq (owner : T.elems → Fin 2) (c : Fin 2 → ℝ)
    (hpos : 0 < stokesTriangleMacroArea T owner 0 + stokesTriangleMacroArea T owner 1)
    (hc : stokesTriangleMacroExpansion T owner c ∈ stokesMeanZeroPressure Ω) :
    ‖stokesTriangleMacroExpansion T owner c‖ ^ 2 =
      stokesTriangleTwoGroupReducedArea T owner * (c 0 - c 1) ^ 2 := by
  have hz := (stokesTriangleMacroExpansion_mem_meanZero_iff T owner c).mp hc
  rw [stokesTriangleMacroExpansion_norm_sq, Fin.sum_univ_two, stokesTriangleTwoGroupReducedArea]
  rw [Fin.sum_univ_two] at hz
  let A := stokesTriangleMacroArea T owner 0
  let B := stokesTriangleMacroArea T owner 1
  change c 0 ^ 2 * A + c 1 ^ 2 * B = A * B / (A + B) * (c 0 - c 1) ^ 2
  change c 0 * A + c 1 * B = 0 at hz
  have hd : A + B ≠ 0 := hpos.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  calc
    _ = A * B * (c 0 - c 1) ^ 2 + (c 0 * A + c 1 * B) ^ 2 := by ring
    _ = _ := by rw [hz]; ring

set_option maxHeartbeats 1000000 in
-- The assembled velocity subtype and the ambient Sobolev norm occur throughout the estimates.
/-- The two-group form of the coarse pressure test in (3.126) of [elman2014finite].
Orient a nonempty finite family of fitted interface edges from group zero to group one.
If the reduced group area is at most $\kappa$ times the sum of their squared normalized
fluxes, a linear combination of the assembled quadratic midpoint velocities gives the
exact pressure pairing. The norm bound depends on $\kappa$, the direction scaling bound,
the cell incidence bound, and the homogeneous velocity coercivity. -/
theorem stokesTriangle_coarseDivergenceTest_twoGroups (hfront : T.FrontierSubsetEdges)
    (owner : T.elems → Fin 2) {E : Type*} [Fintype E] [Nonempty E]
    {ρ κ α : ℝ} {N : ℕ} (I : StokesTriangleTwoGroupInterface T owner E ρ κ N)
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hα : 0 < α)
    (hcoer : ∀ v : stokesTriangleP2Velocity T hfront,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v.val v.val)
    (p : stokesTriangleMacroPressure T owner) (hp : p.val ∈ stokesMeanZeroPressure Ω) :
    ∃ v : stokesTriangleP2Velocity T hfront,
      ‖v‖ ≤ Real.sqrt (κ * (N * (512 * ρ ^ 2) / α)) * ‖p‖ ∧
        stokesPressureForm Ω p.val v.val = ‖p‖ ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := p.property
  let side := I.side
  let S := ∑ e, (side e).transverseFlux ^ 2
  let B := N * (512 * ρ ^ 2)
  let X := stokesTriangleP2Velocity T hfront
  let u (e : E) : X := (side e).transverseTest hfront
  let δ := c 0 - c 1
  let z : X := ∑ e, (δ * (side e).transverseFlux) • u e
  let Q := S * δ ^ 2
  obtain ⟨e⟩ := ‹Nonempty E›
  have ha₀ := area_pos_of_cell owner (side e).left
  have ha₁ := area_pos_of_cell owner (side e).right
  rw [I.left_owner] at ha₀
  rw [I.right_owner] at ha₁
  have hnorm := twoGroups_norm_sq owner c (add_pos ha₀ ha₁) (hc.symm ▸ hp)
  rw [hc] at hnorm
  have hpQ : ‖p‖ ^ 2 ≤ κ * Q :=
    hnorm.le.trans ((mul_le_mul_of_nonneg_right I.area_le (sq_nonneg δ)).trans_eq (by
      dsimp only [Q]; ring))
  have hzval : z.val = ∑ e, (δ * (side e).transverseFlux) • (u e).val := by
    change X.subtype z = _
    dsimp only [z]
    rw [map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  have hpair : stokesPressureForm Ω p.val z.val = Q := by
    rw [← hc, hzval]
    change stokesPressureForm Ω (stokesTriangleMacroExpansion T owner c)
      (∑ e, (δ * (side e).transverseFlux) • ((side e).transverseTest hfront).val) = _
    rw [stokesTriangle_transverseTest_sum_pairing]
    simp only [side, I.left_owner, I.right_owner]
    dsimp only [Q, S, δ]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have henergy : α * ‖z‖ ^ 2 ≤ B * Q := by
    refine (hcoer z).trans ?_
    rw [hzval]
    refine (stokesTriangle_patchEnergy_sum_le T (stokesTriangleInterfaceIncidentEdges side)
      N I.incidence (fun e => (u e).val) ?_ (512 * ρ ^ 2) ?_
      (fun e => δ * (side e).transverseFlux)).trans_eq ?_
    · intro i e hi a
      have h : ¬ (i = (side e).left ∨ i = (side e).right) := by simpa using hi
      exact (side e).normalizedMidpointVelocity_ae_zero hfront _ i
        (fun he => h (.inl he)) (fun he => h (.inr he)) a
    · intro e
      exact (side e).normalizedMidpointVelocity_energy_le hfront _ hρ
        (I.shape e).1 (I.shape e).2
    · change B * (∑ e, (δ * (side e).transverseFlux) ^ 2) = B * (S * δ ^ 2)
      apply congrArg (B * ·)
      dsimp only [S]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  by_cases hpzero : p = 0
  · exact ⟨0, by simp [hpzero], by simp [hpzero]⟩
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpzero)
  have hQ : 0 < Q := by
    by_contra! hn
    exact hp2.not_ge (hpQ.trans (mul_nonpos_of_nonneg_of_nonpos hκ hn))
  let a := ‖p‖ ^ 2 / Q
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) hQ.le
  have haκ : a ≤ κ := (div_le_iff₀ hQ).2 hpQ
  have haQ : a * Q = ‖p‖ ^ 2 := div_mul_cancel₀ _ hQ.ne'
  have hB : 0 ≤ B / α := by dsimp only [B]; positivity
  refine ⟨a • z, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ hB), norm_smul, Real.norm_of_nonneg ha, mul_pow]
    have hz : ‖z‖ ^ 2 ≤ (B / α) * Q := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hα).2
      simpa only [mul_comm α] using henergy
    calc
      a ^ 2 * ‖z‖ ^ 2 ≤ a ^ 2 * ((B / α) * Q) :=
        mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ = a * (B / α) * ‖p‖ ^ 2 := by rw [← haQ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haκ hB) (sq_nonneg _)
  · change stokesPressureForm Ω p.val (a • z.val) = _
    rw [map_smul, smul_eq_mul, hpair, haQ]

set_option maxHeartbeats 1000000 in
-- Elaborating the uniform pressure split instantiates two finite edge index types.
/-- A family of fitted triangular Taylor–Hood meshes with two macroelements per mesh
has a uniform pressure inf–sup constant when the internal macroelement estimates and
the transverse interface bounds are uniform. -/
theorem stokesTriangleP2P1_uniformInfSup_twoGroups
    (hbounded : Bornology.IsBounded (Ω : Set V))
    {ρ σ τ κ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (N K L : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∃ β > 0, ∀ (T : Triangulation Ω) (hfront : T.FrontierSubsetEdges)
      {E I : Type*} [Fintype E] [Fintype I] [Nonempty I]
      (G : StokesTriangleMacroelementCover T (Fin 2) E),
      (∀ e, let s := G.side e
        ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
          ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ) →
      (∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight) →
      (∀ i, (G.incidentRows i).card ≤ N) →
      (∀ e, (G.assignedVertices e).card ≤ K) →
      StokesTriangleTwoGroupInterface T G.owner I τ κ L →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨R, hR, hΩ⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let C := Real.sqrt (κ * (L * (512 * τ ^ 2) / α))
  obtain ⟨β, hβ, hInf⟩ :=
    stokesTriangleP2P1_uniformInfSup Ω hbounded hρ hσ (C := C) (Real.sqrt_nonneg _) N K hN hK
  refine ⟨β, hβ, ?_⟩
  intro T hfront E I _ _ _ G hshape harea hcount hassign Γ p
  apply hInf T hfront G hshape harea hcount hassign _ p
  intro q hq
  have h : ∃ v : stokesTriangleP2Velocity T hfront,
      ‖v‖ ≤ C * ‖q‖ ∧ stokesPressureForm Ω q.val v.val = ‖q‖ ^ 2 :=
    stokesTriangle_coarseDivergenceTest_twoGroups hfront G.owner Γ hτ hκ hα
      (fun v => hcoer v.val (stokesTriangleP2Velocity_le_zeroBoundary _ _ v.property)) q hq
  exact h

end

end ElmanSilvesterWathen.Chapter03
