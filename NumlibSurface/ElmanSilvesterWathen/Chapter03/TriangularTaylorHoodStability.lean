/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMacroPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit

/-! # Enclosed Taylor–Hood stability from physical triangular macroelements -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "P[" Ω "]" => StokesPressure Ω

variable {Ω : Opens V} {T : Triangulation Ω} {M E : Type*}

/-- Geometric data for a partition into triangular macroelements with a
distinguished vertex in each group. Every other vertex of a group is
joined to the distinguished vertex by a whole interior side of that
group. The assignment at the distinguished vertex is immaterial. -/
structure StokesTriangleMacroelementCover (T : Triangulation Ω) (M E : Type*) where
  owner : T.elems → M
  center : M → V
  side : E → StokesTriangleInteriorEdge T
  row : T.elems × Fin 3 → E
  row_left_owner : ∀ i j, owner (side (row (i, j))).left = owner i
  row_right_owner : ∀ i j, owner (side (row (i, j))).right = owner i
  endpoints : ∀ i j, i.val j ≠ center (owner i) →
    let e := side (row (i, j))
    e.left.val e.leftStart = center (owner i) ∧ e.left.val e.leftEnd = i.val j

namespace StokesTriangleMacroelementCover

variable [Finite M] [Fintype E] (G : StokesTriangleMacroelementCover T M E)

/-- Label the whole interior side tests that meet one cell. -/
def incidentRows (i : T.elems) : Finset E := by
  classical
  exact Finset.univ.filter fun e => i = (G.side e).left ∨ i = (G.side e).right

/-- The cell-vertex entries that use a side's pressure moment. -/
def assignedVertices (e : E) : Finset (T.elems × Fin 3) := by
  classical
  exact Finset.univ.filter fun k => G.row k = e

private theorem integral_fluctuation_le (w : T.polySpace 2 1) (i : T.elems) (z : V) (r : P[Ω])
    (hr : (r : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => T.polySpaceRep 2 w x - T.polySpaceRep 2 w z) :
    (∫ x in T.K i, r x * r x) ≤
      (3 * volume.real (T.K i)) *
        ∑ j, (T.polySpaceRep 2 w (i.val j) - T.polySpaceRep 2 w z) ^ 2 := by
  let δ (j : Fin 3) := T.polySpaceRep 2 w (i.val j) - T.polySpaceRep 2 w z
  let B := 3 * ∑ j, δ j ^ 2
  have hbound : ∀ᵐ x ∂volume.restrict (T.K i), r x * r x ≤ B := by
    filter_upwards [hr, ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hxK
    have hsum : T.polySpaceRep 2 w x - T.polySpaceRep 2 w z =
        ∑ j, δ j * stokesTriangleLocalBarycentric T i j x := by
      simp only [δ, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        stokesTriangleLocalBarycentric_sum T i x, mul_one]
      rw [← stokesTriangleP1Pressure_cell T w i (T.K_subset_closedK i hxK)]
    rw [hx, hsum, ← pow_two]
    calc
      _ ≤ (Finset.univ.card : ℝ) * ∑ j, (δ j * stokesTriangleLocalBarycentric T i j x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
          (s := Finset.univ) (f := fun j => δ j * stokesTriangleLocalBarycentric T i j x)
      _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_fin]
        change (3 : ℝ) * _ ≤ 3 * _
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
        obtain ⟨h₀, h₁⟩ := stokesTriangleLocalBarycentric_mem_unit T i hxK j
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h₀ h₁)
  let : IsFiniteMeasure (volume.restrict (T.K i)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (T.K_subset_closedK i)).trans_lt (T.isCompact_closedK i).measure_lt_top
  have hint : Integrable (fun x => r x * r x) (volume.restrict (T.K i)) :=
    ((Lp.memLp r).integrable_mul (Lp.memLp r)).mono_measure
      (Measure.restrict_mono (T.K_subset i) le_rfl)
  calc
    _ ≤ ∫ _ : V, B ∂volume.restrict (T.K i) :=
      integral_mono_ae hint (integrable_const _) hbound
    _ = _ := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]; dsimp [B]; ring

omit [Finite M] [Fintype E] in
private theorem nodalDifference_sq_le (hfront : T.FrontierSubsetEdges) (w : T.polySpace 2 1)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (harea : ∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight)
    (i : T.elems) (j : Fin 3) :
    stokesTriangleTwiceArea T i *
      (T.polySpaceRep 2 w (i.val j) - T.polySpaceRep 2 w (G.center (G.owner i))) ^ 2 ≤
    36 * σ * stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0)
      ((G.side (G.row (i, j))).normalizedTest hfront).val ^ 2 := by
  by_cases h : i.val j = G.center (G.owner i)
  · simp only [h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  obtain ⟨hs, ht⟩ := G.endpoints i j h
  let e := G.side (G.row (i, j))
  change stokesTriangleTwiceArea T i * _ ≤
    36 * σ * stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0) (e.normalizedTest hfront).val ^ 2
  rw [e.normalizedTest_row hfront w]
  change e.left.val e.leftStart = _ at hs
  change e.left.val e.leftEnd = _ at ht
  rw [hs, ht, mul_pow, div_pow, Real.sq_sqrt e.weight_pos.le]
  refine (mul_le_mul_of_nonneg_right (harea i j) (sq_nonneg _)).trans_eq ?_
  ring

omit [Finite M] in
private theorem sum_assignedRows_le (N : ℕ) (hn : ∀ e, (G.assignedVertices e).card ≤ N)
    (f : E → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ i : T.elems, ∑ j : Fin 3, f (G.row (i, j))) ≤ N * ∑ e, f e := by
  classical
  rw [← Fintype.sum_prod_type (fun k : T.elems × Fin 3 => f (G.row k)), Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ G.row (fun k => f (G.row k))]
  refine Finset.sum_le_sum fun e _ => ?_
  change (∑ k ∈ G.assignedVertices e, f (G.row k)) ≤ _
  have he (k) (hk : k ∈ G.assignedVertices e) : G.row k = e :=
    (Finset.mem_filter.mp hk).2
  rw [Finset.sum_congr rfl (fun k hk => congrArg f (he k hk)), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn e) (hf e)

private theorem fluctuation_norm_sq_le_moments (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (harea : ∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight)
    (N : ℕ) (hn : ∀ e, (G.assignedVertices e).card ≤ N) :
    let p := weakDeriv (w : H[Ω]) 0
    let A := stokesTriangleMacroPressure T G.owner
    ‖p - A.starProjection p‖ ^ 2 ≤
      (54 * σ * N) * ∑ e, stokesPressureForm Ω p ((G.side e).normalizedTest hfront).val ^ 2 := by
  classical
  let p := weakDeriv (w : H[Ω]) 0
  let A := stokesTriangleMacroPressure T G.owner
  let c (m : M) := T.polySpaceRep 2 w (G.center m)
  let g := stokesTriangleMacroExpansion T G.owner c
  let r := p - g
  let mom (e : E) := stokesPressureForm Ω p ((G.side e).normalizedTest hfront).val
  have hA : g ∈ A := ⟨c, rfl⟩
  have hproj : ‖p - A.starProjection p‖ ≤ ‖r‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le_of_le (c := (⟨g, hA⟩ : A)) ⟨0, ?_⟩ le_rfl
    rintro x ⟨y, hy⟩
    rw [← hy]
    exact norm_nonneg _
  change ‖p - A.starProjection p‖ ^ 2 ≤ (54 * σ * N) * ∑ e, mom e ^ 2
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hproj).trans ?_
  rw [L2.norm_sq_eq_integral_sq]
  have he : (∫ x in (Ω : Set V), r x ^ 2) =
      ∑ i, ∫ x in T.K i, r x * r x := by
    have hs := (StokesElementPartition.ofTriangulation T).integral_mul_eq_sum r r
    change (∫ x in (Ω : Set V), r x * r x) = ∑ i, ∫ x in T.K i, r x * r x at hs
    simpa only [pow_two] using hs
  rw [he]
  have hr (i : T.elems) : (r : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => T.polySpaceRep 2 w x - c (G.owner i) := by
    refine ((Lp.coeFn_sub p g).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans ?_
    exact ((T.fn_ae_eq_polySpaceRep 2 w).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).sub
      (stokesTriangleMacroExpansion_ae T G.owner c i)
  have hc (i : T.elems) : (∫ x in T.K i, r x * r x) ≤
      (54 * σ) * ∑ j : Fin 3, mom (G.row (i, j)) ^ 2 := by
    refine (integral_fluctuation_le w i (G.center (G.owner i)) r (hr i)).trans ?_
    have hD := stokesTriangleTwiceArea_eq_measure T i
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (G.nodalDifference_sq_le hfront w hσ harea i j)
      (by norm_num : 0 ≤ (3 / 2 : ℝ))
    rw [hD] at h
    nlinarith only [h]
  calc
    _ ≤ ∑ i : T.elems, (54 * σ) * ∑ j : Fin 3, mom (G.row (i, j)) ^ 2 :=
      Finset.sum_le_sum fun i _ => hc i
    _ = (54 * σ) * ∑ i : T.elems, ∑ j : Fin 3, mom (G.row (i, j)) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (54 * σ) * (N * ∑ e, mom e ^ 2) :=
      mul_le_mul_of_nonneg_left (G.sum_assignedRows_le N hn _ fun _ => sq_nonneg _)
        (by positivity)
    _ = _ := by ring


/-- The midpoint fluctuation bound applies to the dual norm of another
pressure with the same physical tangential midpoint moments. -/
theorem fluctuation_le_dual_of_agree (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) (q : P[Ω])
    (hagree : ∀ e, let u := ((G.side e).normalizedTest hfront).val
      stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0) u = stokesPressureForm Ω q u)
    {ρ σ α : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hα : 0 < α)
    (hshape : ∀ e, let s := G.side e
      ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
        ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ)
    (harea : ∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight)
    (N K : ℕ) (hN : ∀ i, (G.incidentRows i).card ≤ N)
    (hK : ∀ e, (G.assignedVertices e).card ≤ K)
    (hcoer : ∀ v : stokesTriangleP2Velocity T hfront,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v.val v.val) :
    let p := weakDeriv (w : H[Ω]) 0
    let X := stokesTriangleP2Velocity T hfront
    let A := stokesTriangleMacroPressure T G.owner
    ‖p - A.starProjection p‖ ≤
      Real.sqrt ((54 * σ * K) * (N * (512 * ρ ^ 2) / α)) *
        ‖(stokesPressureForm Ω q).comp X.subtypeL‖ := by
  let p := weakDeriv (w : H[Ω]) 0
  let X := stokesTriangleP2Velocity T hfront
  let A := stokesTriangleMacroPressure T G.owner
  let u (e : E) : X := (G.side e).normalizedTest hfront
  let B := (N : ℝ) * (512 * ρ ^ 2)
  have hb (e : E) : stokesVelocityForm Ω (u e).val (u e).val ≤ 512 * ρ ^ 2 :=
    (G.side e).normalizedTest_energy_le hfront hρ (hshape e).1 (hshape e).2
  have hlocal (i : T.elems) (e : E) (he : e ∉ G.incidentRows i) (a : Fin 2) :
      fn ((u e).val a) =ᵐ[volume.restrict (T.K i)] 0 := by
    classical
    have h : ¬ (i = (G.side e).left ∨ i = (G.side e).right) := by
      simpa [incidentRows] using he
    exact (G.side e).normalizedTest_ae_zero hfront i
      (fun h' => h (.inl h')) (fun h' => h (.inr h')) a
  have hm := stokesRectangle_pressureMoments_sq_le X u hα (show 0 ≤ B by
    dsimp only [B]
    positivity) hcoer
      (stokesTriangle_patchEnergy_sum_le T G.incidentRows N hN (fun e => (u e).val)
        hlocal _ hb) q
  have hdiff := G.fluctuation_norm_sq_le_moments hfront w hσ harea K hK
  dsimp only at hdiff
  simp_rw [hagree] at hdiff
  have h := hdiff.trans
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ (54 * σ * K) by positivity))
  change ‖p - A.starProjection p‖ ≤ Real.sqrt ((54 * σ * K) * (B / α)) * _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by dsimp only [B]; positivity)]
  simpa only [mul_assoc] using h


/-- The normalized physical midpoint tests control the (L^2) fluctuation
orthogonal to the macroelement constants. -/
theorem fluctuation_le_dual (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) {ρ σ α : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hα : 0 < α)
    (hshape : ∀ e, let s := G.side e
      ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
        ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ)
    (harea : ∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight)
    (N K : ℕ) (hN : ∀ i, (G.incidentRows i).card ≤ N)
    (hK : ∀ e, (G.assignedVertices e).card ≤ K)
    (hcoer : ∀ v : stokesTriangleP2Velocity T hfront,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v.val v.val) :
    let p := weakDeriv (w : H[Ω]) 0
    let X := stokesTriangleP2Velocity T hfront
    let A := stokesTriangleMacroPressure T G.owner
    ‖p - A.starProjection p‖ ≤
      Real.sqrt ((54 * σ * K) * (N * (512 * ρ ^ 2) / α)) *
        ‖(stokesPressureForm Ω p).comp X.subtypeL‖ :=
  G.fluctuation_le_dual_of_agree hfront w (weakDeriv (w : H[Ω]) 0)
    (fun _ => rfl) hρ hσ hα hshape harea N K hN hK hcoer

end StokesTriangleMacroelementCover

private theorem test_of_dual_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y →L[ℝ] ℝ) {r S : ℝ} (hr : 0 ≤ r) (hS : 0 < S) (h : r ≤ S * ‖F‖) :
    ∃ v : Y, ‖v‖ ≤ r ∧ (2 * S)⁻¹ * r ^ 2 ≤ F v := by
  rcases hr.eq_or_lt with he | hpos
  · exact ⟨0, by simp [← he]⟩
  have hF : 0 < ‖F‖ := by
    by_contra! hn
    exact hpos.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hS.le hn))
  have hlt : (2 * S)⁻¹ * r < ‖F‖ := by
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 2 * S)]
    nlinarith only [h, mul_pos hS hF]
  obtain ⟨v, hv, hm⟩ := F.exists_lt_apply_of_lt_opNorm hlt
  have hv₀ : F v ≠ 0 := by
    have hm₀ : 0 < ‖F v‖ := (by positivity : 0 < (2 * S)⁻¹ * r).trans hm
    exact norm_pos_iff.mp hm₀
  let a := r * ‖F v‖ / F v
  have ha : ‖a‖ = r := by
    dsimp only [a]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hr, abs_abs]
    exact mul_div_cancel_right₀ _ (abs_ne_zero.mpr hv₀)
  refine ⟨a • v, ?_, ?_⟩
  · rw [norm_smul, ha]
    exact mul_le_of_le_one_right hr hv.le
  · rw [map_smul, smul_eq_mul]
    change (2 * S)⁻¹ * r ^ 2 ≤ (r * ‖F v‖ / F v) * F v
    rw [div_mul_cancel₀ _ hv₀]
    nlinarith only [mul_le_mul_of_nonneg_left hm.le hr]

set_option maxHeartbeats 2500000 in
-- The finite element, projection and pressure gauge live in different subtypes.
/-- **Section 3.3.3 and Section 3.4.1** of [elman2014finite].
The actual enclosed triangular Taylor–Hood spaces have a mesh-uniform
pressure inf–sup bound under the stated geometric macroelement conditions
and a uniform right test for the mean-zero macroelement constants.
The coarse test is needed only for the discontinuous constants on the
macroelement partition. The local fluctuations are controlled by the
assembled quadratic midpoint velocities. -/
theorem stokesTriangleP2P1_uniformInfSup (Ω : Opens V)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    {ρ σ C : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hC : 0 ≤ C)
    (N K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∃ β > 0, ∀ (T : Triangulation Ω) (hfront : T.FrontierSubsetEdges)
      {M E : Type*} [Finite M] [Fintype E] (G : StokesTriangleMacroelementCover T M E),
      (∀ e, let s := G.side e
        ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
          ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ) →
      (∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight) →
      (∀ i, (G.incidentRows i).card ≤ N) →
      (∀ e, (G.assignedVertices e).card ≤ K) →
      (∀ c : stokesTriangleMacroPressure T G.owner, c.val ∈ stokesMeanZeroPressure Ω →
        ∃ v : stokesTriangleP2Velocity T hfront,
          ‖v‖ ≤ C * ‖c‖ ∧ stokesPressureForm Ω c.val v.val = ‖c‖ ^ 2) →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨R, hR, hΩ⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let S := Real.sqrt ((54 * σ * K) * (N * (512 * ρ ^ 2) / α))
  have hS : 0 < S := by dsimp only [S]; positivity
  obtain ⟨β, hβ, hInf⟩ :=
    macroelementInfSup_of_pressureSplit Ω (inv_pos.mpr (mul_pos two_pos hS)) zero_le_one hC
  refine ⟨β, hβ, ?_⟩
  intro T hfront M E _ _ G hshape harea hcount hassign hcoarse p
  let X := stokesTriangleP2Velocity T hfront
  let Q := stokesTriangleP1MeanZero T
  let A := stokesTriangleMacroPressure T G.owner
  refine hInf X Q A ?_ ?_ p
  · intro q
    let F := (stokesPressureForm Ω q.val).comp X.subtypeL
    have hfl : ‖q.val - A.starProjection q.val‖ ≤ S * ‖F‖ := by
      obtain ⟨w, hw, hq⟩ := q.property.1
      let z : T.polySpace 2 1 := ⟨w, hw⟩
      have he : weakDeriv (z : H[Ω]) 0 = q.val := hq
      simpa only [he] using G.fluctuation_le_dual hfront z hρ.le hσ.le hα hshape harea
        N K hcount hassign (fun v => hcoer v.val
          (stokesTriangleP2Velocity_le_zeroBoundary _ _ v.property))
    obtain ⟨v, hv, hm⟩ := test_of_dual_bound F (norm_nonneg _) hS hfl
    refine ⟨v, ?_, ?_⟩
    · simpa only [one_mul] using hv
    · simpa only [F, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hm
  · intro q
    let c : A := ⟨A.starProjection q.val, A.starProjection_apply_mem q.val⟩
    exact hcoarse c (stokesTriangleMacroPressure_project_meanZero T G.owner ⟨q.val, q.property.2⟩)


/-- On a mesh with a single macroelement, the global pressure gauge removes
the coarse mode. The same geometric estimates give a uniform inf–sup
constant without any coarse divergence transfer. -/
theorem stokesTriangleP2P1_uniformInfSup_onePatch (Ω : Opens V)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (N K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∃ β > 0, ∀ (T : Triangulation Ω) (hfront : T.FrontierSubsetEdges)
      {E : Type*} [Fintype E] (G : StokesTriangleMacroelementCover T Unit E),
      (∀ e, let s := G.side e
        ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
          ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ) →
      (∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight) →
      (∀ i, (G.incidentRows i).card ≤ N) →
      (∀ e, (G.assignedVertices e).card ≤ K) →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm Ω p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨β, hb, h⟩ :=
    stokesTriangleP2P1_uniformInfSup Ω hbounded hρ hσ (C := 0) le_rfl N K hN hK
  refine ⟨β, hb, ?_⟩
  intro T hfront E _ G hshape harea hcount hassign p
  refine h T hfront G hshape harea hcount hassign ?_ p
  intro c hc
  have hz := stokesTriangleMacroPressure_onePatch_eq_zero T c.property hc
  refine ⟨0, by simp, ?_⟩
  have hz' : c = 0 := Subtype.ext hz
  simp [hz']

end

end ElmanSilvesterWathen.Chapter03
