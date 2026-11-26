/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarAveraging
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarVertexStars

/-!
# Shape-uniform nodal discrepancies of physical tetrahedral averaging

The scalar means used at the free vertices are compared along the actual
star graph. The exterior whole facet at a boundary vertex anchors the
comparison to the prescribed zero nodal coefficient.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖
local notation "vol(" i ")" => volume.real K(i)
local notation "A(" i ", " r ")" => stokesTetrahedronFaceArea M i r
local notation "μ(" i ", " r ")" => stokesTetrahedronFaceMeasure M i r
local notation "w(" i ", " k ", " u ")" => stokesTetrahedronRestrictVelocityComponentL M i k u
local notation "m(" i ", " k ", " u ")" => stokesTetrahedronCellMeanL M i (w(i, k, u))
local notation "g(" i ", " k ", " u ")" => gradNorm (w(i, k, u)) ^ 2
local notation "E(" i ", " u ")" => stokesTetrahedronCellVelocityGradientSq M i u

/-- The forward affine chart of a nondegenerate tetrahedron has positive norm. -/
theorem stokesTetrahedronChartScale_pos (i : I) : 0 < h(i) := by
  have h := (M.linear i).toContinuousLinearMap.le_opNorm (single 0 (1 : ℝ))
  have hn : (M.linear i) (single 0 (1 : ℝ)) ≠ 0 :=
    (map_ne_zero_iff (M.linear i) (M.linear i).injective).2 (by simp)
  exact (norm_pos_iff.2 hn).trans_le (by simpa [stokesTetrahedronChartScale] using h)

private theorem volume_pos (i : I) : 0 < vol(i) := by
  rw [stokesTetrahedronCell_volume_real]
  exact div_pos (abs_pos.mpr (LinearEquiv.isUnit_det' (M.linear i).toLinearEquiv).ne_zero)
    (by norm_num)

private theorem edge_norm_le (i : I) (r s : Fin 4) :
    ‖v(i, r) - v(i, s)‖ ≤ 2 * h(i) := by
  have hclosed : IsClosed {x : V | ‖x - v(i, s)‖ ≤ 2 * h(i)} :=
    isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const
  have hsub : closure K(i) ⊆ {x : V | ‖x - v(i, s)‖ ≤ 2 * h(i)} :=
    closure_minimal (fun _ hx => stokesTetrahedron_norm_sub_vertex_le M i s hx) hclosed
  apply hsub
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (p1Node_mem r)

private theorem chartScale_le_edge (i : I) {r s : Fin 4} (hne : r ≠ s) {σ : ℝ}
    (hσ : h(i) * inv(i) ≤ σ) : h(i) ≤ 3 * σ * ‖v(i, r) - v(i, s)‖ := by
  let D := stokesTetrahedronPhysicalBarycentricDerivative M i r
  have he : D (v(i, r) - v(i, s)) = 1 := by
    simp [D, stokesTetrahedronBarycentricDerivative_vertex_sub, hne]
  have hle : 1 ≤ (3 * inv(i)) * ‖v(i, r) - v(i, s)‖ := by
    have h := D.le_opNorm (v(i, r) - v(i, s))
    rw [he, norm_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (stokesTetrahedronBarycentricDerivative_norm_le M i r) (norm_nonneg _))
  calc
    _ ≤ h(i) * (3 * inv(i) * ‖v(i, r) - v(i, s)‖) :=
      le_mul_of_one_le_right (stokesTetrahedronChartScale_pos M i).le hle
    _ = 3 * (h(i) * inv(i)) * ‖v(i, r) - v(i, s)‖ := by ring
    _ ≤ _ := by gcongr

/-- Two cells sharing a whole physical facet have comparable chart sizes
under the bound on the forward and inverse affine charts. -/
theorem StokesTetrahedronInteriorFace.chartScale_comparable
    (F : StokesTetrahedronInteriorFace M) {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, h(i) * inv(i) ≤ σ) :
    h(F.left) ≤ (6 * σ) * h(F.right) ∧ h(F.right) ≤ (6 * σ) * h(F.left) := by
  let l₀ : (Finset.erase (Finset.univ : Finset (Fin 4)) F.leftOpposite : Type) :=
    ⟨F.leftOpposite.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩⟩
  let l₁ : (Finset.erase (Finset.univ : Finset (Fin 4)) F.leftOpposite : Type) :=
    ⟨F.leftOpposite.succAbove 1, Finset.mem_erase.2 ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩⟩
  have hl : l₀.val ≠ l₁.val := Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hr : (F.vertexEquiv l₀).val ≠ (F.vertexEquiv l₁).val := fun he =>
    hl (congrArg Subtype.val (F.vertexEquiv.injective (Subtype.ext he)))
  have he : ‖v(F.left, l₀.val) - v(F.left, l₁.val)‖ =
      ‖v(F.right, (F.vertexEquiv l₀).val) - v(F.right, (F.vertexEquiv l₁).val)‖ := by
    rw [F.vertex_eq l₀, F.vertex_eq l₁]
  constructor
  · refine (chartScale_le_edge M F.left hl (hshape F.left)).trans ?_
    rw [he]
    exact (mul_le_mul_of_nonneg_left (edge_norm_le M F.right _ _)
      (by positivity)).trans_eq (by ring)
  · refine (chartScale_le_edge M F.right hr (hshape F.right)).trans ?_
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (edge_norm_le M F.left _ _)
      (by positivity)).trans_eq (by ring)

/-- Physical volumes and facet areas obey the shape-scaled bounds needed
to compare neighboring cell means. -/
theorem exists_stokesTetrahedron_volume_area_bounds :
    ∃ D : ℝ, 0 < D ∧ ∀ {O : Opens V} {J : Type*} (N : PoissonTetrahedralMesh O J)
      (j : J) (r : Fin 4) {σ : ℝ}, 0 < σ →
      stokesTetrahedronChartScale N j * ‖(N.linear j).symm.toContinuousLinearMap‖ ≤ σ →
      volume.real (N.partition.cell j : Set V) ≤ D * stokesTetrahedronChartScale N j ^ 3 ∧
      stokesTetrahedronChartScale N j ^ 2 ≤ D * σ ^ 3 * stokesTetrahedronFaceArea N j r := by
  obtain ⟨C, hC, hdet⟩ := ContinuousLinearMap.exists_abs_det_le_mul_norm_pow (E := V)
  refine ⟨6 * (C + 1), by positivity, ?_⟩
  intro O J N j r σ hσ hs
  let a := stokesTetrahedronChartScale N j
  let b := ‖(N.linear j).symm.toContinuousLinearMap‖
  let d := |LinearMap.det (N.linear j : V →ₗ[ℝ] V)|
  let e := |LinearMap.det ((N.linear j).symm : V →ₗ[ℝ] V)|
  let W := volume.real (N.partition.cell j : Set V)
  let S := stokesTetrahedronFaceArea N j r
  have hV : W = d / 6 := stokesTetrahedronCell_volume_real N j
  have ha : 0 < a := stokesTetrahedronChartScale_pos N j
  have hW : 0 ≤ W := (volume_pos N j).le
  have hab : 0 ≤ a * b := mul_nonneg ha.le (norm_nonneg _)
  have hda : d ≤ C * a ^ 3 := by
    have hr : (N.linear j).toContinuousLinearMap.toLinearMap = (N.linear j : V →ₗ[ℝ] V) := by
      ext x
      rfl
    have ht := hdet (N.linear j).toContinuousLinearMap
    rw [ContinuousLinearMap.det, hr, finrank_euclideanSpace_fin] at ht
    exact ht
  have heb : e ≤ C * b ^ 3 := by
    have hr : (N.linear j).symm.toContinuousLinearMap.toLinearMap =
        ((N.linear j).symm : V →ₗ[ℝ] V) := by
      ext x
      rfl
    have ht := hdet (N.linear j).symm.toContinuousLinearMap
    rw [ContinuousLinearMap.det, hr, finrank_euclideanSpace_fin] at ht
    exact ht
  have hde : d * e = 1 := by
    let T := (N.linear j).toLinearEquiv
    change |LinearMap.det T.toLinearMap| * |LinearMap.det T.symm.toLinearMap| = 1
    rw [← abs_mul, LinearEquiv.det_mul_det_symm T, abs_one]
  have hWa : W ≤ S * a / 3 := stokesTetrahedronCell_volume_le_faceArea_mul_chartNorm N j r
  constructor
  · change W ≤ 6 * (C + 1) * a ^ 3
    nlinarith only [hV, hda, mul_nonneg hC (pow_nonneg ha.le 3), pow_nonneg ha.le 3]
  · change a ^ 2 ≤ 6 * (C + 1) * σ ^ 3 * S
    have hscale : (a * b) ^ 3 ≤ σ ^ 3 := pow_le_pow_left₀ hab hs 3
    have hcube : a ^ 3 ≤ 6 * (C + 1) * σ ^ 3 * W := by
      calc
        _ = a ^ 3 * (d * e) := by rw [hde, mul_one]
        _ ≤ a ^ 3 * (d * (C * b ^ 3)) := by gcongr
        _ = 6 * C * (a * b) ^ 3 * W := by rw [hV]; ring
        _ ≤ _ := by gcongr; linarith
    have hSa : 0 ≤ S * a := mul_nonneg (stokesTetrahedronFaceArea_pos N j r).le ha.le
    have hWS : W ≤ S * a := hWa.trans (by linarith)
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hcube, mul_le_mul_of_nonneg_left hWS
      (show 0 ≤ 6 * (C + 1) * σ ^ 3 by positivity)]

set_option maxHeartbeats 900000 in
-- Density is applied to the scalar restriction of the global homogeneous space.
private theorem scalar_trace_zero_on_exterior (i : I) (r : Fin 4)
    (hr : stokesTetrahedronOpenFace M i r ⊆ frontier (Ω : Set V)) (k : Fin 3) (u : U₀) :
    stokesTetrahedronCellTraceL M i r (w(i, k, u)) = 0 := by
  let T := (stokesTetrahedronCellTraceL M i r).comp
    (stokesTetrahedronRestrictVelocityComponentL M i k)
  let S : Set U₀ := {u | T u = 0}
  have hs : IsClosed S := isClosed_eq T.continuous continuous_const
  apply hs.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  rintro z ⟨φ, hφ⟩
  change T z = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hrep : fn (w(i, k, z)) =ᵐ[volume.restrict K(i)] φ k :=
    (SobolevMultiIndex.fn_restrictL (M.cell_le i) (z.val k)).trans
      (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) (hφ k))
  refine (stokesTetrahedronCellTraceL_ae_eq_of_contDiff M i r _ (φ k).contDiff
    (φ k).hasCompactSupport hrep).trans ?_
  filter_upwards [ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)] with x hx
  change φ k x = 0
  by_contra hn
  have ht : x ∈ tsupport (φ k : V → ℝ) :=
    subset_tsupport (φ k : V → ℝ) (Function.mem_support.2 hn)
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) (hr hx)
    ((φ k).tsupport_subset ht)

set_option maxHeartbeats 900000 in
-- The local scalar trace and constant have the same physical L² measure.
/-- The exterior physical facet anchors the incident volume mean. -/
theorem stokesTetrahedron_exterior_mean_sq_mul_area_le (i : I) (r : Fin 4)
    (hr : stokesTetrahedronOpenFace M i r ⊆ frontier (Ω : Set V)) (k : Fin 3) (u : U₀) :
    A(i, r) * m(i, k, u) ^ 2 =
      ‖stokesTetrahedronCellTraceL M i r (w(i, k, u)) -
        stokesTetrahedronFacetConstant M i r (m(i, k, u))‖ ^ 2 := by
  rw [scalar_trace_zero_on_exterior M i r hr, zero_sub, norm_neg]
  let : IsFiniteMeasure (μ(i, r)) := stokesTetrahedronFaceMeasure_isFinite M i r
  let f := Lp.const 2 (μ(i, r)) (m(i, k, u))
  have he : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ(i, r) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      Lp.norm_rpow_eq_integral (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top f
  change _ = ‖f‖ ^ 2
  have hrep : (fun x => ‖f x‖ ^ 2) =ᵐ[μ(i, r)] fun _ => m(i, k, u) ^ 2 :=
    (Lp.coeFn_const 2 (μ(i, r)) (m(i, k, u))).mono fun x hx => by
      change f x = m(i, k, u) at hx
      change ‖f x‖ ^ 2 = m(i, k, u) ^ 2
      rw [hx, Real.norm_eq_abs, sq_abs]
  rw [he, integral_congr_ae hrep, integral_const, smul_eq_mul]
  rfl

set_option maxHeartbeats 1800000 in
-- Physical facet area cancels one power of the local chart size.
private theorem exists_physical_mean_bounds {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : Opens V) (J : Type*) (N : PoissonTetrahedralMesh O J),
      (∀ j, stokesTetrahedronChartScale N j * ‖(N.linear j).symm.toContinuousLinearMap‖ ≤ σ) →
      let H := stokesTetrahedronChartScale N
      let G := fun j k (u : stokesZeroBoundaryVelocity O) =>
        gradNorm (stokesTetrahedronRestrictVelocityComponentL N j k u) ^ 2
      let P := fun j k (u : stokesZeroBoundaryVelocity O) =>
        stokesTetrahedronCellMeanL N j (stokesTetrahedronRestrictVelocityComponentL N j k u)
      (∀ (F : StokesTetrahedronInteriorFace N) k u,
        H F.left * (P F.left k u - P F.right k u) ^ 2 ≤
          C * (G F.left k u + G F.right k u)) ∧
      (∀ j r, stokesTetrahedronOpenFace N j r ⊆ frontier (O : Set V) → ∀ k u,
        H j * P j k u ^ 2 ≤ C * G j k u) := by
  obtain ⟨D, hD, hvol⟩ := exists_stokesTetrahedron_volume_area_bounds
  obtain ⟨L, hL, htrace⟩ := exists_stokesTetrahedron_centeredFacetTrace
  refine ⟨2 * D * L * σ ^ 4 * (1 + 6 * σ), by positivity, ?_⟩
  intro O J N hshape
  dsimp only
  let a := stokesTetrahedronChartScale N
  let mean (j : J) (k : Fin 3) (u : stokesZeroBoundaryVelocity O) :=
    stokesTetrahedronCellMeanL N j (stokesTetrahedronRestrictVelocityComponentL N j k u)
  let energy (j : J) (k : Fin 3) (u : stokesZeroBoundaryVelocity O) :=
    gradNorm (stokesTetrahedronRestrictVelocityComponentL N j k u) ^ 2
  have hcen (j : J) (r : Fin 4) (k : Fin 3) (u : stokesZeroBoundaryVelocity O) :
      ‖stokesTetrahedronCellTraceL N j r (stokesTetrahedronRestrictVelocityComponentL N j k u) -
        stokesTetrahedronFacetConstant N j r (mean j k u)‖ ^ 2 ≤
        L * σ * a j * energy j k u :=
    (htrace N j r (stokesTetrahedronRestrictVelocityComponentL N j k u)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hshape j) hL.le)
          (stokesTetrahedronChartScale_pos N j).le) (sq_nonneg _))
  constructor
  · intro F k u
    change a F.left * (mean F.left k u - mean F.right k u) ^ 2 ≤
      2 * D * L * σ ^ 4 * (1 + 6 * σ) * (energy F.left k u + energy F.right k u)
    let d := (mean F.left k u - mean F.right k u) ^ 2
    have hA : a F.left ^ 2 ≤ D * σ ^ 3 * F.area :=
      (hvol N F.left F.leftOpposite hσ (hshape F.left)).2
    have hj : F.area * d ≤ 2 * (L * σ * a F.left * energy F.left k u +
        L * σ * a F.right * energy F.right k u) :=
      (StokesTetrahedronInteriorFace.cellMean_jump_sq_mul_area_le N F u k).trans
        (by gcongr; exacts [hcen F.left F.leftOpposite k u, hcen F.right F.rightOpposite k u])
    have hleft : 0 ≤ a F.left := (stokesTetrahedronChartScale_pos N F.left).le
    have hright : 0 ≤ a F.right := (stokesTetrahedronChartScale_pos N F.right).le
    have hr : a F.right ≤ (1 + 6 * σ) * a F.left :=
      (StokesTetrahedronInteriorFace.chartScale_comparable N F hσ hshape).2.trans (by
        exact mul_le_mul_of_nonneg_right (by linarith)
          (stokesTetrahedronChartScale_pos N F.left).le)
    have hl : a F.left ≤ (1 + 6 * σ) * a F.left :=
      le_mul_of_one_le_left (stokesTetrahedronChartScale_pos N F.left).le (by linarith)
    have hh : a F.left ^ 2 * d ≤
        a F.left * (2 * D * L * σ ^ 4 * (1 + 6 * σ) *
          (energy F.left k u + energy F.right k u)) := by
      calc
        _ ≤ (D * σ ^ 3 * F.area) * d :=
          mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (D * σ ^ 3) * (F.area * d) := by ring
        _ ≤ (D * σ ^ 3) * (2 * (L * σ * a F.left * energy F.left k u +
            L * σ * a F.right * energy F.right k u)) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
        _ ≤ (D * σ ^ 3) * (2 * (L * σ * ((1 + 6 * σ) * a F.left) * energy F.left k u +
            L * σ * ((1 + 6 * σ) * a F.left) * energy F.right k u)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left (by convert hh using 1; ring)
      (stokesTetrahedronChartScale_pos N F.left)
  · intro j r hr k u
    change a j * mean j k u ^ 2 ≤ 2 * D * L * σ ^ 4 * (1 + 6 * σ) * energy j k u
    have haj : 0 ≤ a j := (stokesTetrahedronChartScale_pos N j).le
    have hA := (hvol N j r hσ (hshape j)).2
    have hc : stokesTetrahedronFaceArea N j r * mean j k u ^ 2 ≤
        L * σ * a j * energy j k u :=
      (stokesTetrahedron_exterior_mean_sq_mul_area_le N j r hr k u).trans_le (hcen j r k u)
    have hh : a j ^ 2 * (mean j k u ^ 2) ≤
        a j * (2 * D * L * σ ^ 4 * (1 + 6 * σ) * energy j k u) := by
      calc
        _ ≤ (D * σ ^ 3 * stokesTetrahedronFaceArea N j r) * mean j k u ^ 2 :=
          mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (D * σ ^ 3) * (stokesTetrahedronFaceArea N j r * mean j k u ^ 2) := by ring
        _ ≤ (D * σ ^ 3) * (L * σ * a j * energy j k u) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = a j * (D * L * σ ^ 4 * energy j k u) := by ring
        _ ≤ _ := by
          have hcoef : 1 ≤ 2 * (1 + 6 * σ) := by linarith
          exact (le_mul_of_one_le_right
            (show 0 ≤ a j * (D * L * σ ^ 4 * energy j k u) from by positivity) hcoef).trans_eq
            (by ring)
    exact le_of_mul_le_mul_left (by convert hh using 1; ring)
      (stokesTetrahedronChartScale_pos N j)

local notation "freeVertices" => M.freeNodes (p1Node (d := 3))

/-- The actual scalar nodal data of the boundary-preserving averaging map. -/
def stokesTetrahedronP1AveragingData (u : U₀) (k : Fin 3) : V → ℝ :=
  PoissonTetrahedralMesh.tetraNodalDataL freeVertices
    (fun x => stokesTetrahedronVertexMeanL M x (u.val k))

private theorem dist_le_walk_length_mul {X : Type*} {S : SimpleGraph X} (f : X → ℝ) {B : ℝ}
    (h : ∀ ⦃x y⦄, S.Adj x y → dist (f x) (f y) ≤ B)
    {x y : X} (p : S.Walk x y) : dist (f x) (f y) ≤ p.length * B := by
  induction p with
  | nil => simp
  | cons e q ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans ((add_le_add (h e) ih).trans_eq (add_comm _ _))

private theorem size_le_walk_power {X : Type*} {S : SimpleGraph X} (f : X → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ ⦃x y⦄, S.Adj x y → f x ≤ B * f y)
    {x y : X} (p : S.Walk x y) : f x ≤ B ^ p.length * f y := by
  induction p with
  | nil => simp
  | cons e q ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    exact (h e).trans ((mul_le_mul_of_nonneg_left ih hB).trans_eq (by ring))

section
variable [Finite I]

private theorem star_card_le {σ : ℝ} (hσ : 0 < σ) (hshape : ∀ i, h(i) * inv(i) ≤ σ) (z : V) :
    (Fintype.card (StokesTetrahedronVertexStar M z) : ℝ) ≤ (48 * (σ + 1)) ^ 3 := by
  classical
  let := Fintype.ofFinite I
  let S := (Finset.univ : Finset (I × Fin 4)).filter (fun p => v(p.1, p.2) = z)
  let f (i : StokesTetrahedronVertexStar M z) : S :=
    ⟨(i.val, i.property.choose), Finset.mem_filter.2 ⟨Finset.mem_univ _, i.property.choose_spec⟩⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext
    (congrArg (fun p : S => p.val.1) he)
  have hh : Fintype.card (StokesTetrahedronVertexStar M z) ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hr : (Fintype.card (StokesTetrahedronVertexStar M z) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hh
  exact hr.trans (stokesTetrahedron_vertexIncidence_card_le_of_shape M hσ hshape z)

private theorem size_le_of_reachable {X : Type*} [Fintype X] {G : SimpleGraph X}
    (f : X → ℝ) {B : ℝ} {n : ℕ} (hB : 1 ≤ B) (hf : ∀ x, 0 ≤ f x)
    (hstep : ∀ {i j}, G.Adj i j → f i ≤ B * f j)
    {i j : X} (h : G.Reachable i j) (hn : Fintype.card X ≤ n) : f i ≤ B ^ n * f j := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  exact (size_le_walk_power (S := G) f (zero_le_one.trans hB) (fun {_ _} e => hstep e) p).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (hp.length_lt.le.trans hn)) (hf j))

private theorem chart_comparable_in_star {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, h(i) * inv(i) ≤ σ) (hstars : StokesTetrahedronConnectedVertexStars M)
    (z : V) (i j : StokesTetrahedronVertexStar M z) :
    h(i.val) ≤ max 1 (6 * σ) ^ ⌈(48 * (σ + 1)) ^ (3 : ℕ)⌉₊ * h(j.val) := by
  classical
  let X := StokesTetrahedronVertexStar M z
  let G : SimpleGraph X := stokesTetrahedronVertexStarGraph M z
  let f (q : X) := h(q.val)
  let B := max 1 (6 * σ)
  let n := ⌈(48 * (σ + 1)) ^ (3 : ℕ)⌉₊
  have hc : (Fintype.card X : ℝ) ≤ (n : ℝ) :=
    (star_card_le M hσ hshape z).trans (Nat.le_ceil _)
  have hn : Fintype.card X ≤ n := by exact_mod_cast hc
  have hf (q : X) : 0 ≤ f q := (stokesTetrahedronChartScale_pos M q.val).le
  have hstep {p q : X} (e : G.Adj p q) : f p ≤ B * f q := by
    have hsmall : f p ≤ (6 * σ) * f q := by
      change h(p.val) ≤ (6 * σ) * h(q.val)
      obtain ⟨F, hF | hF⟩ := e
      · rw [← hF.1, ← hF.2]
        exact (StokesTetrahedronInteriorFace.chartScale_comparable M F hσ hshape).1
      · rw [← hF.1, ← hF.2]
        exact (StokesTetrahedronInteriorFace.chartScale_comparable M F hσ hshape).2
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf q))
  exact size_le_of_reachable (G := G) f (le_max_left _ _) hf
    (fun {_ _} e => hstep e) (hstars z i j) hn

end

variable [Fintype I]

set_option maxHeartbeats 1200000 in
-- Extract one nonnegative contribution at each of the three finite sums.
private theorem component_energy_le_patch (u : U₀) (k : Fin 3) (i : I) (r : Fin 4)
    (j : StokesTetrahedronVertexStar M (v(i, r))) :
    g(j.val, k, u) ≤ stokesTetrahedronVertexPatchEnergy M u i := by
  classical
  obtain ⟨s, hs⟩ := j.property
  have hE (q : I) : 0 ≤ E(q, u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : g(j.val, k, u) ≤ E(j.val, u) :=
    Finset.single_le_sum (f := fun t : Fin 3 => g(j.val, t, u))
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  let D (t : Fin 4) (q : I) (a : Fin 4) :=
    if v(i, t) = v(q, a) then E(q, u) else 0
  have hD (t : Fin 4) (q : I) (a : Fin 4) : 0 ≤ D t q a :=
    ite_nonneg (hE q) le_rfl
  have h₁' : D r j.val s ≤ ∑ a : Fin 4, D r j.val a :=
    Finset.single_le_sum (f := D r j.val) (fun a _ => hD r j.val a) (Finset.mem_univ s)
  have h₂ : (∑ a : Fin 4, D r j.val a) ≤ ∑ q : I, ∑ a : Fin 4, D r q a :=
    Finset.single_le_sum (f := fun q => ∑ a, D r q a)
      (fun q _ => Finset.sum_nonneg fun a _ => hD r q a) (Finset.mem_univ j.val)
  have h₃ : (∑ q : I, ∑ a : Fin 4, D r q a) ≤ ∑ t : Fin 4, ∑ q : I, ∑ a : Fin 4, D t q a :=
    Finset.single_le_sum (f := fun t => ∑ q, ∑ a, D t q a)
      (fun t _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hD t q a)
      (Finset.mem_univ r)
  have he : D r j.val s = E(j.val, u) := ite_eq_left hs.symm
  rw [he] at h₁'
  exact h₁.trans (h₁'.trans (h₂.trans h₃))


/-- Every component's own-cell gradient energy is included in the physical
vertex-star energy of the cell. -/
theorem stokesTetrahedron_cellComponent_energy_le_vertexPatch (u : U₀) (k : Fin 3) (i : I) :
    g(i, k, u) ≤ stokesTetrahedronVertexPatchEnergy M u i :=
  component_energy_le_patch M u k i 0 ⟨i, 0, rfl⟩

set_option maxHeartbeats 2400000 in
-- A simple path transports means and chart size along the same physical star.
/-- The four actual nodal discrepancies of the affine averaging operator
have a uniform bound from the physical vertex-star gradient energy. -/
theorem exists_stokesTetrahedronP1Averaging_nodal_discrepancy
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O : Opens V} {J : Type*} [Fintype J]
      (N : PoissonTetrahedralMesh O J),
      (∀ j, stokesTetrahedronChartScale N j * ‖(N.linear j).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronConnectedVertexStars N →
      interior (closure (O : Set V)) = (O : Set V) →
      ∀ (u : stokesZeroBoundaryVelocity O) (k : Fin 3) (i : J) (r : Fin 4),
      stokesTetrahedronChartScale N i *
        (stokesTetrahedronP1AveragingData N u k
          (poissonTetrahedronVertex (N.linear i) (N.origin i) r) -
          stokesTetrahedronCellMeanL N i (stokesTetrahedronRestrictVelocityComponentL N i k u)) ^ 2
        ≤ C * stokesTetrahedronVertexPatchEnergy N u i := by
  classical
  obtain ⟨C, hC, hmeans⟩ := exists_physical_mean_bounds hσ
  let B := max 1 (6 * σ)
  have hB : 1 ≤ B := le_max_left _ _
  let n := ⌈(48 * (σ + 1)) ^ (3 : ℕ)⌉₊
  let R := B ^ n
  have hR : 0 < R := pow_pos (zero_lt_one.trans_le hB) _
  refine ⟨((n : ℝ) + 1) ^ 2 * (2 * C * R), by positivity, ?_⟩
  intro O J _ N hshape hstars hreg u k i r
  let z := poissonTetrahedronVertex (N.linear i) (N.origin i) r
  let i₀ : StokesTetrahedronVertexStar N z := ⟨i, r, rfl⟩
  let a := stokesTetrahedronChartScale N
  let η := stokesTetrahedronVertexPatchEnergy N u i
  let mean (p : StokesTetrahedronVertexStar N z) :=
    stokesTetrahedronCellMeanL N p.val (stokesTetrahedronRestrictVelocityComponentL N p.val k u)
  let energy (p : StokesTetrahedronVertexStar N z) :=
    gradNorm (stokesTetrahedronRestrictVelocityComponentL N p.val k u) ^ 2
  let P := Real.sqrt (2 * C * R * η / a i)
  have ha : 0 < a i := stokesTetrahedronChartScale_pos N i
  have hη (p : StokesTetrahedronVertexStar N z) : energy p ≤ η :=
    component_energy_le_patch N u k i r p
  have hηpos : 0 ≤ η := (sq_nonneg _).trans (hη i₀)
  have harg : 0 ≤ 2 * C * R * η / a i := by positivity
  have hP (t : ℝ) (ht : a i * t ^ 2 ≤ 2 * C * R * η) : |t| ≤ P := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs, Real.sq_sqrt harg]
    exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using ht)
  have hratio (p : StokesTetrahedronVertexStar N z) : a i ≤ R * a p.val :=
    chart_comparable_in_star N hσ hshape hstars z i₀ p
  obtain ⟨hjump, hout⟩ := hmeans O J N hshape
  have hstep {p q : StokesTetrahedronVertexStar N z}
      (hadj : (stokesTetrahedronVertexStarGraph N z).Adj p q) : dist (mean p) (mean q) ≤ P := by
    have hfor (p q : StokesTetrahedronVertexStar N z) (F : StokesTetrahedronInteriorFace N)
        (hl : F.left = p.val) (hr : F.right = q.val) : dist (mean p) (mean q) ≤ P := by
      have hj : a p.val * (mean p - mean q) ^ 2 ≤ C * (energy p + energy q) := by
        have hh := hjump F k u
        dsimp only at hh
        rw [hl, hr] at hh
        exact hh
      rw [Real.dist_eq]
      apply hP
      calc
        _ ≤ (R * a p.val) * (mean p - mean q) ^ 2 :=
          mul_le_mul_of_nonneg_right (hratio p) (sq_nonneg _)
        _ = R * (a p.val * (mean p - mean q) ^ 2) := by ring
        _ ≤ R * (C * (energy p + energy q)) := mul_le_mul_of_nonneg_left hj hR.le
        _ ≤ R * (C * (η + η)) := by gcongr; exacts [hη p, hη q]
        _ = _ := by ring
    obtain ⟨F, hf | hf⟩ := hadj
    · exact hfor p q F hf.1 hf.2
    · rw [dist_comm]
      exact hfor q p F hf.1 hf.2
  have hpath (p : StokesTetrahedronVertexStar N z) : dist (mean p) (mean i₀) ≤ (n : ℝ) * P := by
    obtain ⟨path, hp⟩ := (hstars z p i₀).exists_isPath
    have hl : (path.length : ℝ) ≤ n := by
      have hc : (path.length : ℝ) ≤ Fintype.card (StokesTetrahedronVertexStar N z) := by
        exact_mod_cast hp.length_lt.le
      exact hc.trans ((star_card_le N hσ hshape z).trans (Nat.le_ceil _))
    exact (dist_le_walk_length_mul mean (fun {_ _} h => hstep h) path).trans
      (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
  let d := stokesTetrahedronP1AveragingData N u k z - mean i₀
  have hd : |d| ≤ ((n : ℝ) + 1) * P := by
    by_cases hz : z ∈ frontier (O : Set V)
    · obtain ⟨j, s, _, hs⟩ := stokesTetrahedron_exists_exteriorFacet_at_vertex N hreg i₀ hz
      have hj : a j.val * mean j ^ 2 ≤ C * energy j := hout j.val s hs k u
      have hjP : |mean j| ≤ P := by
        apply hP
        calc
          _ ≤ (R * a j.val) * mean j ^ 2 := mul_le_mul_of_nonneg_right (hratio j) (sq_nonneg _)
          _ = R * (a j.val * mean j ^ 2) := by ring
          _ ≤ R * (C * energy j) := mul_le_mul_of_nonneg_left hj hR.le
          _ ≤ R * (C * η) := by gcongr; exact hη j
          _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hR.le hC.le) hηpos]
      have hdisj : Disjoint (N.freeNodes (p1Node (d := 3))) (frontier (O : Set V)) :=
        Set.disjoint_left.2 fun _ hfree hfront => hfree.2 hfront
      have hd0 : stokesTetrahedronP1AveragingData N u k z = 0 :=
        PoissonTetrahedralMesh.tetraNodalDataL_eqOn_zero hdisj
          (fun x => stokesTetrahedronVertexMeanL N x (u.val k)) hz
      change |stokesTetrahedronP1AveragingData N u k z - mean i₀| ≤ _
      rw [hd0, ← Real.dist_eq]
      calc
        _ ≤ dist (0 : ℝ) (mean j) + dist (mean j) (mean i₀) := dist_triangle _ _ _
        _ ≤ P + (n : ℝ) * P := add_le_add (by simpa [Real.dist_eq] using hjP) (hpath j)
        _ = _ := by ring
    · let x : N.freeNodes (p1Node (d := 3)) := ⟨z, ⟨(i, r), rfl⟩, hz⟩
      let p := stokesTetrahedronAveragingVertexCell N x
      let j : StokesTetrahedronVertexStar N z :=
        ⟨p.1, p.2, stokesTetrahedronAveragingVertexCell_vertex N x⟩
      have hdj : stokesTetrahedronP1AveragingData N u k z = mean j := by
        change PoissonTetrahedralMesh.tetraNodalDataL _ _ x.val = _
        rw [PoissonTetrahedralMesh.tetraNodalDataL_at, stokesTetrahedronVertexMeanL_apply]
        change _ = stokesTetrahedronCellMeanL N p.1
          (stokesTetrahedronRestrictVelocityComponentL N p.1 k u)
        rw [stokesTetrahedronCellMeanL_apply]
        have hrep : fn (stokesTetrahedronRestrictVelocityComponentL N p.1 k u)
            =ᵐ[volume.restrict (N.partition.cell p.1 : Set V)] fn (u.val k) :=
          SobolevMultiIndex.fn_restrictL (N.cell_le p.1) (u.val k)
        rw [integral_congr_ae hrep]
      change |stokesTetrahedronP1AveragingData N u k z - mean i₀| ≤ _
      rw [hdj, ← Real.dist_eq]
      exact (hpath j).trans (by nlinarith only [Real.sqrt_nonneg (2 * C * R * η / a i)])
  change a i * d ^ 2 ≤ _
  calc
    _ ≤ a i * (((n : ℝ) + 1) * P) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt harg]
      field_simp [ha.ne']
      ring


end
end ElmanSilvesterWathen.Chapter03
