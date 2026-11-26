/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularP2StarBubbles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMacroPressure

/-!
# Physical discontinuous affine pressures on triangles

For the triangular $P_{2^*}$–$P_{-1}$ element of [elman2014finite], §3.3.3,
the local pressure functions are affine in physical coordinates and independent across cells.
The orthogonal fluctuation from the cell constants is measured in the ambient volume $L^2$ norm.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (T : Triangulation Ω)

private theorem cell_restrict_le (i : T.elems) :
    volume.restrict (T.K i) ≤ volume.restrict (Ω : Set V) :=
  Measure.restrict_mono (T.K_subset i) le_rfl

/-- The physical discontinuous affine pressure space has an independent affine
representative on each open triangle. -/
def stokesTrianglePMinusOne : Submodule ℝ (StokesPressure Ω) where
  carrier := {p | ∀ i : T.elems, ∃ (c : ℝ) (L : V →L[ℝ] ℝ),
    (p : V → ℝ) =ᵐ[volume.restrict (T.K i)] fun x => c + L (x - i.val 0)}
  zero_mem' := by
    intro i
    refine ⟨0, 0, ?_⟩
    have hz : ((0 : StokesPressure Ω) : V → ℝ) =ᵐ[volume.restrict (T.K i)] 0 :=
      ae_mono (cell_restrict_le T i) (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set V)))
    simpa only [zero_apply, add_zero, Pi.zero_def] using hz
  add_mem' := by
    intro p q hp hq i
    obtain ⟨c, L, hp⟩ := hp i
    obtain ⟨d, M, hq⟩ := hq i
    refine ⟨c + d, L + M, ?_⟩
    filter_upwards [ae_mono (cell_restrict_le T i) (Lp.coeFn_add p q), hp, hq] with x hx hp hq
    rw [hx, Pi.add_apply, hp, hq, add_apply]
    ring
  smul_mem' := by
    intro t p hp i
    obtain ⟨c, L, hp⟩ := hp i
    refine ⟨t * c, t • L, ?_⟩
    filter_upwards [ae_mono (cell_restrict_le T i) (Lp.coeFn_smul t p), hp] with x hx hp
    rw [hx, Pi.smul_apply, hp, smul_apply, smul_eq_mul, smul_eq_mul, mul_add]

/-- Membership means that the physical volume pressure agrees almost everywhere
on each cell with an affine function on the plane. -/
theorem mem_stokesTrianglePMinusOne_iff (p : StokesPressure Ω) :
    p ∈ stokesTrianglePMinusOne T ↔ ∀ i : T.elems, ∃ (c : ℝ) (L : V →L[ℝ] ℝ),
      (p : V → ℝ) =ᵐ[volume.restrict (T.K i)] fun x => c + L (x - i.val 0) :=
  Iff.rfl

/-- Enclosed flow uses the discontinuous affine pressures with zero global mean. -/
def stokesTrianglePMinusOneMeanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    Submodule ℝ (StokesPressure Ω) :=
  stokesTrianglePMinusOne T ⊓ stokesMeanZeroPressure Ω

/-- The discontinuous affine pressure space contains the cellwise constants. -/
theorem stokesTriangleCellConstants_le_pMinusOne :
    stokesTriangleMacroPressure T id ≤ stokesTrianglePMinusOne T := by
  rintro p ⟨c, rfl⟩
  intro i
  exact ⟨c i, 0, by simpa using stokesTriangleMacroExpansion_ae T id c i⟩

/-- The squared physical $L^2$ fluctuation from the cell constants is bounded by the
sum of the cell areas times the squared diameter-scaled norms of the physical affine slopes. -/
theorem stokesTriangle_pressureFluctuation_sq_le (p : StokesPressure Ω)
    (c : T.elems → ℝ) (L : T.elems → V →L[ℝ] ℝ)
    (hp : ∀ i : T.elems, (p : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      fun x => c i + L i (x - i.val 0)) :
    ‖p - (stokesTriangleMacroPressure T id).starProjection p‖ ^ 2 ≤
      ∑ i, volume.real (T.K i) *
        (poissonTriangleSize (poissonTriangleSimplex T i) * ‖L i‖) ^ 2 := by
  let A := stokesTriangleMacroPressure T id
  let q := stokesTriangleMacroExpansion T id c
  let g := p - q
  have hmin : ‖p - A.starProjection p‖ ≤ ‖g‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le ?_ (⟨q, ⟨c, rfl⟩⟩ : A)
    use 0
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hmin).trans ?_
  rw [← real_inner_self_eq_norm_sq g, L2.inner_eq_integral_mul,
    (StokesElementPartition.ofTriangulation T).integral_mul_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let h := poissonTriangleSize (poissonTriangleSimplex T i)
  change (∫ x in T.K i, g x * g x) ≤ volume.real (T.K i) * (h * ‖L i‖) ^ 2
  have hg : (g : V → ℝ) =ᵐ[volume.restrict (T.K i)] fun x => L i (x - i.val 0) := by
    filter_upwards [ae_mono (cell_restrict_le T i) (Lp.coeFn_sub p q),
      hp i, stokesTriangleMacroExpansion_ae T id c i] with x hx hp hq
    rw [hx]
    change p x - q x = _
    rw [hp, show q x = c i from hq, add_sub_cancel_left]
  have hdiam {x : V} (hx : x ∈ T.K i) : ‖x - i.val 0‖ ≤ h := by
    rw [← dist_eq_norm, show h = Metric.diam (T.closedK i) by
      dsimp only [h]
      rw [poissonTriangleSize_eq_diam_K, ← T.closure_K, Metric.diam_closure]]
    exact Metric.dist_le_diam_of_mem (T.isCompact_closedK i).isBounded
      (T.K_subset_closedK i hx) (T.vertex_mem_closedK i 0)
  have hbound : ∀ᵐ x ∂volume.restrict (T.K i), g x * g x ≤ (h * ‖L i‖) ^ 2 := by
    filter_upwards [hg, ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hxK
    rw [hx, ← pow_two, ← sq_abs]
    have hh : 0 ≤ h := Metric.diam_nonneg
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hh (norm_nonneg _))).2
    exact ((L i).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hdiam hxK) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let : IsFiniteMeasure (volume.restrict (T.K i)) :=
    isFiniteMeasure_restrict.2 (T.isBounded_K i).measure_lt_top.ne
  have hI : Integrable (fun x => g x * g x) (volume.restrict (T.K i)) :=
    ((Lp.memLp g).integrable_mul (Lp.memLp g)).mono_measure (cell_restrict_le T i)
  calc
    _ ≤ ∫ _ in T.K i, (h * ‖L i‖) ^ 2 := integral_mono_ae hI (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- The bubble on a cell pairs with an ambient pressure using only its affine
representative on that cell. -/
theorem stokesPressureForm_triangleBubble_of_cellAffine (p : StokesPressure Ω)
    (i : T.elems) (c : ℝ) (L : V →L[ℝ] ℝ)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict (T.K i)] fun x => c + L (x - i.val 0)) (a : V) :
    stokesPressureForm Ω p (stokesTriangleBubbleVelocity T i a).val =
      -((9 / 20) * volume.real (T.K i) * L a) := by
  let g := stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val
  let q := stokesTriangleAffineCellPressure T i c L
  have he : stokesPressureForm Ω p (stokesTriangleBubbleVelocity T i a).val =
      stokesPressureForm Ω q (stokesTriangleBubbleVelocity T i a).val := by
    change ⟪p, g⟫_ℝ = ⟪q, g⟫_ℝ
    rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    let f₁ : V → ℝ := fun x => p x * g x
    let f₂ : V → ℝ := fun x => q x * g x
    change f₁ =ᵐ[volume.restrict (Ω : Set V)] f₂
    rw [(stokesTriangleAffinePartition T).volume_restrict_eq_sum, ← Measure.sum_fintype]
    apply Measure.ae_sum_iff.mpr
    intro j
    change ∀ᵐ x ∂volume.restrict (T.K j), p x * g x = q x * g x
    by_cases hji : i = j
    · subst j
      filter_upwards [hp, ae_mono (cell_restrict_le T i)
        (stokesTriangleAffineCellPressure_ae_eq T i c L),
        ae_restrict_mem (T.isOpen_K i).measurableSet] with x hpx hqx hx
      change q x = _ at hqx
      rw [hpx, hqx, indicator_of_mem hx]
    · filter_upwards [stokesTriangleBubbleVelocity_divergence_ae_zero T i j hji a] with x hx
      change g x = 0 at hx
      simp [hx]
  exact he.trans (stokesPressureForm_triangleAffinePressure_bubble T i c L a)

end

end ElmanSilvesterWathen.Chapter03
