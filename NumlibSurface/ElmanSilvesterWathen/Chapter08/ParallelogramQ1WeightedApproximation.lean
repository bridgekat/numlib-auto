/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ParallelogramCellApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesParallelogramSides

/-! # Weighted physical Q₁ averaging on fitted parallelogram vertex patches -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
  (F : NavierStokesParallelogramSidePairing M)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" e "]" => poissonParallelogramSideMeasure M e
local notation "h[" i "]" => poissonParallelogramCellScale M i
local notation "l[" e "]" => poissonParallelogramSideLength M e.1 e.2
local notation "J[" i "]" => poissonParallelogramJacobianRoot M i

variable {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
  (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))

local notation "R[" i "]" => poissonParallelogramRestrictH1 M i
local notation "T[" e "]" => poissonParallelogramSideTraceL M t hσT e.1 e.2

/-- An owner is shared by all incidences of a vertex. Each cell patch contains
the whole-side paths to its free owners or to an essential side at its essential
vertices. The bounds are on path length and reverse patch multiplicity. -/
structure ParallelogramQ1AveragingPaths [Fintype I] (D : M.EssentialBoundarySides)
    (N L : ℕ) where
  owner : V → I
  owner_incident (x : V) (hx : ∃ i a, M.vertex i a = x) :
    ∃ b, M.vertex (owner x) b = x
  patch : I → Finset I
  self_mem (i : I) : i ∈ patch i
  overlap (j : I) : by
    classical
    exact (Finset.univ.filter (fun i => j ∈ patch i)).card ≤ L
  path (i : I) (a : Fin 4) :
    ∃ n ≤ N, ∃ walk : ℕ → I, walk 0 = i ∧
      (∀ k ≤ n, walk k ∈ patch i) ∧
      (∀ k < n, ∃ b : Fin 4, (F.partner (walk k, b)).1 = walk (k + 1)) ∧
      (M.vertex i a ∈ D.vertices →
        ∃ b : Fin 4, (walk n, b) ∈ D.sides ∧
          (M.vertex (walk n) b = M.vertex i a ∨ M.vertex (walk n) (b + 1) = M.vertex i a)) ∧
      (M.vertex i a ∉ D.vertices → walk n = owner (M.vertex i a))

private def cellMean (i : I) (v : H[Ω]) : ℝ :=
  (∫ x, fn (R[i] v) x ∂μ[K[i]]) / volume.real (K[i] : Set V)

private def sideMean (e : I × Fin 4) (v : H[Ω]) : ℝ :=
  (∫ x, navierStokesParallelogramSideTrace M t e v x ∂λ[e]) / l[e]

private theorem measureReal_side (e : I × Fin 4) : (λ[e]).real univ = l[e] := by
  rw [Measure.real, poissonParallelogramSideMeasure, edgeMeasure_apply _ _ MeasurableSet.univ]
  simp [poissonParallelogramSideLength, Real.volume_Icc]

private theorem norm_const_le {μ : Measure V} [IsFiniteMeasure μ] (c : ℝ) :
    ‖Lp.const 2 μ c‖ ≤ Real.sqrt (μ.real univ) * |c| := by
  rw [mul_comm]
  simpa only [Real.norm_eq_abs, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, Measure.real]
    using (Lp.norm_const_le (p := 2) (μ := μ) (c := c))

private theorem norm_le_of_ae_abs_le {μ : Measure V} [IsFiniteMeasure μ]
    (u : Lp ℝ 2 μ) {d : ℝ} (hd : 0 ≤ d) (hu : ∀ᵐ x ∂μ, |u x| ≤ d) :
    ‖u‖ ≤ Real.sqrt (μ.real univ) * d := by
  refine (Lp.norm_le_norm_of_ae_le (g := Lp.const 2 μ d) ?_).trans ?_
  · filter_upwards [hu, Lp.coeFn_const 2 μ d] with x hx hc
    simpa only [Real.norm_eq_abs, hc, Function.const_apply, abs_of_nonneg hd] using hx
  · simpa only [abs_of_nonneg hd] using (norm_const_le (μ := μ) d)

include hpar in
private theorem cellVolume_pos (i : I) : 0 < volume.real (K[i] : Set V) := by
  rw [poissonParallelogram_volume (M.strictConvex i) (hpar i)]
  exact mul_pos (by norm_num) (abs_pos.mpr
    (LinearEquiv.isUnit_det' (parallelogramLinearPart (M.strictConvex i)).toLinearEquiv).ne_zero)

include hpar in
private theorem cellVolume_sqrt (i : I) :
    Real.sqrt (volume.real (K[i] : Set V)) = 2 * J[i] := by
  rw [poissonParallelogram_volume (M.strictConvex i) (hpar i), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]]
  rfl

include hpar in
private theorem centered_cell (i : I) (v : H[Ω]) :
    ∃ c₀ : H[K[i]],
      (fn c₀ =ᵐ[μ[K[i]]] fun _ => cellMean M i v) ∧
      (∫ x, fn (R[i] v - c₀) x ∂μ[K[i]]) = 0 ∧
      gradNorm (R[i] v - c₀) = gradNorm (R[i] v) := by
  let c := cellMean M i v
  let w := R[i] v
  have hb : Bornology.IsBounded (K[i] : Set V) :=
    (compact_quadrilateralCell (M.vertex i)).isBounded.subset
      (closure_quadrilateralOpenCell (M.strictConvex i) ▸ subset_closure)
  let : IsFiniteMeasure μ[K[i]] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm : MemSobolev (fun _ : V => c) 1 2 K[i] volume :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : V => c)).memSobolev_of_isBounded hb 2
  obtain ⟨z, hz⟩ := (hm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨z, hz, ?_, ?_⟩
  · have hu : fn (w - z) =ᵐ[μ[K[i]]] fun x => fn w x - c :=
      (fn_sub w z).trans (EventuallyEq.rfl.sub hz)
    have hi : Integrable (fn w) μ[K[i]] :=
      (Lp.memLp (weakDeriv w 0)).integrable (by norm_num)
    change (∫ x, fn (w - z) x ∂μ[K[i]]) = 0
    rw [integral_congr_ae hu, integral_sub hi (integrable_const _),
      integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    change (∫ x, fn w x ∂μ[K[i]]) - volume.real (K[i] : Set V) * c = 0
    rw [sub_eq_zero]
    exact (mul_div_cancel₀ _ (cellVolume_pos M hpar i).ne').symm
  · have hderiv (j : Fin 2) : weakDeriv z (MultiIndexLE.single j) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
        K[i] contDiffOn_const hz j
      exact h.mono fun x hx => by simpa using hx
    have hsub (j : Fin 2) : weakDeriv (w - z) (MultiIndexLE.single j) =
        weakDeriv w (MultiIndexLE.single j) - weakDeriv z (MultiIndexLE.single j) :=
      (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 K[i] volume
        (MultiIndexLE.single j)).map_sub w z
    change gradNorm (w - z) = gradNorm w
    simp only [Elliptic.gradNorm_eq_sqrt, hsub, hderiv, sub_zero]

local instance parallelogramWeightedFiniteSideMeasure (e : I × Fin 4) :
    IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure _ _

private theorem sideTrace_const (i : I) (a : Fin 4) (c : ℝ) (z : H[K[i]])
    (hz : fn z =ᵐ[μ[K[i]]] fun _ => c) :
    poissonParallelogramCellSideTraceL M t hσT i a z = Lp.const 2 λ[(i,a)] c := by
  apply Lp.ext
  exact (poissonParallelogramCellSideTraceL_ae_eq_of_rep M t hσT i a z continuousOn_const hz).trans
    (Lp.coeFn_const 2 λ[(i,a)] c).symm

include hpar in
private theorem sideMean_sub_le (e : I × Fin 4) (v : H[Ω]) (c : ℝ) (z : H[K[e.1]])
    (hz : fn z =ᵐ[μ[K[e.1]]] fun _ => c) :
    |sideMean M t e v - c| ≤
      ‖poissonParallelogramCellSideTraceL M t hσT e.1 e.2 (R[e.1] v - z)‖ / Real.sqrt l[e] := by
  let w := T[e] v
  let u := Lp.const 2 λ[e] c
  let o := Lp.const 2 λ[e] (1 : ℝ)
  have hℓ := poissonParallelogramSideLength_pos M e.1 (hpar e.1) e.2
  have hi : ⟪o, w - u⟫_ℝ = (∫ x, w x ∂λ[e]) - l[e] * c := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x, w x - c ∂λ[e] := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const 2 λ[e] (1 : ℝ), Lp.coeFn_sub w u,
          Lp.coeFn_const 2 λ[e] c] with x ho hz hc
        change o x = 1 at ho
        change u x = c at hc
        rw [ho, hz, Pi.sub_apply, hc, one_mul]
      _ = _ := by
        rw [integral_sub ((Lp.memLp w).integrable (by norm_num)) (integrable_const _),
          integral_const, measureReal_side M e, smul_eq_mul]
  have ho : ‖o‖ ≤ Real.sqrt l[e] := by
    simpa only [abs_one, mul_one, measureReal_side M e] using (norm_const_le (μ := λ[e]) 1)
  have hw : (∫ x, navierStokesParallelogramSideTrace M t e v x ∂λ[e]) =
      ∫ x, w x ∂λ[e] :=
    integral_congr_ae (poissonParallelogramCellSideTraceL_ae_eq M t hσT e.1 e.2 (R[e.1] v)).symm
  rw [sideMean, hw, div_sub' hℓ.ne', ← hi, abs_div, abs_of_pos hℓ,
    map_sub, sideTrace_const M t hσT _ _ c z hz]
  calc
    _ ≤ (Real.sqrt l[e] * ‖w - u‖) / l[e] :=
      (div_le_div_iff_of_pos_right hℓ).2 <|
        (abs_real_inner_le_norm o (w - u)).trans (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
    _ = _ := by
      apply (div_eq_div_iff hℓ.ne' (Real.sqrt_pos.2 hℓ).ne').2
      rw [mul_right_comm, Real.mul_self_sqrt hℓ.le, mul_comm]
      rfl

include hpar hσT in
private theorem sideMean_partner (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (e : I × Fin 4) (v : H[Ω]) :
    sideMean M t (F.partner e) v = sideMean M t e v := by
  let e' := F.partner e
  have hμ : λ[e'] = λ[e] :=
    poissonParallelogramSideMeasure_eq_of_midpoint_eq M hpar _ _ (F.same_midpoint e)
  have hℓ : l[e'] = l[e] := by rw [← measureReal_side M e', ← measureReal_side M e, hμ]
  have ht := @navierStokesParallelogramSideTrace_partner Ω I M F hpar BT t hd hσT e v
  unfold sideMean
  change (∫ x, navierStokesParallelogramSideTrace M t e' v x ∂λ[e']) / l[e'] = _
  rw [hℓ, hμ, integral_congr_ae ht]

private theorem sideMean_eq_zero (e : I × Fin 4) (v : H[Ω])
    (ht : navierStokesParallelogramSideTrace M t e v =ᵐ[λ[e]] (fun _ => 0)) :
    sideMean M t e v = 0 := by
  change (∫ x, navierStokesParallelogramSideTrace M t e v x ∂λ[e]) / l[e] = 0
  have hi : (∫ x, navierStokesParallelogramSideTrace M t e v x ∂λ[e]) = 0 :=
    (integral_congr_ae ht).trans (by simp)
  rw [hi, zero_div]

private theorem shape_nonneg_and_sum (x : V) (hx : x ∈ quadrilateralReferenceCell) :
    (∀ a : Fin 4, 0 ≤ quadrilateralShape a (fun i => x i)) ∧
      ∑ a : Fin 4, quadrilateralShape a (fun i => x i) = 1 := by
  have he : (fun i : Fin 2 => x i) = ![x 0, x 1] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  constructor
  · intro a
    have h₀ := hx 0
    have h₁ := hx 1
    have hR : 0 ≤ x 0 + 1 := by linarith [h₀.1]
    have hT : 0 ≤ x 1 + 1 := by linarith [h₁.1]
    rw [equation_1_26]
    fin_cases a
    · change 0 ≤ (x 0 - 1) * (x 1 - 1) / 4
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₀.2)
        (sub_nonpos.mpr h₁.2)) (by norm_num)
    · change 0 ≤ -(x 0 + 1) * (x 1 - 1) / 4
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hR)
        (sub_nonpos.mpr h₁.2)) (by norm_num)
    · change 0 ≤ (x 0 + 1) * (x 1 + 1) / 4
      exact div_nonneg (mul_nonneg hR hT) (by norm_num)
    · change 0 ≤ -(x 0 - 1) * (x 1 + 1) / 4
      exact div_nonneg (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr h₀.2)) hT) (by norm_num)
  · simp [Fin.sum_univ_four, equation_1_26]
    ring

include hpar in
private theorem q1_pointwise_sub_le [Finite I] (i : I) (data : V → ℝ) {c d : ℝ}
    (hdata : ∀ a : Fin 4, |data (M.vertex i a) - c| ≤ d)
    {y : V} (hy : y ∈ quadrilateralCell (M.vertex i)) :
    |M.q1Assembly.interpolate data y - c| ≤ d := by
  obtain ⟨x, hx, rfl⟩ := hy
  have he := M.q1Interpolate_eqOn_parallelogram i (hpar i) data
    (show quadrilateralElementMap (M.vertex i) x ∈ quadrilateralCell (M.vertex i) from ⟨x, hx, rfl⟩)
  have ht := congrFun (parallelogramQ1Interpolate_comp (M.strictConvex i) (hpar i) data) x
  rw [he, show parallelogramQ1Interpolate (M.strictConvex i) data
      (quadrilateralElementMap (M.vertex i) x) = _ from ht, poissonReferenceQ1_eq_quadMap]
  let q := fun a : Fin 4 => quadrilateralShape a (fun j => x j)
  have hs := shape_nonneg_and_sum x hx
  have hsum : (∑ a, q a) = 1 := hs.2
  have hv (a : Fin 4) : quadrilateralElementMap (M.vertex i) (quadrilateralReferenceVertex a) =
      M.vertex i a := by
    simpa [affineEdgePoint] using quadrilateralElementMap_affineEdgePoint (M.vertex i) a (-1)
  change |(∑ a, q a * data (quadrilateralElementMap (M.vertex i) (quadrilateralReferenceVertex a)))
    - c| ≤ d
  simp_rw [hv]
  have hsub : (∑ a, q a * data (M.vertex i a)) - c = ∑ a, q a * (data (M.vertex i a) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hsub]
  calc
    _ ≤ ∑ a, |q a * (data (M.vertex i a) - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, q a * d := Finset.sum_le_sum fun a _ => by
      rw [abs_mul, abs_of_nonneg (hs.1 a)]
      exact mul_le_mul_of_nonneg_left (hdata a) (hs.1 a)
    _ = d := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem side_subset_cell (i : I) (a : Fin 4) :
    segment ℝ (M.vertex i a) (M.vertex i (a + 1)) ⊆ quadrilateralCell (M.vertex i) := by
  rw [← affineEdgePoint_image]
  rintro y ⟨s, hs, rfl⟩
  rw [← quadrilateralElementMap_affineEdgePoint]
  exact ⟨_, quadrilateralReferenceEdgePoint_mem a hs, rfl⟩

include hpar in
private theorem q1_centered_local [Finite I] (i : I) (data : V → ℝ) {c d : ℝ} (hd : 0 ≤ d)
    (hdata : ∀ a : Fin 4, |data (M.vertex i a) - c| ≤ d)
    (c₀ : H[K[i]]) (hc₀ : fn c₀ =ᵐ[μ[K[i]]] fun _ => c) :
    let z := R[i] (M.q1SobolevInterpolate data) - c₀
    ‖weakDeriv z 0‖ ≤ 2 * J[i] * d ∧
    ∀ a : Fin 4, ‖poissonParallelogramCellSideTraceL M t hσT i a z‖ / Real.sqrt l[(i,a)] ≤ d := by
  intro z
  let f := M.q1Assembly.interpolate data
  have hrep : fn z =ᵐ[μ[K[i]]] fun x => f x - c := by
    refine (fn_sub _ _).trans (((fn_restrictL (M.cell_le i) _).trans ?_).sub hc₀)
    exact (M.q1Assembly.fn_sobolevInterpolate (by decide) 2 data).filter_mono
      (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  have hpoint {x : V} (hx : x ∈ quadrilateralCell (M.vertex i)) : |f x - c| ≤ d :=
    q1_pointwise_sub_le M hpar i data hdata hx
  refine ⟨?_, fun a => ?_⟩
  · let : IsFiniteMeasure μ[K[i]] := (BT i).isFiniteMeasure_volume_restrict
    rw [← cellVolume_sqrt M hpar i, ← measureReal_restrict_apply_univ]
    apply norm_le_of_ae_abs_le _ hd
    filter_upwards [hrep, ae_restrict_mem (K[i]).isOpen.measurableSet] with x hr hx
    change |fn z x| ≤ d
    rw [hr]
    exact hpoint (closure_quadrilateralOpenCell (M.strictConvex i) ▸ subset_closure hx)
  · have hf : ContinuousOn (fun x => f x - c) (closure (K[i] : Set V)) :=
      ((M.q1Assembly.interpolate_continuousOn data).mono
        (closure_mono (M.cell_le i))).sub continuousOn_const
    have ht := poissonParallelogramCellSideTraceL_ae_eq_of_rep M t hσT i a z hf hrep
    have h := norm_le_of_ae_abs_le (poissonParallelogramCellSideTraceL M t hσT i a z) hd (by
      filter_upwards [ht, ae_mem_segment (M.vertex i a) (M.vertex i (a + 1))] with x hr hx
      rw [hr]
      exact hpoint (side_subset_cell M i a hx))
    apply (div_le_iff₀ (Real.sqrt_pos.2 (poissonParallelogramSideLength_pos M i (hpar i) a))).2
    rw [mul_comm, ← measureReal_side M (i, a)]
    exact h

variable [Fintype I] (D : M.EssentialBoundarySides) {N L : ℕ}
  (G : ParallelogramQ1AveragingPaths M F D N L)

private def patchEnergy (v : H[Ω]) (i : I) : ℝ :=
  ∑ j ∈ G.patch i, gradNorm (R[j] v) ^ 2

private theorem patchEnergy_nonneg (v : H[Ω]) (i : I) : 0 ≤ patchEnergy M F D G v i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem grad_le_patch (v : H[Ω]) {i j : I} (hj : j ∈ G.patch i) :
    gradNorm (R[j] v) ≤ Real.sqrt (patchEnergy M F D G v i) := by
  rw [← Real.sqrt_sq (gradNorm_nonneg (R[j] v))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun k => gradNorm (R[k] v) ^ 2) (fun _ _ => sq_nonneg _) hj

private theorem gradNorm_sq_sum (v : H[Ω]) :
    (∑ i, gradNorm (R[i] v) ^ 2) = gradNorm v ^ 2 := by
  let P := stokesQuadrilateralPartition M
  have hV := memSobolev_fn v
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) p₂
    M.cell_le M.cell_disjoint P.cover hV
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hV.mono_set (M.cell_le i)).sobolevSeminorm_ne_top)] at he
  have hS : poissonTriangleDerivativeSq Ω 1 (fn v) =
      ∑ i, poissonTriangleDerivativeSq K[i] 1 (fn v) := by
    simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he
  rw [← poissonTriangleDerivativeSq_one, hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  unfold poissonTriangleDerivativeSq
  rw [sobolevSeminorm_congr_ae (fn_restrictL (M.cell_le i) v)]

private theorem sum_patchEnergy (v : H[Ω]) :
    (∑ i, patchEnergy M F D G v i) ≤ (L : ℝ) * gradNorm v ^ 2 := by
  classical
  let g (j : I) := gradNorm (R[j] v) ^ 2
  calc
    _ = ∑ i, ∑ j, if j ∈ G.patch i then g j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j => j ∈ G.patch i) = G.patch i by simp]
      rfl
    _ = ∑ j, (↑(Finset.univ.filter (fun i => j ∈ G.patch i)).card : ℝ) * g j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j, (L : ℝ) * g j := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast G.overlap j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, gradNorm_sq_sum M v]

private def averagingData (v : H[Ω]) (x : V) : ℝ := by
  classical
  exact if x ∈ D.vertices then 0 else cellMean M (G.owner x) v

set_option maxHeartbeats 850000 in
-- Bound the variation along the whole-side path and use the anchored endpoint.
include hpar hσT in
private theorem averagingData_sub_cellMean_le
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (v : H[Ω]) (hessential : ∀ e ∈ D.sides, sideMean M t e v = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hside : ∀ e : I × Fin 4, |sideMean M t e v - cellMean M e.1 v| ≤
      C * gradNorm (R[e.1] v)) (i : I) (a : Fin 4) :
    |averagingData M F D G v (M.vertex i a) - cellMean M i v| ≤
      (2 * (N : ℝ) + 1) * C * Real.sqrt (patchEnergy M F D G v i) := by
  classical
  obtain ⟨n, hn, walk, hstart, hmem, hpath, hess, hfree⟩ := G.path i a
  let S := Real.sqrt (patchEnergy M F D G v i)
  let c (k : ℕ) := cellMean M (walk k) v
  have hSn : 0 ≤ S := Real.sqrt_nonneg _
  have ha (k : ℕ) (hk : k ≤ n) : gradNorm (R[walk k] v) ≤ S :=
    grad_le_patch M F D G v (hmem k hk)
  have hstep (k : ℕ) (hk : k < n) : |c (k + 1) - c k| ≤ 2 * (C * S) := by
    obtain ⟨b, hb⟩ := hpath k hk
    let e := (walk k, b)
    let b₀ := sideMean M t e v
    have hleft : |b₀ - c k| ≤ C * S :=
      (hside e).trans (mul_le_mul_of_nonneg_left (ha k hk.le) hC)
    have hr := hside (F.partner e)
    rw [sideMean_partner M F hpar t hσT hd e v, show (F.partner e).1 = walk (k + 1) from hb] at hr
    have hright : |b₀ - c (k + 1)| ≤ C * S :=
      hr.trans (mul_le_mul_of_nonneg_left (ha (k + 1) hk) hC)
    have htri : |c (k + 1) - c k| ≤ |b₀ - c (k + 1)| + |b₀ - c k| := by
      simpa only [Real.norm_eq_abs, abs_sub_comm (c (k + 1)) b₀, dist_eq_norm] using
        dist_triangle (c (k + 1)) b₀ (c k)
    linarith only [htri, hleft, hright]
  have hw (k : ℕ) (hk : k ≤ n) : |c k - c 0| ≤ 2 * (k : ℝ) * (C * S) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := ih (Nat.le_of_succ_le hk)
      have h₁ := hstep k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      have h₂ : |c (k + 1) - c 0| ≤ |c (k + 1) - c k| + |c k - c 0| := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using dist_triangle (c (k + 1)) (c k) (c 0)
      refine h₂.trans ((add_le_add h₁ hh).trans_eq ?_)
      push_cast
      ring
  have hx : c 0 = cellMean M i v := congrArg (fun j => cellMean M j v) hstart
  have hlast : |averagingData M F D G v (M.vertex i a) - c n| ≤ C * S := by
    by_cases he : M.vertex i a ∈ D.vertices
    · obtain ⟨b, hb, _⟩ := hess he
      have hs := hside (walk n, b)
      rw [hessential (walk n, b) hb] at hs
      simp only [averagingData, ite_eq_left he]
      exact hs.trans (mul_le_mul_of_nonneg_left (ha n le_rfl) hC)
    · simp only [averagingData, ite_eq_right he, c, hfree he, sub_self, abs_zero]
      exact mul_nonneg hC hSn
  have htri : |averagingData M F D G v (M.vertex i a) - c 0| ≤
      |averagingData M F D G v (M.vertex i a) - c n| + |c n - c 0| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using
      dist_triangle (averagingData M F D G v (M.vertex i a)) (c n) (c 0)
  have hnl := mul_le_mul_of_nonneg_right
    (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn) (mul_nonneg hC hSn)
  rw [← hx]
  calc
    _ ≤ C * S + 2 * (n : ℝ) * (C * S) := htri.trans (add_le_add hlast (hw n le_rfl))
    _ = C * S + 2 * ((n : ℝ) * (C * S)) := by ring
    _ ≤ C * S + 2 * ((N : ℝ) * (C * S)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hnl (by norm_num))
    _ = _ := by ring

set_option maxHeartbeats 900000 in
-- Sum the two normalized defects using the same conforming nodal data.
include G hpar hσ in
private theorem weighted_approximation_of_local_constants
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω) {A K₀ ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ K₀) (hρ : 0 ≤ ρ)
    (hshape : ∀ i, h[i] * (J[i])⁻¹ ≤ K₀ * ρ) (hscale : ∀ i, J[i] ≤ K₀ * h[i])
    (hcell : ∀ i (u : H[K[i]]), (∫ x, fn u x ∂μ[K[i]]) = 0 →
      ‖weakDeriv u 0‖ / h[i] ≤ A * gradNorm u ∧
        ∀ a : Fin 4, ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ /
          Real.sqrt l[(i,a)] ≤ A * (h[i] * (J[i])⁻¹) * gradNorm u) :
    let C := A * (K₀ * ρ)
    let d := (2 * (N : ℝ) + 1) * C
    let Cv := A + 2 * K₀ * d
    let Ce := C + d
    PoissonParallelogramQ1WeightedApproximation M t hσT tg D
      (Real.sqrt ((Cv ^ 2 + 4 * Ce ^ 2) * (L : ℝ))) := by
  classical
  intro C d Cv Ce v hv
  let S (i : I) := Real.sqrt (patchEnergy M F D G v i)
  let a := averagingData M F D G v
  let w := M.q1SobolevInterpolate a
  have hw : w ∈ M.q1EssentialTestSpace D := (M.mem_q1EssentialTestSpace_iff D _).2
    ⟨a, fun x hx => by simp [a, averagingData, hx], rfl⟩
  let W : M.q1EssentialTestSpace D := ⟨w, hw⟩
  have hC : 0 ≤ C := mul_nonneg hA (mul_nonneg hB hρ)
  have hd₀ : 0 ≤ d := mul_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) + 1) hC
  have hcenter (i : I) := centered_cell M hpar i v
  choose m hm hmean hgrad using hcenter
  have hloc (i : I) := hcell i (R[i] v - m i) (hmean i)
  have hside (e : I × Fin 4) : |sideMean M t e v - cellMean M e.1 v| ≤
      C * gradNorm (R[e.1] v) := by
    refine (sideMean_sub_le M hpar t hσT e v _ (m e.1) (hm e.1)).trans ?_
    have hh := (hloc e.1).2 e.2
    rw [hgrad e.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hshape e.1) hA) (gradNorm_nonneg _))
  refine ⟨W, ?_⟩
  have hK (i : I) := grad_le_patch M F D G v (G.self_mem i)
  have hessential (e : I × Fin 4) (he : e ∈ D.sides) : sideMean M t e v = 0 := by
    have hex : e ∈ F.exterior := (F.exterior_iff e).2 (D.subset_frontier e he)
    have ht : navierStokesParallelogramSideTrace M t e v =ᵐ[λ[e]] (fun _ => 0) :=
      @navierStokesParallelogramSideTrace_essential Ω I M F B BT tg t
        hd hσ hσT D e hex he v hv
    exact sideMean_eq_zero M t e v ht
  have hn (i : I) (j : Fin 4) : |a (M.vertex i j) - cellMean M i v| ≤ d * S i := by
    simpa only [a, d, S, mul_assoc] using
      averagingData_sub_cellMean_le M F hpar t hσT D G hd v hessential hC hside i j
  have hwloc (i : I) := q1_centered_local M hpar t hσT i a
    (mul_nonneg hd₀ (Real.sqrt_nonneg _)) (hn i) (m i) (hm i)
  have he (i : I) : R[i] (v - w) = (R[i] v - m i) - (R[i] w - m i) := by
    rw [map_sub, sub_sub_sub_cancel_right]
  have hvdef (i : I) : ‖weakDeriv (R[i] (v - w)) 0‖ / h[i] ≤ Cv * S i := by
    have hh := poissonParallelogramCellScale_pos M i
    have hl := (hloc i).1
    rw [hgrad i] at hl
    have ha₀ := hl.trans (mul_le_mul_of_nonneg_left (hK i) hA)
    have ha₁ : ‖weakDeriv (R[i] w - m i) 0‖ / h[i] ≤ (2 * K₀ * d) * S i := by
      apply (div_le_iff₀ hh).2
      calc
        _ ≤ 2 * J[i] * (d * S i) := (hwloc i).1
        _ ≤ 2 * (K₀ * h[i]) * (d * S i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hscale i) (by norm_num))
            (mul_nonneg hd₀ (Real.sqrt_nonneg _))
        _ = _ := by ring
    rw [he i, show weakDeriv ((R[i] v - m i) - (R[i] w - m i)) 0 =
        weakDeriv (R[i] v - m i) 0 - weakDeriv (R[i] w - m i) 0 from
        (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 K[i] volume 0).map_sub _ _]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hh.le).trans ?_
    rw [add_div, show Cv = A + 2 * K₀ * d from rfl, add_mul]
    exact add_le_add ha₀ ha₁
  have hsdef (i : I) (j : Fin 4) : ‖T[(i,j)] (v - w)‖ / Real.sqrt l[(i,j)] ≤ Ce * S i := by
    have hl := (hloc i).2 j
    rw [hgrad i] at hl
    have ha₀ := hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hshape i) hA) (hK i)
      (gradNorm_nonneg _) hC)
    change ‖poissonParallelogramCellSideTraceL M t hσT i j (R[i] (v - w))‖ /
      Real.sqrt l[(i,j)] ≤ Ce * S i
    rw [he i, map_sub]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [add_div, show Ce = C + d from rfl, add_mul]
    exact add_le_add ha₀ ((hwloc i).2 j)
  have hsums (i : I) :
      (‖weakDeriv (R[i] (v - w)) 0‖ / h[i]) ^ 2 +
        (∑ j : Fin 4, (‖T[(i,j)] (v - w)‖ / Real.sqrt l[(i,j)]) ^ 2) ≤
          (Cv ^ 2 + 4 * Ce ^ 2) * patchEnergy M F D G v i := by
    calc
      _ ≤ (Cv * S i) ^ 2 + ∑ _ : Fin 4, (Ce * S i) ^ 2 :=
        add_le_add
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg _)
            (poissonParallelogramCellScale_pos M i).le) (hvdef i) 2)
          (Finset.sum_le_sum fun j _ => pow_le_pow_left₀
            (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hsdef i j) 2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, mul_pow, S, Real.sq_sqrt (patchEnergy_nonneg M F D G v i)]
        ring
  change poissonParallelogramWeightedDefectSq M t hσT (v - w) ≤
    (Real.sqrt ((Cv ^ 2 + 4 * Ce ^ 2) * L) * gradNorm v) ^ 2
  unfold poissonParallelogramWeightedDefectSq
  have hnn : 0 ≤ Cv ^ 2 + 4 * Ce ^ 2 := by positivity
  calc
    _ ≤ ∑ i, (Cv ^ 2 + 4 * Ce ^ 2) * patchEnergy M F D G v i :=
      Finset.sum_le_sum fun i _ => hsums i
    _ ≤ (Cv ^ 2 + 4 * Ce ^ 2) * ((L : ℝ) * gradNorm v ^ 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_patchEnergy M F D G v) hnn
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]

set_option maxHeartbeats 650000 in
-- Only the fixed reference square and the three geometric bounds enter the constant.
/-- Physical mixed-boundary Q₁ averaging with a constant uniform in the mesh.
The three family bounds are the affine chart condition number, the number
of whole-side steps to the nodal owner or essential side, and patch overlap. -/
theorem exists_poissonParallelogramQ1WeightedApproximation {ρ : ℝ} (hρ : 0 ≤ ρ) (N L : ℕ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
      (F : NavierStokesParallelogramSidePairing M)
      (_hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
      (_hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
      (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (D : M.EssentialBoundarySides),
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      ParallelogramQ1AveragingPaths M F D N L →
      (∀ i, let A := parallelogramLinearPart (M.strictConvex i)
        ‖(A.symm : V →L[ℝ] V)‖ * ‖(A : V →L[ℝ] V)‖ ≤ ρ) →
      PoissonParallelogramQ1WeightedApproximation M t hσT tg D C := by
  obtain ⟨A, hA, hAref⟩ := exists_poissonParallelogram_centeredCellBounds
  obtain ⟨B, hB, hBref⟩ := exists_parallelogram_normalized_chart_norms_le
  let c := A * (B * ρ)
  let d := (2 * (N : ℝ) + 1) * c
  let Cv := A + 2 * B * d
  let Ce := c + d
  let K := Real.sqrt ((Cv ^ 2 + 4 * Ce ^ 2) * (L : ℝ))
  refine ⟨K + 1, by dsimp only [K]; positivity, ?_⟩
  intro Ω I _ M F hpar BΩ BT tg t hσ hσT D hd G hρmesh
  have hshape (i : I) :
      poissonParallelogramCellScale M i * (poissonParallelogramJacobianRoot M i)⁻¹ ≤ B * ρ :=
    (hBref (M.strictConvex i)).1.trans (mul_le_mul_of_nonneg_left (hρmesh i) hB.le)
  have hsize (i : I) :
      poissonParallelogramJacobianRoot M i ≤ B * poissonParallelogramCellScale M i :=
    (hBref (M.strictConvex i)).2.2
  have h := weighted_approximation_of_local_constants M F hpar tg t hσ hσT D G hd
    hA.le hB.le hρ hshape hsize (hAref M hpar t hσT)
  intro v hv
  obtain ⟨w, hw⟩ := h v hv
  refine ⟨w, hw.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (gradNorm_nonneg _)) 2

end
end ElmanSilvesterWathen.Chapter08
