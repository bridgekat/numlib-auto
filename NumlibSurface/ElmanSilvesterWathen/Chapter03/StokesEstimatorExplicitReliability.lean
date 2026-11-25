/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorResidualDual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualOrthogonality
import Numlib.Analysis.Sobolev.Boundary.RegularOpenTriangulation

/-! # Explicit global reliability of the fitted enclosed Stokes residual -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

section Indicator

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)

/-- The explicit Stokes indicator weights the momentum residual by the
cell and side lengths and includes the unweighted divergence energy. -/
def stokesRectangleExplicitEstimatorSq : ℝ :=
  (∑ k : Fin 2, poissonRectangleVolumeSideWeightedSq M
    (fun i => (stokesAposterioriResiduals (wT i) (pT i)).1 k)
    (fun e => stokesRectanglePhysicalStress R B tr wT pT hσs e k)) +
    ∑ i, ‖(stokesAposterioriResiduals (wT i) (pT i)).2‖ ^ 2

/-- The cell divergence contributions sum to the global divergence energy. -/
theorem stokesRectangleDivergenceSq_eq (w : StokesVelocity Ω)
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i)) :
    (∑ i, ‖(stokesAposterioriResiduals (wT i) (pT i)).2‖ ^ 2) = ‖stokesDivergence Ω w‖ ^ 2 := by
  have h (i : I) : (stokesAposterioriResiduals (wT i) (pT i)).2 =
      stokesRectangleRestrictPressure M i (stokesDivergence Ω w) := by
    rw [stokesRectangleRestrictPressure_divergence, hw]
    rfl
  simp only [h]
  exact (poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition _).symm

end Indicator

private theorem stokesVectorGrad_le_norm {Ω : Opens V} (v : StokesVelocity Ω) :
    Real.sqrt (∑ k : Fin 2, gradNorm (v k) ^ 2) ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2)

set_option maxHeartbeats 6000000 in
-- The physical residual, test norm, and two pressure carriers use different coercions.
/-- **Equation (3.150)** of [elman2014finite] for the enclosed rectangular
Stokes problem. The discrete pair solves the actual stabilized mixed
equations, so in particular its momentum row is orthogonal to the
homogeneous assembled Q₁ tests. The reliability constant depends on the
common shape bound and on the continuous B-stability constant. -/
theorem theorem_3_18_explicitReliability_enclosed (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      {M : PoissonRectangleQ1Mesh Ω I} (R : PoissonRectangleSideRefinement M)
      (_hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (_hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
      (hσs : ∀ e : I × Fin 4,
        (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
      (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
      (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
      (_hw : ∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i))
      (_hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
      (Q Qh : Submodule ℝ (StokesPressure Ω))
      (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
      {γ : ℝ}, 0 < γ →
      let X := stokesZeroBoundaryVelocity Ω
      let hI := M.triangulation.interiorEdgesSubset_of_regularOpen _hreg
      let Xh := stokesRectangleQ1VelocityTestSpace M R hI
      stokesBStability Ω X Q γ →
      (u - w) ∈ X → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) →
      stokesDivergence Ω u = 0 →
      (∀ (v : Xh) (q : Qh), stabilizedStokesMixedForm Ω c (w, ph) (v, q) = 0) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * Real.sqrt (stokesRectangleExplicitEstimatorSq R B tr wT pT hσs) := by
  obtain ⟨K, hK, hC⟩ := poissonRectangleVolumeSideDual_bound_of_sideChains ρ hρ
  let C := max (2 * K) 1
  have hCpos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro Ω I _ M R hreg ha B tr hσ hσs u w p ph wT pT hw hp Q Qh c γ hγ
    X hI Xh hstable he hpErr hMom hDiv hdisc
  classical
  let S := poissonRectangleDirichletSides M R
  have hcover : frontier (Ω : Set V) ⊆ M.essentialSides S := by
    have h : frontier (Ω : Set V) = M.essentialSides S := by
      dsimp only [S]
      rw [poissonRectangleDirichletSides_essential_eq_triangular,
        M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
      rfl
    exact h.le
  have hX : Xh ≤ X := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover
  let r (k : Fin 2) (i : I) := (stokesAposterioriResiduals (wT i) (pT i)).1 k
  let s (k : Fin 2) (e : I × Fin 4) := stokesRectanglePhysicalStress R B tr wT pT hσs e k
  let D (k : Fin 2) := poissonRectangleVolumeSideDual M R (r k) (s k)
  let d (k : Fin 2) := poissonRectangleVolumeSideWeightedSq M (r k) (s k)
  let η := Real.sqrt (stokesRectangleExplicitEstimatorSq R B tr wT pT hσs)
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hweak (v : X) (q : StokesPressure Ω) :
      stokesMixedForms Ω (u, p) (v, q) = stokesMixedLoad Ω 0 (v, q) := by
    have hpress : stokesPressureForm Ω q u = 0 := by
      change ⟪q, stokesDivergence Ω u⟫_ℝ = 0
      rw [hDiv, inner_zero_right]
    simp only [stokesMixedForms_apply, stokesMixedLoad_apply, hpress, sub_zero, zero_apply]
    exact hMom v
  have hdiscrete (v : Xh) (q : Qh) :
      stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω 0 (v, q) := by
    rw [hdisc, stokesMixedLoad_apply, zero_apply]
  have hdual (v : X) :
      stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
        ∑ k : Fin 2, D k ((v : StokesVelocity Ω) k) :=
    stokesRectangleMomentumError_eq_dual R B tr wT pT hσs u w p ph hw hp hσ hMom v
  have horth (k : Fin 2) (v : H[Ω])
      (hv : v ∈ M.q1TestSpace (M.triangulation.traceFamily hI) S) : D k v = 0 := by
    let a : StokesVelocity Ω := PiLp.single 2 k v
    have ha : a ∈ Xh := by
      intro j
      by_cases hj : j = k
      · subst j
        change (PiLp.single 2 k v : StokesVelocity Ω) k ∈
          M.q1TestSpace (M.triangulation.traceFamily hI) S
        rw [PiLp.single_eq_same]
        exact hv
      · change (PiLp.single 2 k v : StokesVelocity Ω) j ∈
          M.q1TestSpace (M.triangulation.traceFamily hI) S
        rw [PiLp.single_eq_of_ne 2 hj]
        exact Submodule.zero_mem _
    have hm := proposition_3_19 X Xh hX Qh c 0 u w p ph hweak hdiscrete ⟨a, ha⟩
    have hb₀ : stokesPressureForm Ω (0 : StokesPressure Ω) (u - w) = 0 := by
      simp only [map_zero, zero_apply]
    simp only [stokesMixedForms_apply, hb₀, sub_zero] at hm
    have hs := hdual ⟨a, hX ha⟩
    change stokesVelocityForm Ω (u - w) a - stokesPressureForm Ω (p - ph) a = 0 at hm
    rw [hm, Finset.sum_eq_single k] at hs
    · simpa only [a, PiLp.single_eq_same] using hs.symm
    · intro j _ hj
      change D j ((PiLp.single 2 k v : StokesVelocity Ω) j) = 0
      rw [PiLp.single_eq_of_ne 2 hj, map_zero]
    · simp
  have hd (k : Fin 2) : 0 ≤ d k := poissonRectangleVolumeSideWeightedSq_nonneg M _ _
  have hηd (k : Fin 2) : Real.sqrt (d k) ≤ η := by
    apply Real.sqrt_le_sqrt
    exact (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hηdiv : ‖stokesDivergence Ω w‖ ≤ η := by
    rw [← Real.sqrt_sq (norm_nonneg (stokesDivergence Ω w))]
    apply Real.sqrt_le_sqrt
    change _ ≤ (∑ k, d k) + ∑ i, ‖(stokesAposterioriResiduals (wT i) (pT i)).2‖ ^ 2
    rw [stokesRectangleDivergenceSq_eq wT pT w hw]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hd k)
  have hM (v : X) : |stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v| ≤
      (2 * K) * η * ‖v‖ := by
    rw [hdual]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin 2, K * ‖v‖ * η := by
        refine Finset.sum_le_sum fun k _ => ?_
        let q := (v : StokesVelocity Ω) k
        have hz := (M.triangulation.traceFamily hI).traceL_eq_zero_of_mem_zero
          ENNReal.ofNat_ne_top (v.property k)
        have hT :
            poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides S) q = 0 :=
          Lp.eq_zero_iff_ae_eq_zero.mpr
            ((poissonBoundaryTrace_ae_eq (M.triangulation.traceFamily hI)
              (M.essentialSides S) q).trans
              ((Lp.eq_zero_iff_ae_eq_zero.mp hz).filter_mono
                (ae_mono Measure.restrict_le_self)))
        have hl := hC M R hI S (fun _ hh => (Finset.mem_filter.mp hh).2)
          (poissonRectangleAveragingSideChain_fullDirichlet M R) ha (r k) (s k) (horth k) q hT
        exact hl.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((gradNorm_le_norm q).trans (PiLp.norm_apply_le _ k)) hK.le)
          (hηd k) (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by rw [Fin.sum_univ_two]; ring
  let y : StokesDiscretePair Ω X Q := WithLp.toLp 1 (⟨u - w, he⟩, ⟨p - ph, hpErr⟩)
  have hnorm : ‖stokesDiscreteMixedForm Ω X Q y‖ ≤ C * η := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [Real.norm_eq_abs, stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    change |stokesVelocityForm Ω (u - w) z.fst - stokesPressureForm Ω z.snd (u - w) -
      stokesPressureForm Ω (p - ph) z.fst| ≤ C * η * ‖z‖
    have hpress : -stokesPressureForm Ω z.snd (u - w) =
        ⟪(z.snd : StokesPressure Ω), stokesDivergence Ω w⟫_ℝ := by
      change -⟪(z.snd : StokesPressure Ω), stokesDivergence Ω (u - w)⟫_ℝ = _
      rw [map_sub, hDiv, zero_sub, inner_neg_right, neg_neg]
    rw [sub_right_comm, sub_eq_add_neg, hpress, WithLp.prod_norm_eq_of_L1]
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((hM z.fst).trans ?_) ((abs_real_inner_le_norm _ _).trans ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη) (norm_nonneg _)
    · calc
        _ ≤ ‖z.snd‖ * η := mul_le_mul_of_nonneg_left hηdiv (norm_nonneg _)
        _ = 1 * η * ‖z.snd‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) (norm_nonneg _)
  have hb := (hstable y).trans hnorm
  have hv : ‖y‖ = ‖u - w‖ + ‖p - ph‖ := WithLp.prod_norm_eq_of_L1 y
  calc
    _ ≤ ‖y‖ := hv ▸ add_le_add (stokesVectorGrad_le_norm (u - w)) le_rfl
    _ ≤ (C / γ) * η := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
      exact hb

end

end ElmanSilvesterWathen.Chapter03
