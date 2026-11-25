/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedLoads
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorFittedMoments

/-! # Local midpoint stress efficiency at an interior or natural side -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

set_option maxHeartbeats 7400000 in
-- A physical midpoint lift is compared on both the global and incident-cell trace carriers.
/-- On each active side, the mixed stress moment is bounded by the
momentum error on its incident cells. The global test has the common
midpoint trace on that side and vanishes on the selected essential sides.
The cell momentum residual is zero. -/
theorem stokesRectangle_mixedStressMoment_efficiency
    {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
    (R : PoissonRectangleSideRefinement M)
    (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
    (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4))
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
    (hσs : ∀ e : I × Fin 4,
      (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hvol : stokesRectangleForcedMomentum M (0 : Fin 2 → StokesPressure Ω) wT pT = 0)
    (hMom : ∀ v : (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI)
      (M.essentialSides D)).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
        stokesRectangleMixedMomentumLoad R D 0 n v)
    (e : I × Fin 4) (heD : e ∉ D) (k : Fin 2) :
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n k e
    |rectangleMidpointResidualMoment (M.cells e.1) e.2 s| ≤
      ∑ i ∈ poissonRectangleIncidentCells M e, 2 * Real.sqrt (M.cells i).aspect *
        (gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) +
          ‖stokesRectangleRestrictPressure M i (p - ph)‖) := by
  classical
  let same (g : I × Fin 4) := poissonRectangleSideEndpoints M g = poissonRectangleSideEndpoints M e
  let S := poissonRectangleIncidentCells M e
  let E := Finset.univ.filter same
  have hS (i : I) : i ∈ S ↔ ∃ a, same (i, a) := by
    simp [S, poissonRectangleIncidentCells, same]
  obtain ⟨b, F, hF, hb, htrace, hpiece, hzero⟩ :=
    exists_poissonRectangleAdjustedEdgeBubbleLift M e 1 0 0
  have ht (g : I × Fin 4) : EqOn F
      (if same g then poissonRectangleBubble (M.cells g.1) (some g.2) else 0)
      ((M.cells g.1).edge g.2) := by
    intro x hx
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h := htrace g t ht
    simp only [zero_apply, add_zero, one_mul] at h
    have hb' := poissonRectangleBubble_on_side (M.cells g.1) (some g.2) g.2 t
    rw [ite_eq_left rfl] at hb'
    change poissonRectangleBubble (M.cells g.1) (some g.2)
      (AffineMap.lineMap (poissonRectangleSideEndpoints M g).1
        (poissonRectangleSideEndpoints M g).2 t) = _ at hb'
    change F (AffineMap.lineMap (poissonRectangleSideEndpoints M g).1
      (poissonRectangleSideEndpoints M g).2 t) = (if same g then 4 * t * (1 - t) else 0) at h
    change F (AffineMap.lineMap (poissonRectangleSideEndpoints M g).1
      (poissonRectangleSideEndpoints M g).2 t) = (if same g then
        poissonRectangleBubble (M.cells g.1) (some g.2) else 0)
          (AffineMap.lineMap (poissonRectangleSideEndpoints M g).1
            (poissonRectangleSideEndpoints M g).2 t)
    by_cases hg : same g
    · simpa only [ite_eq_left hg, hb'] using h
    · simpa only [ite_eq_right hg, Pi.zero_apply] using h
  let tg := M.triangulation.traceFamily hI
  let Γ := M.essentialSides D
  have hDir : poissonBoundaryTrace tg Γ b = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hfull := tg.traceL_ae_eq 2 ENNReal.ofNat_ne_top b F hb hF
    refine (poissonBoundaryTrace_ae_eq tg Γ b).trans
      ((hfull.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_)
    apply (ae_restrict_mem (M.measurableSet_essentialSides D)).mono
    intro x hx
    obtain ⟨g, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hgD, hxg⟩ := mem_iUnion.mp hx
    have hn : ¬ same g := by
      intro hg
      rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e g hg.symm with hg | ⟨h, hg⟩
      · exact heD (hg.symm ▸ hgD)
      · exact (poissonRectanglePartner_not_boundary M R e h) (hg ▸ hD g hgD)
    simpa only [ite_eq_right hn, Pi.zero_apply] using ht g hxg
  let v : StokesVelocity Ω := PiLp.single 2 k b
  have hv : stokesBoundaryTrace Ω tg Γ v = 0 := by
    apply PiLp.ext
    intro j
    rw [stokesBoundaryTrace_apply]
    change poissonBoundaryTrace tg Γ (v j) = 0
    by_cases hj : j = k
    · subst j
      simpa only [v, PiLp.single_eq_same] using hDir
    · simp only [v, PiLp.single_eq_of_ne 2 hj, map_zero]
  let sr (g : I × Fin 4) := stokesRectangleMixedStress R B tr D wT pT hσs n k g
  let N (g : I × Fin 4) (j : Fin 2) : V → ℝ := n g j
  let m (g : I × Fin 4) := stokesRectangleStressMoment R B tr wT pT D N g k
  have hm (g : I × Fin 4) :
      rectangleMidpointResidualMoment (M.cells g.1) g.2 (sr g) = m g := by
    have hsr : (sr g : V → ℝ) =ᵐ[poissonRectangleSideMeasure M g]
        stokesRectangleSubtractedStressResidual R B tr wT pT D N g k := MemLp.coeFn_toLp _
    exact integral_congr_ae (hsr.mul EventuallyEq.rfl)
  have hsame (g : I × Fin 4) (hg : same g) : m g = m e := by
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e g hg.symm with h | ⟨h, rfl⟩
    · rw [h]
    · exact stokesRectangleStressMoment_partner R B tr wT pT D N e h k
  have hside (g : I × Fin 4) :
      ⟪sr g, poissonRectangleSideTraceL M R g b⟫_ℝ = if same g then m e else 0 := by
    have h := (poissonRectangleSideTraceL_ae_eq M R g b).trans
      (poissonRectangleSideTrace_of_representative M R g b hF hb)
    have ht' := h.trans ((ae_mem_segment _ _).mono fun x hx => ht g hx)
    rw [L2.inner_eq_integral_mul]
    by_cases hg : same g
    · rw [ite_eq_left hg, ← hsame g hg, ← hm g]
      rw [ite_eq_left hg] at ht'
      exact integral_congr_ae (EventuallyEq.rfl.mul ht')
    · rw [ite_eq_right hg] at ht' ⊢
      exact integral_eq_zero_of_ae (ht'.mono fun x hx => by
        change sr g x * poissonRectangleSideTraceL M R g b x = 0
        rw [hx, Pi.zero_apply, mul_zero])
  have hmoment := stokesRectangleMixedMomentum_eq_dual R B tr D wT pT hσs n hI hD hσ
    0 w v ph hw hp hv
  rw [hvol, Finset.sum_eq_single k] at hmoment
  swap
  · intro j _ hj
    simp only [v, PiLp.single_eq_of_ne 2 hj, map_zero]
  swap
  · simp
  simp only [v, PiLp.single_eq_same, poissonRectangleVolumeSideDual_apply,
    Pi.zero_apply, inner_zero_left, zero_sub, ← Finset.sum_neg_distrib,
    ← Fintype.sum_prod_type'] at hmoment
  change stokesRectangleMixedMomentumLoad R D 0 n v - stokesVelocityForm Ω w v +
      stokesPressureForm Ω ph v = ∑ g : I × Fin 4, -⟪sr g, poissonRectangleSideTraceL M R g b⟫_ℝ
      at hmoment
  rw [Finset.sum_neg_distrib] at hmoment
  simp only [hside, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hmoment
  have herr : stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
      -((E.card : ℝ) * m e) := by
    have h := hMom ⟨v, hv⟩
    change stokesVelocityForm Ω u v - stokesPressureForm Ω p v = _ at h
    rw [map_sub, sub_apply, map_sub, sub_apply]
    exact (by dsimp only [E] at *; linarith only [h, hmoment])
  let z (i : I) := poissonRectangleRestrictH1 M i b
  let L (i : I) := stokesVelocityForm (M.cells i).cell
      (stokesRectangleRestrictVelocity M i (u - w)) (PiLp.single 2 k (z i)) -
    stokesPressureForm (M.cells i).cell
      (stokesRectangleRestrictPressure M i (p - ph)) (PiLp.single 2 k (z i))
  have hLoc : (∑ i, L i) = -((E.card : ℝ) * m e) := by
    rw [stokesVelocityForm_eq_sum_rectangles M, stokesPressureForm_eq_sum_rectangles M,
      ← Finset.sum_sub_distrib] at herr
    simpa only [v, stokesRectangleRestrictVelocity_single, L] using herr
  have hfn (i : I) : fn (z i) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] F :=
    (fn_restrictL (M.cell_le i) b).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hb)
  have hz (i : I) (hi : i ∉ S) : z i = 0 := by
    apply ext_of_fn_ae_eq
    refine (hfn i).trans (.trans ?_ (fn_zero (E := V) (F := ℝ)).symm)
    exact (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
      (fun x hx => hzero i (fun a ha => hi ((hS i).mpr ⟨a, ha⟩)) (subset_closure hx))
  have heq : (E.card : ℝ) * m e = -(∑ i ∈ S, L i) := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_), hLoc, neg_neg]
    have hb0 : (PiLp.single 2 k (z i) : StokesVelocity (M.cells i).cell) = 0 := by
      rw [hz i hi]
      apply PiLp.ext
      intro j
      by_cases hj : j = k
      · subst j
        rw [PiLp.single_eq_same]
        rfl
      · rw [PiLp.single_eq_of_ne 2 hj]
        rfl
    simp only [L, hb0, map_zero, sub_zero]
  have hE : 1 ≤ (E.card : ℝ) := by
    have he : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact_mod_cast (Finset.one_le_card.mpr ⟨e, he⟩)
  change |rectangleMidpointResidualMoment (M.cells e.1) e.2 (sr e)| ≤ _
  rw [hm e]
  calc
    |m e| ≤ (E.card : ℝ) * |m e| := le_mul_of_one_le_left (abs_nonneg _) hE
    _ = |(E.card : ℝ) * m e| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ (E.card : ℝ) by positivity)]
    _ = |∑ i ∈ S, L i| := by rw [heq, abs_neg]
    _ ≤ ∑ i ∈ S, |L i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨a, ha⟩ := (hS i).mp hi
      have hrep : fn (z i) =ᵐ[volume.restrict ((M.cells i).cell : Set V)]
          poissonRectangleBubble (M.cells i) (some a) := by
        refine (hfn i).trans ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono ?_)
        intro x hx
        simpa only [poissonRectangleAffineEdgeBubble, zero_apply, add_zero, one_mul, zero_mul]
          using hpiece (i, a) ha (subset_closure hx)
      let err := gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) +
        ‖stokesRectangleRestrictPressure M i (p - ph)‖
      have herr0 : 0 ≤ err := add_nonneg (gradNorm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ err * gradNorm (z i) := stokesCellMomentum_single_abs_le _ _ _ _
        _ ≤ err * (2 * Real.sqrt (M.cells i).aspect) :=
          mul_le_mul_of_nonneg_left (poissonRectangleEdgeBubble_gradNorm_le _ _ _ hrep) herr0
        _ = _ := by ring

set_option maxHeartbeats 5200000 in
-- Compare the two trace realizations on a single polynomial test space.
/-- With zero volume residual the solved mixed correction agrees with the
original fitted Stokes correction on the same physical bubble space. -/
theorem stokesRectangleMomentumCorrection_eq_fitted_of_zero
    {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
    (R : PoissonRectangleSideRefinement M)
    (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
    (D : Finset (I × Fin 4))
    (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
    (hσs : ∀ e : I × Fin 4,
      (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
    (i : I) (k : Fin 2) :
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n k
    let j := stokesRectangleLocalStressJump R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) i
    stokesRectangleMomentumCorrection M R D 0 s i =
      stokesLocalVelocityCorrection (M.cells i)
        (poissonRectangleActiveBubbleSides D i) (tr i) j k := by
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let Q := poissonRectangleBubbleSpace T A
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n k
  let j := stokesRectangleLocalStressJump R B tr wT pT D
    (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) i
  let z₁ := stokesRectangleMomentumCorrection M R D 0 s i
  let z₂ := stokesLocalVelocityCorrection T A (tr i) j k
  have hsame (v : Q) : Elliptic.dirichletForm T.cell (z₁ : H[T.cell]) v =
      Elliptic.dirichletForm T.cell (z₂ : H[T.cell]) v := by
    have h₁ := stokesRectangleMomentumCorrection_spec M R D 0 s i v
    have h₂ := stokesLocalVelocityCorrection_apply T A (tr i) j k v
    change Elliptic.dirichletForm T.cell (z₁ : H[T.cell]) v = _ at h₁
    change Elliptic.dirichletForm T.cell (z₂ : H[T.cell]) v = _ at h₂
    rw [h₁, h₂, Pi.zero_apply, Elliptic.load_apply_inner, inner_zero_left, zero_sub]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    let σ := poissonRectangleSideMeasure M (i, a)
    let F := poissonRectangleBubbleRep T A v
    have hF : Continuous F := by
      let c := (poissonRectangleBubbleCoordinates T A).symm v
      change Continuous (fun x => ∑ α : Option ↥A,
        c α * poissonRectangleBubble T (Option.map Subtype.val α) x)
      exact continuous_finsetSum _ fun α _ => continuous_const.mul
        (continuous_stokesEstimatorBubble T (Option.map Subtype.val α))
    have ht₁ := poissonRectangleCellSideTraceL_ae_eq_of_representative M R (i, a) (v : H[T.cell])
      hF (fn_poissonRectangleBubbleRep T A v)
    have ht₂ : (poissonBoundaryTrace (tr i) (T.edge a) (v : H[T.cell]) : V → ℝ)
        =ᵐ[(B i).σ.restrict (T.edge a)] F := by
      exact (poissonBoundaryTrace_ae_eq (tr i) (T.edge a) v).trans
        (((tr i).traceL_ae_eq 2 ENNReal.ofNat_ne_top v F (fn_poissonRectangleBubbleRep T A v)
          hF.continuousOn).filter_mono (ae_mono Measure.restrict_le_self))
    let J := stokesRectangleSubtractedStressResidual R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) (i, a) k
    have hs₁ : (s (i, a) : V → ℝ) =ᵐ[σ] J := MemLp.coeFn_toLp _
    have hs₂ : (j a k : V → ℝ) =ᵐ[(B i).σ.restrict (T.edge a)] J := MemLp.coeFn_toLp _
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x, J x * F x ∂σ := integral_congr_ae (hs₁.mul ht₁)
      _ = ∫ x, J x * F x ∂(B i).σ.restrict (T.edge a) := by rw [hσs (i, a)]
      _ = _ := (integral_congr_ae (hs₂.mul ht₂)).symm
  let d : Q := z₁ - z₂
  have hd : Elliptic.dirichletForm T.cell (d : H[T.cell]) (d : H[T.cell]) = 0 := by
    change Elliptic.dirichletForm T.cell ((z₁ : H[T.cell]) - (z₂ : H[T.cell])) (d : H[T.cell]) = 0
    rw [map_sub, sub_apply, hsame d, sub_self]
  obtain ⟨c₀, hc₀, hc⟩ := poissonRectangleBubbleSpace_coercive T A
  have hz : c₀ * ‖d‖ ^ 2 ≤ 0 := by
    have h := hc d
    change c₀ * ‖d‖ ^ 2 ≤ Elliptic.dirichletForm T.cell (d : H[T.cell]) (d : H[T.cell]) at h
    rwa [hd] at h
  have hdz : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hz hc₀) (sq_nonneg _)))
  exact sub_eq_zero.mp hdz

end
end ElmanSilvesterWathen.Chapter03
