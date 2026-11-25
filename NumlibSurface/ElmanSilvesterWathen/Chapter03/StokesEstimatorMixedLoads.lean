/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorForcedReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalizedResidual

/-! # Fitted Stokes reliability with mixed traction and a volume force -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (D : Finset (I × Fin 4))

/-- The (L^2) body force and the prescribed traction on the natural
exterior sides, integrated against the global Sobolev test. -/
def stokesRectangleMixedMomentumLoad [Fintype I] (f : Fin 2 → StokesPressure Ω)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e)) :
    StokesVelocity Ω →L[ℝ] ℝ := by
  classical
  exact ∑ k : Fin 2, ((Elliptic.load Ω (f k) +
    ∑ e : I × Fin 4, if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then
      (innerSL ℝ (n e k)).comp (poissonRectangleSideTraceL M R e) else 0)).comp
        (PiLp.proj 2 (fun _ : Fin 2 => H[Ω]) k)

/-- The full cell momentum residual is the restricted body force plus
the discrete Laplacian minus the discrete pressure gradient. -/
def stokesRectangleForcedMomentum (M : PoissonRectangleQ1Mesh Ω I)
    (f : Fin 2 → StokesPressure Ω)
    (wT : ∀ i : I, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i : I, H[(M.cells i).cell])
    (k : Fin 2) (i : I) : StokesPressure (M.cells i).cell :=
  stokesRectangleRestrictPressure M i (f k) + (stokesAposterioriResiduals (wT i) (pT i)).1 k

variable (wT : ∀ i : I, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i : I, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
  (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))

set_option maxHeartbeats 1600000 in
-- Restrict the square-integrable stress to the matching physical arclength.
include hσs in
private theorem stress_memLp (e : I × Fin 4) (k : Fin 2) :
    MemLp (stokesRectangleSubtractedStressResidual R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) e k) 2 (poissonRectangleSideMeasure M e) := by
  have h := stokesRectangleSubtractedStressResidual_memLp R B tr wT pT D
    (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) e k
  rw [hσs e] at h
  exact h

/-- The actual signed traction residual in the physical arclength space.
It uses half the interior stress sum and computed minus prescribed natural traction. -/
def stokesRectangleMixedStress (k : Fin 2) (e : I × Fin 4) :
    Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
  (stress_memLp R B tr D wT pT hσs n e k).toLp _

private theorem mixedStress_ae (k : Fin 2) (e : I × Fin 4) :
    (stokesRectangleMixedStress R B tr D wT pT hσs n k e : V → ℝ)
      =ᵐ[poissonRectangleSideMeasure M e]
      stokesRectangleSubtractedStressResidual R B tr wT pT D (fun e k => (n e k : V → ℝ)) e k :=
  MemLp.coeFn_toLp _

/-- Essential incidences have zero signed traction residual. -/
theorem stokesRectangleMixedStress_eq_zero_of_essential
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (k : Fin 2) (e : I × Fin 4) (he : e ∈ D) :
    stokesRectangleMixedStress R B tr D wT pT hσs n k e = 0 := by
  classical
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (mixedStress_ae R B tr D wT pT hσs n k e).trans
    (Eventually.of_forall fun x => by
      simp [stokesRectangleSubtractedStressResidual, stokesRectangleStressResidual, hD e he, he])

set_option maxHeartbeats 1800000 in
-- The two trace operators are defined using different restricted measures.
include hσs in
private theorem cellSideTrace_ae (e : I × Fin 4) (v : H[(M.cells e.1).cell]) :
    (tr e.1).traceL 2 ENNReal.ofNat_ne_top v =ᵐ[poissonRectangleSideMeasure M e]
      poissonRectangleCellSideTraceL M R e v := by
  have hle : poissonRectangleSideMeasure M e ≤ (B e.1).σ := by
    rw [← hσs e]
    exact Measure.restrict_le_self
  let F : H[(M.cells e.1).cell] →L[ℝ] Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
    (Lp.monoMeasureL hle).comp ((tr e.1).traceL 2 ENNReal.ofNat_ne_top)
  let G := poissonRectangleCellSideTraceL M R e
  have hD : SobolevEuclidean.HasSmoothDensity 2 2 (M.cells e.1).cell :=
    ((M.cells e.1).isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
      ENNReal.ofNat_ne_top
  obtain ⟨f, hf, _, z, hz, hlim⟩ := hD.exists_seq_contDiff_one v
  have hEq (j : ℕ) : F (z j) = G (z j) := by
    apply Lp.ext
    exact (Lp.coeFn_monoMeasureL hle _).trans
      ((((tr e.1).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ (f j) (hz j)
        (hf j).continuous.continuousOn).filter_mono (ae_mono hle)).trans
          (poissonRectangleCellSideTraceL_ae_eq_of_representative M R e (z j)
            (hf j).continuous (hz j)).symm)
  have h : F v = G v :=
    tendsto_nhds_unique_of_eventuallyEq ((F.continuous.tendsto v).comp hlim)
      ((G.continuous.tendsto v).comp hlim) (Eventually.of_forall hEq)
  have hF : (F v : V → ℝ) =ᵐ[poissonRectangleSideMeasure M e]
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top v :=
    Lp.coeFn_monoMeasureL hle _
  rw [h] at hF
  exact hF.symm

private theorem sameSideMeasure (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectangleSideMeasure M (poissonRectanglePartner M R e he) =
      poissonRectangleSideMeasure M e := by
  let g := poissonRectanglePartner M R e he
  change edgeMeasure (poissonRectangleSideEndpoints M g).1 (poissonRectangleSideEndpoints M g).2 =
    edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
  rw [(poissonRectanglePartner_endpoints M R e he).1]

private theorem volume_load_eq_sum [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (f : StokesPressure Ω) (v : H[Ω]) :
    Elliptic.load Ω f v = ∑ i, Elliptic.load (M.cells i).cell
      (stokesRectangleRestrictPressure M i f) (poissonRectangleRestrictH1 M i v) := by
  let P : StokesElementPartition Ω I :=
    ⟨fun i => (M.cells i).cell, M.cell_le, M.ae_union, M.pairwise_disjoint.aedisjoint⟩
  rw [Elliptic.load_apply]
  change (∫ x in (Ω : Set V), f x * weakDeriv v 0 x) = _
  rw [P.integral_mul_eq_sum f (weakDeriv v 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.load_apply]
  exact integral_congr_ae
    ((Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f).symm.mul
      (fn_restrictL (M.cell_le i) v).symm)

set_option maxHeartbeats 6000000 in
-- The cell Green identity and arclength pairings use different trace carriers.
/-- The weak momentum defect for the actual body force and natural traction
is exactly the physical volume and side dual load on homogeneous mixed tests. -/
theorem stokesRectangleMixedMomentum_eq_dual [Fintype I]
    (hI : M.triangulation.InteriorEdgesSubset)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
    (f : Fin 2 → StokesPressure Ω) (w v : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w = stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hv : stokesBoundaryTrace Ω (M.triangulation.traceFamily hI) (M.essentialSides D) v = 0) :
    stokesRectangleMixedMomentumLoad R D f n v - stokesVelocityForm Ω w v +
      stokesPressureForm Ω ph v =
      ∑ k, poissonRectangleVolumeSideDual M R (stokesRectangleForcedMomentum M f wT pT k)
        (stokesRectangleMixedStress R B tr D wT pT hσs n k) (v k) := by
  classical
  let vT (i : I) := stokesRectangleRestrictVelocity M i v
  let s (e : I × Fin 4) (k : Fin 2) : V → ℝ := n e k
  let N (k : Fin 2) (e : I × Fin 4) :=
    stokesRectangleNaturalTractionMoment R B tr D s (fun i => vT i k) k e
  have hT (e : I × Fin 4) (k : Fin 2) :
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vT e.1 k) =ᵐ[poissonRectangleSideMeasure M e]
        poissonRectangleSideTraceL M R e (v k) := by
    rw [poissonRectangleSideTraceL_eq_cellSideTraceL]
    exact cellSideTrace_ae R B tr hσs e (vT e.1 k)
  have hT' (e : I × Fin 4) (k : Fin 2) :
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vT e.1 k) =ᵐ[poissonRectangleSideMeasure M e]
        poissonRectangleSideTrace M R e (v k) :=
    (hT e k).trans (poissonRectangleSideTraceL_ae_eq M R e (v k))
  have hm (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vT e.1 k) =ᵐ[poissonRectangleSideMeasure M e]
      (tr (poissonRectanglePartner M R e he).1).traceL 2 ENNReal.ofNat_ne_top
        (vT (poissonRectanglePartner M R e he).1 k) := by
    have ht := (hT' (poissonRectanglePartner M R e he) k).symm
    rw [sameSideMeasure R e he] at ht
    exact ((hT' e k).trans (poissonRectangleSideTrace_partner_ae_eq M R hI e he (v k))).trans ht
  have hz (e : I × Fin 4) (he : e ∈ D) (k : Fin 2) :
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vT e.1 k) =ᵐ[poissonRectangleSideMeasure M e]
        (fun _ => 0) := by
    have hk : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D)
        (v k) = 0 :=
      congrArg (fun z : StokesBoundaryValues
        (M.triangulation.boundaryData.σ.restrict (M.essentialSides D)) => z k) hv
    exact (hT' e k).trans (poissonRectangleSideTrace_ae_eq_zero_of_boundaryTrace_eq_zero
      M R hI D (v k) hk e he (hD e he))
  have hN (k : Fin 2) (e : I × Fin 4) :
      (if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then
        ⟪n e k, poissonRectangleSideTraceL M R e (v k)⟫_ℝ else 0) = N k e := by
    unfold N stokesRectangleNaturalTractionMoment
    split_ifs
    · rw [L2.inner_eq_integral_mul]
      exact integral_congr_ae (EventuallyEq.rfl.mul (hT e k).symm)
    · rfl
  have hload : stokesRectangleMixedMomentumLoad R D f n v =
      (∑ k, Elliptic.load Ω (f k) (v k)) + ∑ k, ∑ e, N k e := by
    unfold stokesRectangleMixedMomentumLoad
    simp only [sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    rw [← hN]
    split_ifs <;> simp
  let J (k : Fin 2) := ∑ i, ⟪stokesOutwardTraction (tr i) 1 (wT i) (pT i) k,
    (tr i).traceL 2 ENNReal.ofNat_ne_top (vT i k)⟫_ℝ
  let P (i : I) (k : Fin 2) := Elliptic.load (M.cells i).cell
    ((stokesAposterioriResiduals (wT i) (pT i)).1 k) (vT i k)
  have hgreen :
      -stokesVelocityForm Ω w v + stokesPressureForm Ω ph v =
      (∑ k, ∑ i, P i k) - ∑ k, J k := by
    have hc (i : I) :
        -stokesVelocityForm (M.cells i).cell (stokesRectangleRestrictVelocity M i w)
            (vT i) +
          stokesPressureForm (M.cells i).cell (stokesRectangleRestrictPressure M i ph) (vT i) =
        (∑ k, P i k) - ∑ k, ⟪stokesOutwardTraction (tr i) 1 (wT i) (pT i) k,
          (tr i).traceL 2 ENNReal.ofNat_ne_top (vT i k)⟫_ℝ := by
      rw [hw i, hp i, stokesVelocityForm_apply]
      have hb : stokesPressureForm (M.cells i).cell (weakDeriv (pT i) 0) (vT i) =
          ∑ k : Fin 2,
            ⟪weakDeriv (pT i) 0, weakDeriv (vT i k) (MultiIndexLE.single k)⟫_ℝ := by
        change ⟪weakDeriv (pT i) 0, stokesDivergence (M.cells i).cell (vT i)⟫_ℝ = _
        rw [stokesDivergence_apply, inner_sum]
      rw [hb, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ =>
        stokesCell_residual_green (tr i) (wT i) (pT i) (vT i k) k
    rw [stokesVelocityForm_eq_sum_rectangles M, stokesPressureForm_eq_sum_rectangles M,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    change (∑ i, (-stokesVelocityForm (M.cells i).cell (stokesRectangleRestrictVelocity M i w)
      (vT i) + stokesPressureForm (M.cells i).cell (stokesRectangleRestrictPressure M i ph)
        (vT i))) = _
    simp_rw [hc, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)),
      Finset.sum_comm (s := (Finset.univ : Finset I))]
  have hedge (k : Fin 2) :
      (∑ i, ∑ a, ⟪stokesRectangleMixedStress R B tr D wT pT hσs n k (i, a),
        poissonRectangleSideTraceL M R (i, a) (v k)⟫_ℝ) = J k - ∑ e, N k e := by
    let S (e : I × Fin 4) := ⟪stokesRectangleMixedStress R B tr D wT pT hσs n k e,
      poissonRectangleSideTraceL M R e (v k)⟫_ℝ
    change (∑ i, ∑ a, S (i, a)) = _
    rw [← Fintype.sum_prod_type S]
    have h := stokesRectangleStressPairing_eq R B tr wT pT D s (fun i => vT i k) k hσ
      (fun e => Lp.memLp (n e k)) (fun e he => hm e he k) (fun e he => hz e he k)
    refine (Finset.sum_congr rfl (fun e _ => ?_)).trans h
    unfold S
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((mixedStress_ae R B tr D wT pT hσs n k e).mul (hT e k).symm)
  have hr (k : Fin 2) (i : I) :
      ⟪stokesRectangleForcedMomentum M f wT pT k i, weakDeriv (vT i k) 0⟫_ℝ =
      Elliptic.load (M.cells i).cell (stokesRectangleRestrictPressure M i (f k)) (vT i k) +
        P i k := by
    simp only [stokesRectangleForcedMomentum, inner_add_left, Elliptic.load_apply_inner, P]
  have hd (k : Fin 2) :
      poissonRectangleVolumeSideDual M R (stokesRectangleForcedMomentum M f wT pT k)
        (stokesRectangleMixedStress R B tr D wT pT hσs n k) (v k) =
      (Elliptic.load Ω (f k) (v k) + ∑ i, P i k) - (J k - ∑ e, N k e) := by
    rw [poissonRectangleVolumeSideDual_apply, Finset.sum_sub_distrib, hedge]
    congr 1
    change (∑ i, ⟪stokesRectangleForcedMomentum M f wT pT k i,
      weakDeriv (vT i k) 0⟫_ℝ) = _
    simp only [hr, Finset.sum_add_distrib]
    congr 1
    exact (volume_load_eq_sum M (f k) (v k)).symm
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_add_distrib, hload]
  linarith only [hgreen]


set_option maxHeartbeats 3800000 in
-- The source's pressure gauge and the physical mixed trace are independent.
/-- The reliability direction of **Theorem 3.18** in [elman2014finite],
extended to an (L^2) volume force and natural traction on fitted whole
sides. The local equations use the full residual. The reliability bound adds
the center-moment volume oscillation and midpoint side oscillation. The
essential-side geometry and continuous mixed stability are explicit
hypotheses. -/
theorem theorem_3_18_reliability_with_oscillation_of_stability (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily),
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (f : Fin 2 → StokesPressure Ω)
        (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (wT : ∀ i : I, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i : I, H[(M.cells i).cell]),
      (∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i)) →
      (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) →
      ∀ (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ℓ := stokesRectangleMixedMomentumLoad R D f n
      let r := stokesRectangleForcedMomentum M f wT pT
      let s := stokesRectangleMixedStress R B tr D wT pT hσs n
      (stokesBStability Ω X Q γ ∨ stokesGradientBStability Ω X Q γ) →
      T_D u = T_D w → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tg D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D r s w +
          stokesRectangleResidualOscillationSq M r s) := by
  obtain ⟨C, hC, hbound⟩ := stokesRectangleReliability_of_momentumDual_of_stability ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R hI D hD hchain ha B tr hσ hσs f n u w p ph wT pT hw hp Q Qh c γ hγ
    tg T_D X ℓ r s hstable htrace hgauge hweak hDiv hdisc
  have he : u - w ∈ X := by
    change T_D (u - w) = 0
    rw [map_sub, htrace, sub_self]
  exact hbound M R hI D hD hchain ha r s
    (stokesRectangleMixedStress_eq_zero_of_essential R B tr D wT pT hσs n hD)
    u w p ph Q Qh c ℓ hγ hstable he hgauge hweak hDiv hdisc
    (fun v => stokesRectangleMixedMomentum_eq_dual R B tr D wT pT hσs n hI hD hσ
      f w v ph hw hp v.property)

set_option maxHeartbeats 4000000 in
-- The stability wrapper elaborates the full dependent fitted mesh data.
/-- The same bound in the full Sobolev sum norm. -/
theorem theorem_3_18_reliability_with_oscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily),
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (f : Fin 2 → StokesPressure Ω)
        (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (wT : ∀ i : I, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i : I, H[(M.cells i).cell]),
      (∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i)) →
      (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) →
      ∀ (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ℓ := stokesRectangleMixedMomentumLoad R D f n
      let r := stokesRectangleForcedMomentum M f wT pT
      let s := stokesRectangleMixedStress R B tr D wT pT hσs n
      stokesBStability Ω X Q γ →
      T_D u = T_D w → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tg D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D r s w +
          stokesRectangleResidualOscillationSq M r s) := by
  obtain ⟨C, hC, h⟩ := theorem_3_18_reliability_with_oscillation_of_stability ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R hI D hD hchain ha B tr hσ hσs f n u w p ph wT pT hw hp Q Qh c γ hγ
    tg T_D X ℓ r s hstable
  exact h M R hI D hD hchain ha B tr hσ hσs f n u w p ph wT pT hw hp Q Qh c hγ (.inl hstable)

end

end ElmanSilvesterWathen.Chapter03
