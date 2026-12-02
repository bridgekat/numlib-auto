/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Basic

/-!
# Agreement of Sobolev traces of restrictions on shared boundary measures
-/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace

namespace BoundaryData.TraceFamily

noncomputable section

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "H[" k "," G "]" => SobolevEuclidean d k 2 G
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

set_option maxHeartbeats 2800000 in
-- The two trace maps are compared in a common boundary L² space.
/-- Restrictions of a global Sobolev function have the same trace on
any measure dominated by the two cell boundary measures. -/
theorem traces_match_of_smoothDensity
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    {G₀ G₁ : Opens V} (h₀ : G₀ ≤ Ω) (h₁ : G₁ ≤ Ω)
    {B₀ : BoundaryData G₀} {B₁ : BoundaryData G₁}
    (T₀ : B₀.TraceFamily) (T₁ : B₁.TraceFamily)
    {σ : Measure V} (hσ₀ : σ ≤ B₀.σ) (hσ₁ : σ ≤ B₁.σ) (v : H[1,Ω]) :
    let b := (basisFun (Fin d) ℝ).toBasis
    (T₀.traceL 2 p₂ (restrictL ℝ b 1 2 volume h₀ v) : V → ℝ) =ᵐ[σ]
      T₁.traceL 2 p₂ (restrictL ℝ b 1 2 volume h₁ v) := by
  let b := (basisFun (Fin d) ℝ).toBasis
  let F₀ : H[1,Ω] →L[ℝ] Lp ℝ 2 σ :=
    (Lp.monoMeasureL hσ₀).comp ((T₀.traceL 2 p₂).comp (restrictL ℝ b 1 2 volume h₀))
  let F₁ : H[1,Ω] →L[ℝ] Lp ℝ 2 σ :=
    (Lp.monoMeasureL hσ₁).comp ((T₁.traceL 2 p₂).comp (restrictL ℝ b 1 2 volume h₁))
  obtain ⟨f, hf, _, z, hz, hlim⟩ := hd.exists_seq_contDiff_one v
  have he (j : ℕ) : F₀ (z j) = F₁ (z j) := by
    have ht {G : Opens V} (hG : G ≤ Ω) {C : BoundaryData G} (T : C.TraceFamily)
        (hσ : σ ≤ C.σ) :
        ((Lp.monoMeasureL hσ) (T.traceL 2 p₂ (restrictL ℝ b 1 2 volume hG (z j))) : V → ℝ)
          =ᵐ[σ] f j := by
      have hr := (fn_restrictL hG (z j)).trans
        ((hz j).filter_mono (ae_mono (Measure.restrict_mono hG le_rfl)))
      exact (Lp.coeFn_monoMeasureL hσ _).trans ((T.traceL_ae_eq 2 p₂ _ _
        hr (hf j).continuous.continuousOn).filter_mono (ae_mono hσ))
    exact Lp.ext ((ht h₀ T₀ hσ₀).trans (ht h₁ T₁ hσ₁).symm)
  have h : F₀ v = F₁ v := tendsto_nhds_unique_of_eventuallyEq
    (F₀.continuous.continuousAt.tendsto.comp hlim)
    (F₁.continuous.continuousAt.tendsto.comp hlim) (Eventually.of_forall he)
  refine (Lp.coeFn_monoMeasureL hσ₀ _).symm.trans ?_
  change (F₀ v : V → ℝ) =ᵐ[σ] _
  rw [h]
  exact Lp.coeFn_monoMeasureL hσ₁ _

end

end BoundaryData.TraceFamily
