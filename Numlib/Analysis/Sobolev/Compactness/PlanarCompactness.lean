/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Compactness

/-!
# Compact planar inclusion from a bounded first-order extension
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal NNReal

noncomputable section
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace HasSobolevExtensionOn

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "μ[" D "]" => Measure.restrict (volume : Measure V) (D : Set V)
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "L4[" D "]" => Lp ℝ 4 μ[D]

variable {Ω : Opens V} {S : Submodule ℝ H[Ω]}

set_option maxHeartbeats 1800000 in
-- The extension, restriction and compact embedding use three distinct Sobolev domains.
/-- On a bounded planar open set, a subspace of the first-order Sobolev
space with a bounded extension has compact inclusion into L⁴.
Only the subspace's extension at exponent two is needed. -/
theorem exists_compact_toL4 (hS : HasSobolevExtensionOn S)
    (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ E : S →L[ℝ] L4[Ω], IsCompactOperator E ∧
      ∀ u : S, E u =ᵐ[μ[Ω]] fn (u : H[Ω]) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : V)
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let B : Opens V := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hΩB : Ω ≤ B := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hchart : IsContDiffChartDomain 1 (B : Set V) :=
    (isContDiffDomain_ball (0 : V) hR).isContDiffChartDomain.of_le (by simp)
  have hbB : Bornology.IsBounded (B : Set V) := Metric.isBounded_ball
  have hB := IsSobolevExtensionDomainAll.of_isContDiffChartDomain hchart
    (hbB.closure.subset frontier_subset_closure)
  let : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hm, hC⟩ := SobolevEuclidean.isCompactEmbedding_toLp_of_le_of_isSobolevExtensionDomainAll
    (p := (2 : NNReal)) (q := (4 : NNReal)) hB hbB.measure_lt_top.ne le_rfl (by norm_num)
  let C : H[B] →L[ℝ] L4[B] := ⟨toLpₗ ℝ b 1 2 B volume hm, hC.continuous⟩
  have hcomp : IsCompactOperator C := hC.isCompactOperator
  let Q : H[⊤] →L[ℝ] H[B] := restrictL ℝ b 1 2 volume le_top
  let r : L4[B] →L[ℝ] L4[Ω] := Lp.monoMeasureL (Measure.restrict_mono hΩB le_rfl)
  refine ⟨r.comp (C.comp (Q.comp P)), (hcomp.comp_clm (Q.comp P)).clm_comp r, fun u ↦ ?_⟩
  change (r (C (Q (P u))) : V → ℝ) =ᵐ[μ[Ω]] fn (u : H[Ω])
  refine (Lp.coeFn_monoMeasureL (Measure.restrict_mono hΩB le_rfl) (C (Q (P u)))).trans ?_
  have hCfn : (C (Q (P u)) : V → ℝ) =ᵐ[μ[B]] fn (Q (P u)) :=
    toLpₗ_coeFn hm _
  have hQfn : fn (Q (P u)) =ᵐ[μ[Ω]] fn (P u) :=
    ae_restrict_of_ae_restrict_of_subset hΩB (fn_restrictL le_top (P u))
  have hCfn' : (C (Q (P u)) : V → ℝ) =ᵐ[μ[Ω]] fn (Q (P u)) :=
    ae_restrict_of_ae_restrict_of_subset hΩB hCfn
  exact hCfn'.trans (hQfn.trans (hP u))

end HasSobolevExtensionOn

namespace SobolevEuclideanZero

/-- The homogeneous first-order Sobolev space on any bounded planar open
set embeds compactly into L⁴ by zero extension. -/
theorem exists_compact_toL4 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ E : SobolevEuclideanZero 2 1 2 Ω →L[ℝ] Lp ℝ 4 (volume.restrict (Ω : Set _)),
      IsCompactOperator E ∧
        ∀ u : SobolevEuclideanZero 2 1 2 Ω, E u =ᵐ[volume.restrict (Ω : Set _)]
          fn (u : SobolevEuclidean 2 1 2 Ω) :=
  (hasSobolevExtensionOn (N := 2) (p := 2) (Ω := Ω)).exists_compact_toL4 hb

end SobolevEuclideanZero
