/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Zero

/-! # Extension by zero into a containing open set -/

open MeasureTheory Set Filter TopologicalSpace SobolevMultiIndex
open scoped Distributions ENNReal Topology ContDiff

noncomputable section

namespace SobolevEuclideanZero

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U Ω : Opens (EuclideanSpace ℝ (Fin n))}

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)
local notation "H[" Ω "]" => SobolevEuclidean n 1 p Ω
local notation "H₀[" Ω "]" => SobolevEuclideanZero n 1 p Ω

private def extensionToSobolev (Ω : Opens V) : H₀[U] →L[ℝ] H[Ω] :=
  (restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    1 p volume (le_top : Ω ≤ ⊤)).comp (extendZeroL n p U)

private theorem fn_extensionToSobolev (u : H₀[U]) :
    fn (extensionToSobolev Ω u) =ᵐ[μ[Ω]] (U : Set V).indicator (fn (u : H[U])) :=
  (fn_restrictL le_top _).trans ((fn_extendZeroL u).filter_mono
    (ae_mono Measure.restrict_le_self))

private theorem extensionToSobolev_mem_zero (hp : p ≠ ⊤) (h : U ≤ Ω) (u : H₀[U]) :
    extensionToSobolev Ω u ∈ H₀[Ω] := by
  obtain ⟨w, φ, hφ, hw⟩ := SobolevMultiIndexZero.exists_seq_testFunction_tendsto u.property
  have hw₀ (k : ℕ) : w k ∈ H₀[U] :=
    Submodule.le_topologicalClosure _ ⟨φ k, hφ k⟩
  let z (k : ℕ) : H₀[U] := ⟨w k, hw₀ k⟩
  have hz : Tendsto z atTop (𝓝 u) := tendsto_subtype_rng.2 hw
  have hlim := ((extensionToSobolev Ω).continuous.tendsto u).comp hz
  apply SobolevMultiIndexZero.isClosed.mem_of_tendsto hlim
  exact .of_forall fun k ↦ by
    obtain ⟨v, hv, he⟩ := SobolevEuclidean.mem_zero_of_contDiff_hasCompactSupport
      (Ω := Ω) hp ((φ k).contDiff.of_le (by simp)) (φ k).hasCompactSupport
      ((φ k).tsupport_subset.trans h)
    have hφ' := (SobolevMultiIndexZero.indicator_fn_ae_eq_testFunction (hφ k)).filter_mono
      (ae_mono Measure.restrict_le_self : ae μ[Ω] ≤ ae (volume : Measure V))
    have he' := (fn_extensionToSobolev (Ω := Ω) (z k)).trans hφ'
    change extensionToSobolev Ω (z k) ∈ H₀[Ω]
    rw [ext_of_fn_ae_eq (he'.trans he.symm)]
    exact hv

/-- Extend by zero from a smaller open set into a larger one. The image lies
in the homogeneous Sobolev space of the larger set. -/
def extendZeroWithin (hp : p ≠ ⊤) (h : U ≤ Ω) : H₀[U] →L[ℝ] H₀[Ω] :=
  (extensionToSobolev Ω).codRestrict H₀[Ω] (extensionToSobolev_mem_zero hp h)

/-- The extended function agrees almost everywhere with its indicator extension. -/
theorem fn_extendZeroWithin (hp : p ≠ ⊤) (h : U ≤ Ω) (u : H₀[U]) :
    fn (↑(extendZeroWithin hp h u) : H[Ω]) =ᵐ[μ[Ω]]
      (U : Set V).indicator (fn (u : H[U])) :=
  fn_extensionToSobolev u

/-- Inside the larger open set, every weak first derivative is extended by zero. -/
theorem weakDeriv_extendZeroWithin_single (hp : p ≠ ⊤) (h : U ≤ Ω) (u : H₀[U]) (i : Fin n) :
    weakDeriv (↑(extendZeroWithin hp h u) : H[Ω]) (MultiIndexLE.single i) =ᵐ[μ[Ω]]
      (U : Set V).indicator (weakDeriv (u : H[U]) (MultiIndexLE.single i)) :=
  (weakDeriv_restrictL le_top _ _).trans
    ((weakDeriv_extendZeroL_single u i).filter_mono (ae_mono Measure.restrict_le_self))

/-- Extension into a containing open set increases no Sobolev norm. -/
theorem norm_extendZeroWithin_le (hp : p ≠ ⊤) (h : U ≤ Ω) (u : H₀[U]) :
    ‖extendZeroWithin hp h u‖ ≤ ‖u‖ := by
  change ‖extensionToSobolev Ω u‖ ≤ ‖u‖
  exact (norm_restrictL_apply_le le_top _).trans_eq (norm_extendZeroL_apply u)

end SobolevEuclideanZero
