/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.FoldingCharts
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.LocalFoldExtension

/-!
# Bounded first-order Sobolev extension on Lipschitz domains
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff

noncomputable section

namespace IsLipschitzDomain

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
local notation "H[" Ω "]" => SobolevEuclidean (d + 1) 1 2 Ω

set_option maxHeartbeats 1800000 in
-- Assemble the local fold maps in the common whole-space Sobolev target.
/-- A bounded Lipschitz domain admits a bounded linear extension of H¹
functions to the whole space. The boundary pieces extend by folding along
the Lipschitz graphs and the remaining piece extends by zero. -/
theorem exists_extensionL_two {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ P : H[Ω] →L[ℝ] H[⊤], ∀ u, fn (P u) =ᵐ[volume.restrict (Ω : Set V)] fn u := by
  classical
  have hfront : IsCompact (frontier (Ω : Set V)) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose! r hr L F hF hfix hvol using fun x hx ↦ hΩ.exists_local_fold Ω.isOpen (x₀ := x) hx
  obtain ⟨s, hs, hcover⟩ := hfront.elim_nhds_subcover (fun x ↦ Metric.ball x (r x))
    fun x hx ↦ Metric.ball_mem_nhds x (hr x hx)
  obtain ⟨η, θ, hη, hθ, -, -, hsum, hθc, hθsub, hηΓ⟩ :=
    hfront.exists_contDiff_partitionOfUnity (ι := s) (U := fun i ↦ Metric.ball i (r i))
      (fun _ ↦ Metric.isOpen_ball) (fun z hz ↦ by
        obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hcover hz)
        exact mem_iUnion.2 ⟨⟨x, hxs⟩, hx⟩)
  have hlocal (i : s) : ∃ P : H[Ω] →L[ℝ] H[⊤],
      ∀ u, fn (P u) =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ θ i x * fn u x :=
    SobolevEuclidean.exists_extensionL_of_localFold (hΩ.hasSmoothDensity hb (by norm_num))
      (hF i (hs i i.property)) (hθ i) (hθc i)
      (fun z hz ↦ hfix i (hs i i.property) z ⟨hz.1, hθsub i hz.2⟩)
      (hvol i (hs i i.property) _ (isClosed_tsupport _).measurableSet (hθsub i))
  choose P hP using hlocal
  have hηsub : HasCompactSupport fun x ↦ η x - 1 := by
    have he : (fun x ↦ η x - 1) = -(∑ i, θ i) := by
      funext x
      rw [Pi.neg_apply, Finset.sum_apply]
      linarith only [hsum x]
    rw [he]
    exact (HasCompactSupport.finset_sum fun i _ ↦ hθc i).neg
  let hcut : IsSobolevCutoff Ω η := IsSobolevCutoff.of_hasCompactSupport_sub hη hηsub hηΓ
  let P₀ : H[Ω] →L[ℝ] H[⊤] := extendZeroMulL ℝ b 2 volume hcut
  let A : H[Ω] →L[ℝ] H[⊤] := P₀ + ∑ i, P i
  refine ⟨A, fun u ↦ ?_⟩
  have hR : ∀ i : s, fn (P i u) =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ θ i x * fn u x :=
    fun i ↦ hP i u
  have hsum' : fn (∑ i, P i u) =ᵐ[volume.restrict (Ω : Set V)] ∑ i, fn (P i u) :=
    ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤) (fn_finset_sum Finset.univ fun i ↦ P i u)
  have hadd : fn (P₀ u + ∑ i, P i u) =ᵐ[volume.restrict (Ω : Set V)]
      fn (P₀ u) + fn (∑ i, P i u) :=
    ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤) (fn_add (P₀ u) (∑ i, P i u))
  filter_upwards [hadd, hsum', fn_extendZeroMulL_restrict hcut u, ae_all_iff.2 hR]
    with x ha hs' h0 hi
  simp only [A, add_apply, sum_apply, ha, Pi.add_apply,
    hs', Finset.sum_apply, hi]
  change fn (P₀ u) x + ∑ i, θ i x * fn u x = fn u x
  rw [show fn (P₀ u) x = η x * fn u x from h0, ← Finset.sum_mul, ← add_mul, hsum, one_mul]

/-- A bounded Lipschitz domain is an extension domain for H¹. -/
theorem isSobolevExtensionDomain_two {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) : IsSobolevExtensionDomain (d + 1) 2 Ω := by
  obtain ⟨P, hP⟩ := hΩ.exists_extensionL_two hb
  exact ⟨P.comp (Submodule.subtypeL ⊤), fun u ↦ hP u.1⟩

end IsLipschitzDomain
