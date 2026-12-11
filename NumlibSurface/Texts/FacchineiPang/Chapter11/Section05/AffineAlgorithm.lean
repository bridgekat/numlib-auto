/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm

/-!
# Feasible affine potential-reduction trajectories
-/

open Set Bornology Filter Topology InteriorPoint LineSearch
open Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "P" => V × V × Z
local notation "D" => domain ι Z
local notation "X" => mixedIPCoordinates ⁻¹' D
local notation "S" => orthantLogTarget ι W

private theorem hasFDerivAt_affineField
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) (p : P) :
    HasFDerivAt (affineField q A B C) (affineLinearPart A B C).toContinuousLinearMap p :=
  ((affineLinearPart A B C).toContinuousLinearMap.hasFDerivAt (x := p)).const_add q

private theorem isMixedPZero_fderiv_affineField
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) (hP : IsMixedPZero A B C)
    (p : P) :
    IsMixedPZero (firstBlock (fderiv ℝ (affineField q A B C) p).toLinearMap)
      (secondBlock (fderiv ℝ (affineField q A B C) p).toLinearMap)
      (freeBlock (fderiv ℝ (affineField q A B C) p).toLinearMap) := by
  let L := affineLinearPart A B C
  rw [(hasFDerivAt_affineField q A B C p).fderiv]
  change IsMixedPZero (firstBlock L) (secondBlock L) (freeBlock L)
  have hA : firstBlock L = A := by
    ext u
    change L (WithLp.toLp 2 u, 0, 0) = A u
    simp [L, affineLinearPart_apply]
  have hB : secondBlock L = B := by
    ext u
    change L (0, WithLp.toLp 2 u, 0) = B u
    simp [L, affineLinearPart_apply]
  have hC : freeBlock L = C := by
    ext u
    change L (0, 0, u) = C u
    simp [L, affineLinearPart_apply]
  rwa [hA, hB, hC]

/-- The centered Newton equation in Algorithm 11.5.1 preserves a zero
affine field along the entire accepted trajectory. -/
theorem algorithm_11_5_1_affineField_eq_zero
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) {ζ γ : ℝ}
    {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hAlg : algorithm_11_5_1 (affineField q A B C) ζ γ σ x d i)
    (hzero : affineField q A B C (mixedIPCoordinates (x 0)) = 0) :
    ∀ k, affineField q A B C (mixedIPCoordinates (x k)) = 0 := by
  let e : E ≃L[ℝ] P := mixedIPCoordinates
  let G := mixedIPMap (affineField q A B C)
  let L := affineLinearPart A B C
  intro k
  induction k with
  | zero => exact hzero
  | succ k hk =>
    obtain ⟨_, _, _, hstep, _, hnext⟩ := hAlg.2.2 k
    have hG : DifferentiableAt ℝ G (x k) := by
      let f := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm
      exact (f.hasFDerivAt.comp (x k)
        ((hasFDerivAt_interiorMap (hasFDerivAt_affineField q A B C (e (x k)))).comp
          (x k) e.hasFDerivAt)).differentiableAt
    have hu : HasFDerivAt (fun p : E => affineField q A B C (e p))
        (L.toContinuousLinearMap.comp e.toContinuousLinearMap) (x k) :=
      (hasFDerivAt_affineField q A B C (e (x k))).comp _ e.hasFDerivAt
    have hv : HasFDerivAt (fun p : E => affineField q A B C (e p))
        ((WithLp.sndL 2 ℝ V W).comp (fderiv ℝ G (x k))) (x k) :=
      (WithLp.sndL 2 ℝ V W).hasFDerivAt.comp _ hG.hasFDerivAt
    have hd := congrArg (fun u : E => u.snd) hstep
    change affineField q A B C (e (x k)) +
      (fderiv ℝ G (x k) (d k)).snd = _ at hd
    have heq := congrArg (fun F : E →L[ℝ] W => F (d k)) (hv.fderiv.symm.trans hu.fderiv)
    change (fderiv ℝ G (x k) (d k)).snd = L (e (d k)) at heq
    rw [hk, zero_add, heq] at hd
    have hL : L (e (d k)) = 0 := by
      change L (e (d k)) = _ • (0 : W) at hd
      rwa [smul_zero] at hd
    rw [hnext]
    change q + L (e (x k + dyadicStep (i k) • d k)) = 0
    rw [map_add, map_smul, map_add, map_smul, hL, smul_zero, add_zero]
    exact hk

omit [Fintype ι] in
private theorem compact_positive_coordinates {Y : Type*} [TopologicalSpace Y]
    [Finite ι] {K : Set Y} (g : ι → Y → ℝ)
    (hg : ∀ i, Continuous (g i)) (hK : IsCompact K) (hKpos : ∀ u ∈ K, ∀ i, 0 < g i u) :
    ∃ δ > (0 : ℝ), ∀ u ∈ K, ∀ i, δ ≤ g i u := by
  let T : Set ℝ := ⋃ i : ι, g i '' K
  have hT : IsCompact T := isCompact_iUnion fun i => hK.image (hg i)
  by_cases hne : T.Nonempty
  · obtain ⟨δ, hδ, hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hδ
    obtain ⟨u, hu, he⟩ := hi
    have hd : 0 < δ := he ▸ hKpos u hu i
    refine ⟨δ, hd, fun x hx j => ?_⟩
    have hm : g j x ∈ T := mem_iUnion.mpr ⟨j, x, hx, rfl⟩
    exact hmin hm
  · refine ⟨1, one_pos, fun u hu i => (hne ⟨g i u, ?_⟩).elim⟩
    exact mem_iUnion.mpr ⟨i, u, hu, rfl⟩

set_option maxHeartbeats 600000 in
-- The level sets are transported between the triple coordinates and the domain subtype.
/-- Proposition 11.5.3 of [facchinei2003finite]. An affine trajectory
started in the zero fiber remains feasible. The one-sided condition
bounds all iterates, and the two-sided condition forces the
complementary products to converge to zero. -/
theorem proposition_11_5_3 [Nonempty ι]
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) (hP : IsMixedPZero A B C)
    {ζ γ : ℝ} {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hAlg : algorithm_11_5_1 (affineField q A B C) ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal))
    (hzero : affineField q A B C (mixedIPCoordinates (x 0)) = 0) :
    let p := mixedIPCoordinates ∘ x
    ((∀ w : P, affineLinearPart A B C w = 0 → 0 ≤ ⟪w.1, w.2.1⟫) →
      Function.Injective C → IsBounded (range p)) ∧
    ((∀ δ η : ℝ, 0 < δ → 0 < η → IsBounded {w ∈ interior D |
        affineField q A B C w = 0 ∧ ∀ j, δ ≤ w.1 j * w.2.1 j ∧ w.1 j * w.2.1 j ≤ η}) →
      Tendsto (fun k => coordProduct (p k).1 (p k).2.1) atTop (𝓝 0)) := by
  let e : E ≃L[ℝ] P := mixedIPCoordinates
  let p := e ∘ x
  let H := affineField q A B C
  let G := mixedIPMap H
  let F := {u : E | u.snd = 0}
  let : FiniteDimensional ℝ E := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hH : ContDiff ℝ 1 H := contDiff_const.add
    (affineLinearPart A B C).toContinuousLinearMap.contDiff
  have hhyp := mixedIP_hasPotentialReductionHypotheses hAlg.1 hH.continuous.continuousOn
    hH.contDiffOn (fun w _ => isMixedPZero_fderiv_affineField q A B C hP w)
  obtain ⟨hbo, _, hconv⟩ := theorem_11_3_4 hhyp hAlg.2 hσ
  have hz := algorithm_11_5_1_affineField_eq_zero q A B C hAlg hzero
  have hpos (k : ℕ) : p k ∈ interior D := (hAlg.2.2 k).1
  constructor
  · intro hmon hC
    obtain ⟨M, hM⟩ := hbo.exists_norm_le
    apply (proposition_11_5_3_a_oneSided q A B C hmon hC (hpos 0) hzero M).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨interior_subset (hpos k), hz k, fun j => ?_⟩
    exact (le_abs_self _).trans ((PiLp.norm_apply_le (G (x k)).fst j).trans
      ((WithLp.norm_fst_le _ (G (x k))).trans (hM _ (mem_range_self k))))
  · intro hlevels
    have hF : IsClosed F := isClosed_eq (WithLp.continuous_snd 2 V W) continuous_const
    have hGF : range (G ∘ x) ⊆ F := by
      rintro _ ⟨k, rfl⟩
      exact hz k
    have hproper : IsProperOver (Set.domRestrict X G) (F ∩ interior S) := by
      intro K hsub hK
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      have hclosed : IsClosed (X : Set E) := isClosed_domain.preimage e.continuous
      have hprecl := hclosed.isClosedMap_subtype_val _
        (hK.isClosed.preimage hhyp.continuousOn_map.domRestrict)
      refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hprecl, ?_⟩
      obtain ⟨δ, hδ, hlow⟩ := compact_positive_coordinates (fun i (u : E) => u.fst i)
        (fun i => (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp
          (WithLp.continuous_fst 2 V W)) hK
        (fun _ hu => mem_interior_orthantLogTarget_iff.mp (hsub hu).2)
      obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
      let η := max 1 M
      have hη : 0 < η := zero_lt_one.trans_le (le_max_left _ _)
      apply (e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (hlevels δ η hδ hη)).subset
      rintro _ ⟨y, hy, rfl⟩
      have hyK : G y.1 ∈ K := hy
      have hi := hsub hyK
      have hyP := hhyp.preimage_interior_target y.1 y.2 hi.2
      refine ⟨e y.1, ⟨hyP, hi.1, fun j => ⟨hlow _ hyK j, ?_⟩⟩, e.symm_apply_apply _⟩
      exact (le_abs_self _).trans ((PiLp.norm_apply_le (G y.1).fst j).trans
        ((WithLp.norm_fst_le _ (G y.1)).trans ((hM _ hyK).trans (le_max_right _ _))))
    have hl := (hconv F hF hGF).1 hproper
    exact ((WithLp.continuous_fst 2 V W).tendsto (0 : E)).comp hl

end FacchineiPang.Chapter11
