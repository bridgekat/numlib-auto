/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.InnerProductSpace.Projection.Parameter
import Numlib.Analysis.Normed.Module.ConstantRankKernel

/-!
# Set convergence for kernels and orthogonal ranges of constant rank
-/

open Filter InnerProductSpace Metric Set Topology

namespace ContinuousLinearMap

variable {X E F : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : X → E →L[ℝ] F} {x : X}

private theorem bestApprox_submodule_eq_starProjection (S : Submodule ℝ E) (u : E) :
    bestApprox (S : Set E) u = S.starProjection u := by
  let _ := FiniteDimensional.completeSpace ℝ E
  refine (bestApprox_eq_iff ⟨0, S.zero_mem⟩ S.isClosed_of_finiteDimensional S.convex).mpr
    ⟨S.starProjection_apply_mem u, fun v hv => ?_⟩
  exact ((S.mem_orthogonal' _).mp (S.sub_starProjection_mem_orthogonal u)
    _ (S.sub_mem hv (S.starProjection_apply_mem u))).le

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem innerLimit_image (hT : ContinuousAt T x) :
    ((T x).toLinearMap.range : Set F) ⊆
      Multifunction.innerLimit (fun q => ((T q).toLinearMap.range : Set F)) x := by
  rintro _ ⟨u, rfl⟩ ε hε
  filter_upwards [(hT.clm_apply continuousAt_const).tendsto.eventually
    (ball_mem_nhds (T x u) hε)] with q hq
  exact ⟨T q u, ⟨u, rfl⟩, hq⟩

private theorem eventually_finrank_le_of_innerLimit {W : X → Submodule ℝ E}
    (hW : (W x : Set E) ⊆ Multifunction.innerLimit (fun q => (W q : Set E)) x) :
    ∀ᶠ q in 𝓝 x, Module.finrank ℝ (W x) ≤ Module.finrank ℝ (W q) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let b := Module.finBasis ℝ (W x)
  let e (q : X) (i : Fin (Module.finrank ℝ (W x))) := (W q).starProjection (b i : E)
  have ht (i : Fin (Module.finrank ℝ (W x))) :
      Tendsto (fun q => e q i) (𝓝 x) (𝓝 (b i : E)) := by
    apply Metric.nhds_basis_ball.tendsto_right_iff.mpr
    intro ε hε
    filter_upwards [hW (b i).2 ε hε] with q h
    obtain ⟨v, hv, hdist⟩ := h
    have hproj := (isBestApprox_bestApprox_of_isClosed
      (K := (W q : Set E)) ⟨0, (W q).zero_mem⟩ (W q).isClosed_of_finiteDimensional
      (W q).convex (b i : E)).2 v hv
    rw [bestApprox_submodule_eq_starProjection] at hproj
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hproj.trans_lt (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hdist)
  have hb : LinearIndependent ℝ (fun i => (b i : E)) :=
    b.linearIndependent.map' (W x).subtype (Submodule.ker_subtype _)
  filter_upwards [(tendsto_pi_nhds.mpr ht).eventually hb.eventually] with q hq
  have hsub : LinearIndependent ℝ (fun i =>
      (⟨e q i, (W q).starProjection_apply_mem (b i : E)⟩ : W q)) :=
    hq.of_comp (W q).subtype
  simpa only [Fintype.card_fin] using hsub.fintype_card_le_finrank

/-- A continuous finite-dimensional family of linear maps has locally
constant rank precisely when its kernels converge in both set limits. -/
theorem eventually_finrank_range_eq_iff_kernel_setLimits (hT : ContinuousAt T x) :
    let K (q : X) := ((T q).toLinearMap.ker : Set E)
    (∀ᶠ q in 𝓝 x, Module.finrank ℝ (T q).toLinearMap.range =
      Module.finrank ℝ (T x).toLinearMap.range) ↔
      Multifunction.innerLimit K x = K x ∧ Multifunction.outerLimit K x = K x := by
  dsimp only
  let K (q : X) := ((T q).toLinearMap.ker : Set E)
  have hclosed : Multifunction.outerLimit K x = K x :=
    Multifunction.isClosedAt_iff_outerLimit_eq.mp fun u hu v hv z hz => by
      have hApp : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      have ht : Tendsto (fun k => T (u k) (v k)) atTop (𝓝 (T x z)) :=
        (hApp.tendsto (T x, z)).comp ((hT.tendsto.comp hu).prodMk_nhds hz)
      have he : (fun k => T (u k) (v k)) = fun _ => (0 : F) := funext hv
      rw [he] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  constructor
  · intro hr
    refine ⟨Subset.antisymm (Multifunction.innerLimit_subset
      (T x).toLinearMap.ker.isClosed_of_finiteDimensional) ?_, hclosed⟩
    intro z hz ε hε
    filter_upwards [eventually_exists_ker_mem_norm_sub_lt_of_finrank_range hT hr hz hε]
      with q hq
    obtain ⟨w, hw, hd⟩ := hq
    exact ⟨w, hw, by simpa only [mem_ball, dist_eq_norm] using hd⟩
  · intro h
    have hk := eventually_finrank_le_of_innerLimit (W := fun q => (T q).toLinearMap.ker)
      h.1.symm.subset
    have hr := eventually_finrank_le_of_innerLimit (W := fun q => (T q).toLinearMap.range)
      (innerLimit_image hT)
    filter_upwards [hk, hr] with q hq hkq
    have h₀ := (T x).toLinearMap.finrank_range_add_finrank_ker
    have h₁ := (T q).toLinearMap.finrank_range_add_finrank_ker
    omega

private theorem orthogonal_setLimits {W : X → Submodule ℝ E}
    (hw : Multifunction.innerLimit (fun q => (W q : Set E)) x = (W x : Set E) ∧
      Multifunction.outerLimit (fun q => (W q : Set E)) x = (W x : Set E)) :
    Multifunction.innerLimit (fun q => ((W q)ᗮ : Set E)) x = ((W x)ᗮ : Set E) ∧
      Multifunction.outerLimit (fun q => ((W q)ᗮ : Set E)) x = ((W x)ᗮ : Set E) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hP := ((eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits
    (fun q => (W q).isClosed_of_finiteDimensional) (fun q => (W q).convex)
    ⟨0, (W x).zero_mem⟩).mpr hw).2
  refine (eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits
    (fun q => (W q)ᗮ.isClosed_of_finiteDimensional) (fun q => (W q)ᗮ.convex)
    ⟨0, (W x)ᗮ.zero_mem⟩).mp ⟨Eventually.of_forall fun q => ⟨0, (W q)ᗮ.zero_mem⟩, ?_⟩
  intro z
  simp_rw [bestApprox_submodule_eq_starProjection, Submodule.starProjection_orthogonal_val]
  have hh := hP z
  simp_rw [bestApprox_submodule_eq_starProjection] at hh
  exact continuous_snd.continuousAt.sub hh

/-- Locally constant rank is also equivalent to convergence of the column
spaces of the adjoint, the orthogonal complements of the kernels. -/
theorem eventually_finrank_range_eq_iff_adjoint_range_setLimits (hT : ContinuousAt T x) :
    let R (q : X) := ((T q).toLinearMap.adjoint.range : Set E)
    (∀ᶠ q in 𝓝 x, Module.finrank ℝ (T q).toLinearMap.range =
      Module.finrank ℝ (T x).toLinearMap.range) ↔
      Multifunction.innerLimit R x = R x ∧ Multifunction.outerLimit R x = R x := by
  dsimp only
  simp_rw [← LinearMap.orthogonal_ker]
  have hk := eventually_finrank_range_eq_iff_kernel_setLimits hT
  dsimp only at hk
  rw [hk]
  constructor
  · exact orthogonal_setLimits (W := fun q => (T q).toLinearMap.ker)
  · intro h
    have he := orthogonal_setLimits (W := fun q => (T q).toLinearMap.kerᗮ) h
    simpa only [Submodule.orthogonal_orthogonal] using he

end ContinuousLinearMap
