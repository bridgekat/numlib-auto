/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Local approximation of kernels of continuous linear maps of constant rank
-/

open Filter Set Topology

namespace ContinuousLinearMap

variable {α U V : Type*} [TopologicalSpace α] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] {x : α}
  {T : α → U →L[ℝ] V}

/-- If a continuous family of linear maps has locally constant rank, every
vector in the base kernel is approximated by vectors in the neighboring kernels. -/
theorem eventually_exists_ker_mem_norm_sub_lt_of_finrank_range
    (hT : ContinuousAt T x)
    (hr : ∀ᶠ y in 𝓝 x, Module.finrank ℝ (T y).toLinearMap.range =
      Module.finrank ℝ (T x).toLinearMap.range)
    {z : U} (hz : T x z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ w : U, T y w = 0 ∧ ‖w - z‖ < ε := by
  let K := (T x).toLinearMap.ker
  obtain ⟨Q, hc⟩ := K.exists_isCompl
  let A (y : α) : Q →L[ℝ] V := (T y).comp Q.subtypeL
  have hA : ContinuousAt A x := hT.clm_comp continuousAt_const
  have hAi : Function.Injective (A x) := by
    intro a b hab
    apply Subtype.val_injective
    apply sub_eq_zero.mp
    exact (Submodule.disjoint_def.mp hc.disjoint) (a.val - b.val)
      (by change T x (a.val - b.val) = 0; rw [map_sub, sub_eq_zero]; exact hab)
      (Q.sub_mem a.2 b.2)
  have hRsub (y : α) : (A y).toLinearMap.range ≤ (T y).toLinearMap.range :=
    (T y).toLinearMap.range_domRestrict_le_range Q
  have hR : (A x).toLinearMap.range = (T x).toLinearMap.range := by
    change ((T x).toLinearMap.domRestrict Q).range = _
    rw [LinearMap.range_domRestrict, Submodule.map_eq_range_iff]
    exact hc.symm.codisjoint
  have hi : ∀ᶠ y in 𝓝 x, Function.Injective (A y) :=
    hA.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hAi)
  obtain ⟨C, hC, hAnti⟩ := (A x).injective_iff_antilipschitz.mp hAi
  have hC' : 0 < (C : ℝ) := hC
  have hsmall : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ < (2 * (C : ℝ))⁻¹ :=
    (hA.sub continuousAt_const).norm.tendsto.eventually_lt_const (by
      change ‖A x - A x‖ < _
      rw [sub_self, norm_zero]
      positivity)
  have hzsmall : ∀ᶠ y in 𝓝 x, ‖T y z‖ < ε / (2 * (C : ℝ)) :=
    (hT.clm_apply continuousAt_const).norm.tendsto.eventually_lt_const (by
      simp [hz, div_pos hε (by positivity : 0 < 2 * (C : ℝ))])
  filter_upwards [hr, hi, hsmall, hzsmall] with y hyr hyi hy hzy
  have he : (A y).toLinearMap.range = (T y).toLinearMap.range := by
    let : FiniteDimensional ℝ (T y).toLinearMap.range :=
      LinearMap.finiteDimensional_range (T y).toLinearMap
    apply Submodule.eq_of_le_of_finrank_eq (hRsub y)
    rw [LinearMap.finrank_range_of_inj (f := (A y).toLinearMap) hyi, hyr, ← hR,
      LinearMap.finrank_range_of_inj (f := (A x).toLinearMap) hAi]
  obtain ⟨q, hq⟩ : T y z ∈ (A y).toLinearMap.range := he ▸ ⟨z, rfl⟩
  refine ⟨z - q.val, ?_, ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact hq.symm
  · have hb := (A x).bound_of_antilipschitz hAnti q
    have hn := (A y - A x).le_opNorm q
    rw [sub_apply, show A y q = T y z from hq] at hn
    have ht : ‖A x q‖ ≤ ‖T y z‖ + ‖T y z - A x q‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (T y z) (T y z - A x q)
    have hm : (C : ℝ) * ‖A y - A x‖ ≤ 1 / 2 := by
      calc
        _ ≤ (C : ℝ) * (2 * (C : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hy.le hC'.le
        _ = 1 / 2 := by field_simp
    have hb₁ := mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl hn)) hC'.le
    have hb₂ := mul_le_mul_of_nonneg_right hm (norm_nonneg q)
    have hqbound : ‖q‖ ≤ 2 * (C : ℝ) * ‖T y z‖ := by
      nlinarith only [hb, hb₁, hb₂]
    rw [sub_sub_cancel_left, norm_neg]
    have hlt := (lt_div_iff₀ (show 0 < 2 * (C : ℝ) by positivity)).mp hzy
    exact hqbound.trans_lt (by simpa only [mul_comm ‖T y z‖] using hlt)

end ContinuousLinearMap
