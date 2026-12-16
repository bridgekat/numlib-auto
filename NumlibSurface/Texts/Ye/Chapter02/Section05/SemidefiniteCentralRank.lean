/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralProgress

/-!
# Ye, Section 2.5: Maximal rank at zero-parameter SDP cluster points

The trace pairing with any optimal pair bounds an inverse-scaled optimal
matrix by the dimension, hence bounds each optimal matrix in the
Loewner order by the corresponding scaled central matrix.
This is §2.5 of [ye1997interior].
-/

open Matrix Set Filter Topology Unitary
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem posSemidef_le_smul_one_of_trace_le {B : Matrix n n ℝ}
    (hB : B.PosSemidef) {C : ℝ} (htrace : B.trace ≤ C) : B ≤ C • 1 := by
  let U := hB.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ U
  let eigen := hB.isHermitian.eigenvalues
  have hspec : B = e (diagonal eigen) := by
    simpa only [e, U, eigen, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hB.isHermitian.spectral_theorem
  have hts : B.trace = ∑ i, eigen i := by
    simpa only [eigen, RCLike.ofReal_real_eq_id, id_eq] using
      hB.isHermitian.trace_eq_sum_eigenvalues
  have heigen (i : n) : 0 ≤ eigen i := hB.eigenvalues_nonneg i
  have hle (i : n) : eigen i ≤ C :=
    (Finset.single_le_sum (fun j _ ↦ heigen j) (Finset.mem_univ i)).trans (hts ▸ htrace)
  have hdiag : diagonal (fun i ↦ C - eigen i) = C • 1 - diagonal eigen := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have he : C • 1 - B = e (diagonal fun i ↦ C - eigen i) := by
    rw [hdiag, map_sub, map_smul, map_one, ← hspec]
  apply Matrix.le_iff.mpr
  rw [he]
  have h₀ := Matrix.PosSemidef.diagonal (fun i ↦ sub_nonneg.mpr (hle i))
  have hpos := h₀.conjTranspose_mul_mul_same ((U : Matrix n n ℝ)ᴴ)
  simpa only [e, conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]
    using hpos

private theorem posSemidef_le_smul_of_trace_mul_inv_le {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosSemidef) {C : ℝ} (htrace : (X⁻¹ * Y).trace ≤ C) :
    Y ≤ C • X := by
  let R := CFC.sqrt X
  let B := R⁻¹ * Y * R⁻¹
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hRdet := (Matrix.isUnit_iff_isUnit_det _).mp hRu
  have hR₁ : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRdet
  have hR₂' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRdet
  have hB : B.PosSemidef := by
    simpa only [B, hR.inv.eq] using hY.conjTranspose_mul_mul_same R⁻¹
  have htraceB : B.trace = (X⁻¹ * Y).trace := by
    change (R⁻¹ * Y * R⁻¹).trace = _
    rw [trace_mul_cycle, ← Matrix.mul_inv_rev, hR₂]
  have hdiff := Matrix.le_iff.mp (posSemidef_le_smul_one_of_trace_le hB (htraceB ▸ htrace))
  have hcong := hdiff.conjTranspose_mul_mul_same R
  rw [hR.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hR₂] at hcong
  have hcancel : R * B * R = Y := by
    dsimp only [B]
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R R⁻¹, hR₁, Matrix.one_mul,
      Matrix.mul_assoc, hR₂', Matrix.mul_one]
  rw [hcancel] at hcong
  exact Matrix.le_iff.mpr hcong

/-- Every feasible zero-gap pair is dominated, in the Loewner order, by
the corresponding central pair multiplied by the matrix dimension. -/
theorem pspCentralPoint_dominates_zeroGapPair {P : SemidefiniteProgram m n} {μ : ℝ}
    {X Y : Matrix n n ℝ} {ys zs : (m → ℝ) × Matrix n n ℝ}
    (hc : IsPSPCentralPoint P μ X ys)
    (hY : Y ∈ P.primalFeasible) (hzs : zs ∈ P.dualFeasible)
    (hgap : (Y * zs.2).trace = 0) :
    Y ≤ (Fintype.card n : ℝ) • X ∧ zs.2 ≤ (Fintype.card n : ℝ) • ys.2 := by
  have hX : X ∈ P.primalFeasible := ⟨hc.1.1.posSemidef, hc.1.2⟩
  have hys : ys ∈ P.dualFeasible := ⟨hc.2.1.1.posSemidef, hc.2.1.2⟩
  have hcross := semidefinite_cross_trace hX hY hys hzs
  simp only [matrixInner, hzs.1.1.isSymm.eq, hys.1.1.isSymm.eq] at hcross
  rw [trace_mul_comm ys.2 X, trace_mul_comm zs.2 Y, hgap, hc.trace_gap, add_zero] at hcross
  have hnn₁ := hzs.1.trace_mul_nonneg hX.1
  have hnn₂ := hys.1.trace_mul_nonneg hY.1
  have hbound₁ : (ys.2 * Y).trace ≤ Fintype.card n * μ := by linarith only [hcross, hnn₁]
  have hbound₂ : (zs.2 * X).trace ≤ Fintype.card n * μ := by linarith only [hcross, hnn₂]
  have hS : ys.2 = μ • X⁻¹ := by
    rw [hc.inv_pair.1, smul_smul, mul_inv_cancel₀ hc.2.2.1.ne', one_smul]
  have hX' : X = μ • ys.2⁻¹ := by
    rw [hc.inv_pair.2, smul_smul, mul_inv_cancel₀ hc.2.2.1.ne', one_smul]
  rw [hS, Matrix.smul_mul, trace_smul, smul_eq_mul] at hbound₁
  rw [hX', Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm] at hbound₂
  refine ⟨posSemidef_le_smul_of_trace_mul_inv_le hc.1.1 hY.1 ?_,
    posSemidef_le_smul_of_trace_mul_inv_le hc.2.1.1 hzs.1 ?_⟩
  · exact le_of_mul_le_mul_left (hbound₁.trans_eq (mul_comm _ _)) hc.2.2.1
  · exact le_of_mul_le_mul_left (hbound₂.trans_eq (mul_comm _ _)) hc.2.2.1

omit [DecidableEq n] in
private theorem rank_le_of_posSemidef_le_smul {X Y : Matrix n n ℝ}
    (hY : Y.PosSemidef) {C : ℝ} (hdom : Y ≤ C • X) :
    Y.rank ≤ X.rank := by
  classical
  have hR₂ : CFC.sqrt Y * CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hR : (CFC.sqrt Y).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hker : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
    intro v hv
    change X *ᵥ v = 0 at hv
    have hq := (Matrix.le_iff.mp hdom).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, hv, smul_zero, dotProduct_zero,
      zero_sub, neg_nonneg] at hq
    have hqn := hY.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hqn
    have he : v ⬝ᵥ (Y *ᵥ v) = 0 := le_antisymm hq hqn
    rw [← hR₂, ← mulVec_mulVec, ← dotProduct_transpose_mulVec (CFC.sqrt Y)
      (CFC.sqrt Y *ᵥ v) v, hR.isSymm.eq, dotProduct_self_eq_zero] at he
    change Y *ᵥ v = 0
    rw [← hR₂, ← mulVec_mulVec, he, mulVec_zero]
  have hx := X.mulVecLin.finrank_range_add_finrank_ker
  have hy := Y.mulVecLin.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_mono hker
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  omega

/-- **Corollary 2.20(iii)** of [ye1997interior], cluster point properties.
A zero-parameter cluster point of the semidefinite central triples is
optimal, and both its primal matrix and dual slack have maximal rank. -/
theorem pspCentralPath_cluster_optimal_maximalRank {P : SemidefiniteProgram m n}
    {p : ℝ → Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (hp : ∀ μ > 0, IsPSPCentralPoint P μ (p μ).1 (p μ).2)
    {a : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    a.1 ∈ P.primalOptimal ∧ a.2 ∈ P.dualOptimal ∧
      (∀ Y ∈ P.primalOptimal, Y.rank ≤ a.1.rank) ∧
      ∀ zs ∈ P.dualOptimal, zs.2.rank ≤ a.2.2.rank := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hmp : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  have hc : ∀ᶠ μ : ℝ in (U : Filter ℝ), IsPSPCentralPoint P μ (p μ).1 (p μ).2 :=
    hU (hmp.mono hp)
  have hμlim : Tendsto (fun μ : ℝ ↦ μ) (U : Filter ℝ) (𝓝 0) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hlimX : Tendsto (fun μ ↦ (p μ).1) (U : Filter ℝ) (𝓝 a.1) :=
    continuousAt_fst.tendsto.comp hlim
  have hlimys : Tendsto (fun μ ↦ (p μ).2) (U : Filter ℝ) (𝓝 a.2) :=
    continuousAt_snd.tendsto.comp hlim
  have hlimS : Tendsto (fun μ ↦ (p μ).2.2) (U : Filter ℝ) (𝓝 a.2.2) :=
    continuousAt_snd.tendsto.comp hlimys
  have hX : a.1 ∈ P.primalFeasible := (pspPrimalFeasible_closed P).mem_of_tendsto hlimX
    (hc.mono fun _ h ↦ ⟨h.1.1.posSemidef, h.1.2⟩)
  have hys : a.2 ∈ P.dualFeasible := (pspDualFeasible_closed P).mem_of_tendsto hlimys
    (hc.mono fun _ h ↦ ⟨h.2.1.1.posSemidef, h.2.1.2⟩)
  have hgapcont : Continuous (fun b : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) ↦
      (b.1 * b.2.2).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop
  have hzero : (a.1 * a.2.2).trace = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hgapcont.continuousAt.tendsto.comp hlim)
    (by simpa only [mul_zero] using hμlim.const_mul (Fintype.card n : ℝ))
    (hc.mono fun _ h ↦ h.trace_gap)
  have heq : P.primalObjective a.1 = P.dualObjective a.2 := by
    rw [← sub_eq_zero, SemidefiniteProgram.dualityGap_eq_matrixInner hX hys, matrixInner,
      hys.1.1.isSymm.eq, trace_mul_comm, hzero]
  have hpopt : a.1 ∈ P.primalOptimal :=
    ⟨hX, isMinOn_iff.mpr fun Y hY ↦ heq ▸ sdp_weak_duality_theorem_1_18 hY hys⟩
  have hdopt : a.2 ∈ P.dualOptimal :=
    ⟨hys, isMaxOn_iff.mpr fun zs hzs ↦ heq ▸ sdp_weak_duality_theorem_1_18 hX hzs⟩
  refine ⟨hpopt, hdopt, ?_, ?_⟩
  · intro Y hY
    have hYY := le_antisymm (isMinOn_iff.mp hY.2 a.1 hX) (isMinOn_iff.mp hpopt.2 Y hY.1)
    have heY : (Y * a.2.2).trace = 0 := by
      rw [trace_mul_comm, ← hys.1.1.isSymm.eq, ← matrixInner,
        ← SemidefiniteProgram.dualityGap_eq_matrixInner hY.1 hys, hYY, heq, sub_self]
    apply rank_le_of_posSemidef_le_smul hY.1.1 (C := Fintype.card n)
    apply Matrix.le_iff.mpr
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      ((hlimX.const_smul (Fintype.card n : ℝ)).sub tendsto_const_nhds)
      (hc.mono fun _ h ↦
        Matrix.le_iff.mp (pspCentralPoint_dominates_zeroGapPair h hY.1 hys heY).1)
  · intro zs hzs
    have hYY := le_antisymm (isMaxOn_iff.mp hdopt.2 zs hzs.1) (isMaxOn_iff.mp hzs.2 a.2 hys)
    have heY : (a.1 * zs.2).trace = 0 := by
      rw [trace_mul_comm, ← hzs.1.1.1.isSymm.eq, ← matrixInner,
        ← SemidefiniteProgram.dualityGap_eq_matrixInner hX hzs.1, hYY, heq, sub_self]
    apply rank_le_of_posSemidef_le_smul hzs.1.1 (C := Fintype.card n)
    apply Matrix.le_iff.mpr
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      ((hlimS.const_smul (Fintype.card n : ℝ)).sub tendsto_const_nhds)
      (hc.mono fun _ h ↦
        Matrix.le_iff.mp (pspCentralPoint_dominates_zeroGapPair h hX hzs.1 heY).2)

/-- **Corollary 2.20(iii)** of [ye1997interior], cluster existence.
A family of central points has an optimal maximal-rank cluster point as
the parameter tends to zero. -/
theorem pspCentralPath_exists_optimal_rank_cluster [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A)
    {p : ℝ → Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (hp : ∀ μ > 0, IsPSPCentralPoint P μ (p μ).1 (p μ).2) :
    ∃ a, MapClusterPt a (𝓝[>] (0 : ℝ)) p ∧ a.1 ∈ P.primalOptimal ∧ a.2 ∈ P.dualOptimal ∧
      (∀ Y ∈ P.primalOptimal, Y.rank ≤ a.1.rank) ∧
      ∀ zs ∈ P.dualOptimal, zs.2.rank ≤ a.2.2.rank := by
  let S : Set (Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)) :=
    {a | ∃ μ ≤ (1 : ℝ), IsPSPCentralPoint P μ a.1 a.2}
  have hp₁ : IsPSPCentralPoint P 1 (p 1).1 (p 1).2 := hp 1 zero_lt_one
  have hb : Bornology.IsBounded S := by
    refine (isBounded_pspGapSublevel hA ⟨(p 1).1, hp₁.1⟩ ⟨(p 1).2, hp₁.2.1⟩
      (Fintype.card n : ℝ)).subset ?_
    rintro a ⟨μ, hμ, hcent⟩
    refine ⟨⟨hcent.1.1.posSemidef, hcent.1.2⟩, ⟨hcent.2.1.1.posSemidef, hcent.2.1.2⟩, ?_⟩
    rw [hcent.trace_gap]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (Fintype.card n))
  have hmap : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), p μ ∈ closure S := by
    have hμ₀ : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
    have hμ₁ : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), μ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hμ₀, hμ₁] with μ hμ₀ hμ₁
    exact subset_closure ⟨μ, hμ₁.le, hp μ hμ₀⟩
  obtain ⟨a, _, ha⟩ := hb.isCompact_closure.exists_mapClusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hmap))
  exact ⟨a, ha, pspCentralPath_cluster_optimal_maximalRank hp ha⟩

end Ye
