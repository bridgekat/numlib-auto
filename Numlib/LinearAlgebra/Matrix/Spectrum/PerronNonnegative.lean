/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Spectrum.PerronFrobenius
import Mathlib.Topology.Instances.Matrix

/-!
# The real Perron root for nonnegative matrices
-/

open Filter Set
open scoped ENNReal Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

set_option maxHeartbeats 1300000 in
-- Add a positive matrix, then take a limit of its real Perron roots.
/-- Even for a reducible entrywise nonnegative matrix, its complex spectral
radius is a real eigenvalue. -/
theorem EntrywiseNonneg.complexSpectralRadius_mem_spectrum {A : Matrix n n ℝ}
    (hA : A.EntrywiseNonneg) : A.complexSpectralRadius.toReal ∈ spectrum ℝ A := by
  let J : Matrix n n ℝ := of fun _ _ => 1
  let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let B (j : ℕ) := A + d j • J
  have hd (j : ℕ) : 0 < d j := by dsimp only [d]; positivity
  have hd1 (j : ℕ) : d j ≤ 1 := by
    dsimp only [d]
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hBapply (j : ℕ) (i k : n) : B j i k = A i k + d j := by simp [B, J]
  have hBpos (j : ℕ) (i k : n) : 0 < B j i k := by
    rw [hBapply]
    exact add_pos_of_nonneg_of_pos (hA i k) (hd j)
  have hBnn (j : ℕ) : (B j).EntrywiseNonneg := fun i k => (hBpos j i k).le
  have hB (j : ℕ) : (B j).IsIrreducible := (isIrreducible_iff_exists_pow_pos (hBnn j)).2
    fun i k => ⟨1, zero_lt_one, by simpa only [pow_one] using hBpos j i k⟩
  let r (j : ℕ) := (B j).complexSpectralRadius.toReal
  have hr (j : ℕ) : r j ∈ spectrum ℝ (B j) := by
    obtain ⟨v, hv, hvec⟩ := (hB j).exists_pos_hasEigenvector_complexSpectralRadius
    have hne : v ≠ 0 := by
      intro h0
      obtain ⟨i⟩ := ‹Nonempty n›
      simpa [h0] using hv i
    rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_genEigenspace_one.2 hvec, hne⟩)
  let L := A.complexSpectralRadius.toReal
  let U := (A + J).complexSpectralRadius.toReal
  have hl (j : ℕ) : L ≤ r j := ENNReal.toReal_mono (complexSpectralRadius_ne_top _)
    (complexSpectralRadius_le_of_entrywiseLE hA (fun i k => by
      rw [hBapply]
      exact le_add_of_nonneg_right (hd j).le))
  have hu (j : ℕ) : r j ≤ U := ENNReal.toReal_mono (complexSpectralRadius_ne_top _)
    (complexSpectralRadius_le_of_entrywiseLE (hBnn j) (fun i k => by
      simp only [hBapply, Matrix.add_apply, J, of_apply]
      exact add_le_add (le_refl _) (hd1 j)))
  obtain ⟨z, hz, ψ, hψ, hzt⟩ := isCompact_Icc.tendsto_subseq (fun j => ⟨hl j, hu j⟩)
  have hBt : Tendsto B atTop (𝓝 A) := by
    have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := A)).add (hdt.smul tendsto_const_nhds)
  have hcl : IsClosed {p : ℝ × Matrix n n ℝ | p.1 ∈ spectrum ℝ p.2} := by
    let F (p : ℝ × Matrix n n ℝ) := (p.1 • (1 : Matrix n n ℝ) - p.2).det
    have hf : Continuous F :=
      ((continuous_fst.smul continuous_const).sub continuous_snd).matrix_det
    have hd0 : {p : ℝ × Matrix n n ℝ | p.1 ∈ spectrum ℝ p.2} = F ⁻¹' {0} := by
      ext p
      simp [F, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det]
    rw [hd0]
    exact isClosed_singleton.preimage hf
  have hzS : z ∈ spectrum ℝ A := hcl.mem_of_tendsto
    (hzt.prodMk_nhds (hBt.comp hψ.tendsto_atTop)) (Eventually.of_forall fun j => hr (ψ j))
  have hC := (ofReal_mem_spectrum_complexify_iff A z).2 hzS
  have hb := ENNReal.toReal_mono (complexSpectralRadius_ne_top A)
    (nnnorm_le_complexSpectralRadius hC)
  have hzl : 0 ≤ z := ENNReal.toReal_nonneg.trans hz.1
  have hupper : z ≤ L := by
    simpa only [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hzl] using hb
  have he : z = L := le_antisymm hupper hz.1
  rwa [he] at hzS

end Matrix
