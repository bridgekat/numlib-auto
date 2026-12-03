/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral

/-!
# Bouligand differentiability of piecewise affine maps

For each direction, a single closed convex cell of the polyhedral subdivision
contains a sufficiently short initial segment of the ray. The affine piece on
that cell determines the right directional derivative.
-/

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every piecewise affine map is Bouligand differentiable. -/
theorem IsPiecewiseAffine.bouligandDifferentiableAt {f : E → F}
    (hf : IsPiecewiseAffine f) (x : E) : BouligandDifferentiableAt f x := by
  classical
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith
  obtain ⟨P, S, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hd (d : E) : ∃ v : F, HasRightLineDerivAt f v x d := by
    let g : ℝ → E := fun t => x + t • d
    have hg : Continuous g := by fun_prop
    have hg₀ : g 0 = x := by simp [g]
    have ht : Tendsto g (𝓝[>] 0) (𝓝 x) :=
      hg₀ ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcov : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ C ∈ P, g t ∈ C :=
      (Eventually.of_forall fun t => hP.1 (g t)).frequently
    obtain ⟨C, hC, hoften⟩ := P.frequently_exists.mp hcov
    have hpoly := (hP.2.1 C hC).1
    have hx : x ∈ C := hpoly.isClosed.mem_of_frequently_of_tendsto hoften ht
    obtain ⟨r, hrc, hr⟩ :=
      (hoften.and_eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨a, _, ha⟩ := hpiece C hC
    refine ⟨a.toAffineMap.linear d, hasRightLineDerivAt_iff_tendsto.mpr ?_⟩
    refine (tendsto_const_nhds (x := a.toAffineMap.linear d)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t htr
    have htr' : 0 < t ∧ t < r := htr
    have hseg : g t ∈ C := by
      have hrpos : 0 < r := hr
      have hα : 0 ≤ t / r := div_nonneg htr'.1.le hrpos.le
      have hβ : 0 ≤ 1 - t / r := sub_nonneg.mpr ((div_le_one hrpos).2 htr'.2.le)
      have he : (1 - t / r) • x + (t / r) • g r = g t := by
        dsimp [g]
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul, div_mul_cancel₀ _ hrpos.ne',
          sub_add_cancel, one_smul]
      rw [← he]
      exact hpoly.convex hx hrc hβ hα (sub_add_cancel _ _)
    have hea (z : E) : a z = a.toAffineMap.linear z + a 0 := congrFun a.decomp z
    change a.toAffineMap.linear d = t⁻¹ • (f (g t) - f x)
    rw [ha hseg, ha hx, hea (g t), hea x]
    dsimp [g]
    rw [map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ htr'.1.ne', one_smul]
  choose D hD using hd
  exact ⟨D, ⟨L, univ, univ_mem, hL.lipschitzOnWith⟩, hD⟩
