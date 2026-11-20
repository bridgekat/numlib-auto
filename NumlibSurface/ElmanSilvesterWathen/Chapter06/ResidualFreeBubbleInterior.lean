/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section03

/-! # Strict positivity of continuous residual-free bubbles -/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

local notation "V[" d "]" => FlowSpace (d + 1)

private theorem continuous_classicalLaplacian {n : ℕ} {φ : FlowSpace n → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_eval_const _).comp hφ.continuous_iteratedFDeriv'

set_option maxHeartbeats 6000000 in
-- The bump comparison uses the H² Green identity and the H¹₀ order interval argument.
/-- The unit-load residual-free bubble is positive at every interior
point of any continuous representative. A smooth bump at that point
is scaled to have source at most one and compared in the weak form. -/
theorem residualFreeUnitBubble_strictInterior {d : ℕ} {T : Opens V[d]}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    {W : V[d] → V[d]} (hW₀ : ContinuousOn W (closure (T : Set V[d])))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set V[d]))
    (hdiv : EuclideanSpace.div W =ᵐ[(volume.restrict (T : Set V[d]))] 0) {ε : ℝ} (hε : 0 < ε)
    (b : SobolevEuclideanZero (d + 1) 1 2 T)
    (hb : letI := B.isFiniteMeasure_volume_restrict
      ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
        convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
          Elliptic.load T (Lp.const 2 (volume.restrict (T : Set V[d])) (1 : ℝ)) v)
    {g : V[d] → ℝ} (hg : ContinuousOn g (T : Set V[d])) (hg' : fn (b : SobolevEuclidean (d + 1) 1 2 T) =ᵐ[(volume.restrict (T : Set V[d]))] g)
    {x : V[d]} (hx : x ∈ T) : 0 < g x := by
  let := B.isFiniteMeasure_volume_restrict
  let a := convectionDiffusionForm T ε (closureWindLp B hW₀)
  let one := Lp.const 2 (volume.restrict (T : Set V[d])) (1 : ℝ)
  have hsing : ({x} : Set V[d]) ⊆ T := singleton_subset_iff.mpr hx
  obtain ⟨φ, hφ, hφone, hφc, hφT⟩ :=
    isCompact_singleton.exists_contDiff_eqOn_one_hasCompactSupport T.isOpen hsing
  let test : 𝓓(T, ℝ) := ⟨φ, hφ, hφc, hφT⟩
  obtain ⟨u₂, _, hu₂⟩ := TestFunction.exists_mem_sobolevMultiIndex_testFunctions
    (b := (basisFun (Fin (d + 1)) ℝ).toBasis) (k := 2) (p := 2) (μ := volume) test
  let u : SobolevEuclidean (d + 1) 1 2 T := toLowerOrderL ℝ (basisFun (Fin (d + 1)) ℝ).toBasis 2 T volume
    (by decide : (1 : ℕ) ≤ 2) u₂
  have hu : fn u =ᵐ[(volume.restrict (T : Set V[d]))] φ := hu₂
  let u₀ : SobolevEuclideanZero (d + 1) 1 2 T :=
    ⟨u, SobolevMultiIndexZero.testFunctions_le ⟨test, hu⟩⟩
  let r := ε • (-sobolevLaplacianL T u₂) + windDerivative T (closureWindLp B hW₀) u
  have hweak (v : SobolevEuclideanZero (d + 1) 1 2 T) :
      a u v = Elliptic.load T r v := by
    have hv := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top v.property
    have hG := Chapter01.greenPoisson_h2 F u₂ (v : SobolevEuclidean (d + 1) 1 2 T)
    rw [Chapter01.poissonWeakLoad_apply, hv, inner_zero_right, add_zero] at hG
    change Elliptic.dirichletForm T u (v : SobolevEuclidean (d + 1) 1 2 T) = _ at hG
    dsimp only [a, r]
    rw [convectionDiffusionForm_apply, hG, convectionForm_apply_inner, Elliptic.load_apply_inner,
      Elliptic.load_apply_inner, inner_add_left, real_inner_smul_left, ← fnL_eq_weakDeriv_zero]
  let rClass (y : V[d]) := -ε * Δ φ y + classicalConvection W φ y
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ₁ : ContDiffOn ℝ 1 φ (T : Set V[d]) := (hφ₂.of_le (by norm_num)).contDiffOn
  have hwind := coeFn_windDerivative_of_classical (closureWindLp B hW₀) u hφ₁ hu
  have hr : (r : V[d] → ℝ) =ᵐ[(volume.restrict (T : Set V[d]))] rClass := by
    filter_upwards [Lp.coeFn_add (ε • (-sobolevLaplacianL T u₂))
      (windDerivative T (closureWindLp B hW₀) u), Lp.coeFn_smul ε (-sobolevLaplacianL T u₂),
      Lp.coeFn_neg (sobolevLaplacianL T u₂), Chapter01.poissonLaplacian_ae_eq hφ₂.contDiffOn hu₂,
      hwind, coeFn_closureWindLp B hW₀] with y hadd hsmul hneg hl hw hWx
    unfold r rClass
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hneg, Pi.neg_apply, hl, hw]
    simp only [classicalConvection, hWx, smul_eq_mul, neg_mul, mul_neg]
  have hgrad : Continuous (gradient φ) := by
    exact (InnerProductSpace.toDual ℝ V[d]).symm.continuous.comp
      (hφ₂.continuous_fderiv (by norm_num))
  have hrc : ContinuousOn rClass (closure (T : Set V[d])) :=
    ((continuous_classicalLaplacian hφ₂).const_mul (-ε)).continuousOn.add
      (hW₀.inner hgrad.continuousOn)
  obtain ⟨C, hC⟩ := B.isBounded.isCompact_closure.exists_bound_of_continuousOn hrc
  let τ : ℝ := (max 1 C)⁻¹
  have hτ : 0 < τ := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hsource : ∀ᵐ y ∂(volume.restrict (T : Set V[d])), 0 ≤ (one - τ • r) y := by
    filter_upwards [Lp.coeFn_sub one (τ • r), Lp.coeFn_smul τ r, Lp.coeFn_const 2 (volume.restrict (T : Set V[d])) (1 : ℝ),
      hr, ae_restrict_mem T.isOpen.measurableSet] with y hsub hmul hone hval hy
    rw [hsub, Pi.sub_apply, hmul, Pi.smul_apply, smul_eq_mul, show one y = 1 from hone, hval]
    apply sub_nonneg.mpr
    have hbound : rClass y ≤ max 1 C :=
      (le_abs_self _).trans ((show |rClass y| ≤ C from by
        simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hbound hτ.le).trans_eq
      (inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))))
  let v₀ := b - τ • u₀
  have hvc : ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
      a v₀ v = Elliptic.load T (one - τ • r) v := by
    intro v
    change a ((b : SobolevEuclidean (d + 1) 1 2 T) - τ • u) v = _
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hb, hweak]
    change Elliptic.load T one v - τ * Elliptic.load T r v = _
    simp only [Elliptic.load_apply_inner, inner_sub_left, real_inner_smul_left]
  have hv₀ := convectionDiffusion_ae_nonneg_of_nonneg_load F hd hW₀ hW hdiv hε hsource v₀ hvc
  have hcmp : ∀ᵐ y ∂(volume.restrict (T : Set V[d])), τ * φ y ≤ g y := by
    change ∀ᵐ y ∂(volume.restrict (T : Set V[d])), 0 ≤ fn ((b : SobolevEuclidean (d + 1) 1 2 T) - τ • u) y at hv₀
    filter_upwards [hv₀, fn_sub (b : SobolevEuclidean (d + 1) 1 2 T) (τ • u), fn_smul τ u, hg', hu] with y hy hs ht hb' hu'
    change fn ((b : SobolevEuclidean (d + 1) 1 2 T) - τ • u) y = fn (b : SobolevEuclidean (d + 1) 1 2 T) y - fn (τ • u) y at hs
    rw [hs, ht, Pi.smul_apply, smul_eq_mul, show fn (b : SobolevEuclidean (d + 1) 1 2 T) y = g y from hb', show fn u y = φ y from hu'] at hy
    exact sub_nonneg.mp hy
  have hzero : (fun y => max (τ * φ y - g y) 0) =ᵐ[(volume.restrict (T : Set V[d]))] fun _ => 0 :=
    hcmp.mono fun y hy => max_eq_right (sub_nonpos.mpr hy)
  have hce : ContinuousOn (fun y => max (τ * φ y - g y) 0) (T : Set V[d]) :=
    ((hφ.continuous.const_mul τ).continuousOn.sub hg).sup continuousOn_const
  have hm := Measure.eqOn_open_of_ae_eq (μ := volume) hzero T.isOpen hce continuousOn_const hx
  have hxx : φ x = 1 := hφone (mem_singleton x)
  change max (τ * φ x - g x) 0 = 0 at hm
  rw [hxx, mul_one, max_eq_right_iff, sub_nonpos] at hm
  exact hτ.trans_le hm

end
end ElmanSilvesterWathen.Chapter06
