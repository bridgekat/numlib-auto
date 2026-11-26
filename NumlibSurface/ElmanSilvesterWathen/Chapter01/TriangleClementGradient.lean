/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.SmoothSeminorm
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PolynomialInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementCentered

/-! # Gradient stability of the fitted triangular averaging interpolant -/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

private theorem exists_physical_polynomial_rep (K : M.elems) {k : ℕ}
    (u : M.polySpace 2 k) : ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ k ∧
      fn (triangulationRestrictH1 M K (u : H[D])) =ᵐ[volume.restrict (M.Kopens K : Set V)]
        (fun x => eval (fun i => x i) p) := by
  obtain ⟨q, hq, hqrep⟩ := M.isPiecewisePoly_polySpaceRep 2 u K
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let L := (M.linearPart K).symm
  let A := e.toLinearMap.comp (L.toLinearEquiv.toLinearMap.comp e.symm.toLinearMap)
  let b := -e (L (K.val 0))
  let p := bind₁ (Quadrature.affinePoly A b) q
  refine ⟨p, (totalDegree_bind₁_le_of_totalDegree_le_one
    (Quadrature.totalDegree_affinePoly_le A b) q).trans hq, ?_⟩
  have hrep := (fn_restrictL (M.Kopens_le K) (u : H[D])).trans
    (ae_mono (Measure.restrict_mono (M.K_subset K) le_rfl) (M.fn_ae_eq_polySpaceRep 2 u))
  filter_upwards [hrep, ae_restrict_mem (M.isOpen_K K).measurableSet] with x hx hxK
  change fn (triangulationRestrictH1 M K (u : H[D])) x = M.polySpaceRep 2 u x at hx
  rw [hx, hqrep x (M.K_subset_closedK K hxK)]
  have he : e (L (x - K.val 0)) = A (e x) + b := by
    rw [map_sub, map_sub]
    change e (L x) - e (L (K.val 0)) = e (L x) + -e (L (K.val 0))
    rw [sub_eq_add_neg]
  change eval (e (L (x - K.val 0))) q = eval (e x) p
  rw [he]
  exact Quadrature.eval_add_eq_eval_bind₁ A b q (e x)

private theorem centered_polynomial_inverse_as_gradient (K : M.elems)
    (u : H[M.Kopens K]) (p : MvPolynomial (Fin 2) ℝ) (c R : ℝ) (hR : 0 ≤ R)
    (hrep : fn u =ᵐ[volume.restrict (M.Kopens K : Set V)] (fun x => eval (fun i => x i) p))
    (hi : let g := fun x : V => eval (fun i => x i) (p - C c)
      sobolevSeminorm g 1 2 (M.Kopens K) volume ≤
        ENNReal.ofReal R * sobolevSeminorm g 0 2 (M.Kopens K) volume) :
    gradNorm u ≤ R * ‖weakDeriv u 0 - poissonTriangleCellConstant M K c‖ := by
  let f := fun x : V => eval (fun i => x i) p
  let g := fun x : V => eval (fun i => x i) (p - C c)
  let μ := volume.restrict (M.Kopens K : Set V)
  let z := weakDeriv u 0 - poissonTriangleCellConstant M K c
  let : IsFiniteMeasure μ := (M.elemBoundaryData K).isFiniteMeasure_volume_restrict
  have hf : ContDiff ℝ 1 f := by
    have h : ContDiff ℝ 1 (MvPolynomial.evalBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis p) :=
      (MvPolynomial.contDiff_evalBasis _ p).of_le (by simp)
    change ContDiff ℝ 1 (fun x : V => eval (fun i => x i) p)
    exact (funext (MvPolynomial.evalBasis_basisFun p)) ▸ h
  have hfun : g = fun x => f x - c := by
    funext x
    simp [f, g]
  have hg : ContDiff ℝ 1 g := hfun.symm ▸ hf.sub contDiff_const
  have hgrad : sobolevSeminorm g 1 2 (M.Kopens K) volume = ENNReal.ofReal (gradNorm u) := by
    calc
      _ = sobolevSeminorm f 1 2 (M.Kopens K) volume := by
        rw [ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv hg (M.Kopens K),
          ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv hf (M.Kopens K), hfun]
        rw [show fderiv ℝ (fun x => f x - c) = fderiv ℝ f from funext fun _ => fderiv_sub_const c]
      _ = _ := by
        rw [← sobolevSeminorm_congr_ae hrep,
          ← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm u,
          ENNReal.ofReal_toReal (memSobolev_fn u).sobolevSeminorm_ne_top]
  have hz : (z : V → ℝ) =ᵐ[μ] g := by
    have hc : (poissonTriangleCellConstant M K c : V → ℝ) =ᵐ[μ] (fun _ => c) :=
      Lp.coeFn_const _ _ _
    filter_upwards [Lp.coeFn_sub (weakDeriv u 0) (poissonTriangleCellConstant M K c),
      hrep, hc] with x hx hf' hc'
    rw [hx, Pi.sub_apply, show (weakDeriv u 0 : V → ℝ) x = f x from hf', hc', hfun]
  have hz₀ : sobolevSeminorm g 0 2 (M.Kopens K) volume = ENNReal.ofReal ‖z‖ := by
    have hg₀ : ContDiff ℝ 0 g := hg.of_le zero_le_one
    have he : eLpNorm (iteratedFDeriv ℝ 0 g) 2 μ = eLpNorm g 2 μ :=
      eLpNorm_congr_norm_ae (hg₀.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        hg₀.continuous.aestronglyMeasurable (.of_forall fun _ => norm_iteratedFDeriv_zero)
    rw [hg₀.sobolevSeminorm_eq_eLpNorm_iteratedFDeriv, he, ← eLpNorm_congr_ae hz, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  change sobolevSeminorm g 1 2 (M.Kopens K) volume ≤
    ENNReal.ofReal R * sobolevSeminorm g 0 2 (M.Kopens K) volume at hi
  rw [hgrad, hz₀, ← ENNReal.ofReal_mul hR] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR (norm_nonneg _))).mp hi

set_option maxHeartbeats 5600000 in
-- The inverse bound on the cell combines with the actual weighted vertex overlap.
/-- The physical full-trace triangular averaging interpolant is globally
stable in the gradient norm under a common minimum angle. -/
theorem exists_poissonTriangleP1Averaging_gradNorm_le_of_minAngle {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ {D : Opens V} (M : Triangulation D),
      interior (closure (D : Set V)) = (D : Set V) → M.ConnectedVertexStars →
      (∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ u : H[D], M.traceL 2 p₂ u = 0 →
        gradNorm (poissonTriangleP1AveragingInterpolant M u : H[D]) ≤ C * gradNorm u := by
  obtain ⟨I, hI, hinv⟩ := lemma_1_27_triangle 1
  obtain ⟨A, hA, hedge⟩ := exists_poissonTriangle_centeredEdgeBound hθ
  let B := (2 * (4 * Real.pi / Real.sin θ) + 1) * A
  let Q := (I + 1) * (B + 1) / Real.sin θ
  let O := 3 * (4 * Real.pi / Real.sin θ)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hO : 0 < O := by dsimp [O]; positivity
  refine ⟨Q * Real.sqrt O, mul_pos hQ (Real.sqrt_pos.2 hO), ?_⟩
  intro D M hreg hstars hangle u hu
  let f := poissonTriangleP1AveragingInterpolant M u
  have hlocal (K : M.elems) :
      gradNorm (triangulationRestrictH1 M K (f : H[D])) ≤
        Q * Real.sqrt (poissonTriangleVertexPatchEnergy M u K) := by
    let d := poissonTriangleSize (poissonTriangleSimplex M K)
    let σ := Real.sin (poissonTriangleMinAngle (poissonTriangleSimplex M K))
    let r := I / (d * σ)
    let c := poissonTriangleCellMean M K u
    let P := Real.sqrt (poissonTriangleVertexPatchEnergy M u K)
    have hd : 0 < d := poissonTriangleCellSize_pos M K
    have hσ : Real.sin θ ≤ σ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        ((poissonTriangleMinAngle_le_pi_div_three _).trans (by linarith [Real.pi_pos])) (hangle K)
    have hr : 0 ≤ r := div_nonneg hI (mul_pos hd (hsin.trans_le hσ)).le
    have hnode := poissonTriangleP1Averaging_nodalBounds M
      (M.interiorEdgesSubset_of_regularOpen hreg) hreg hstars hθ hθ' hangle hA u hu
      (fun L a => hedge M L (hangle L) a u)
    have hL2 := (poissonTriangleP1Interpolant_centered_bounds M
      (poissonTriangleP1AveragingData M u) K (c := c) (B := (B + 1) * P) (by positivity)
      (fun i => (hnode K i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)))).1
    obtain ⟨p, hp, hpRep⟩ := exists_physical_polynomial_rep M K f
    have hpoly := hinv (poissonTriangleSimplex M K) (p - C c)
      ((MvPolynomial.totalDegree_sub_C_le p c).trans hp)
    rw [poissonTriangleOpen_simplex] at hpoly
    have hgrad := centered_polynomial_inverse_as_gradient M K
      (triangulationRestrictH1 M K (f : H[D])) p c r hr hpRep hpoly
    have hrθ : r ≤ (I + 1) / (d * Real.sin θ) := calc
      _ ≤ I / (d * Real.sin θ) :=
        div_le_div_of_nonneg_left hI (mul_pos hd hsin) (mul_le_mul_of_nonneg_left hσ hd.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (mul_nonneg hd.le hsin.le)
    calc
      _ ≤ r * (d * ((B + 1) * P)) := hgrad.trans (mul_le_mul_of_nonneg_left hL2 hr)
      _ ≤ ((I + 1) / (d * Real.sin θ)) * (d * ((B + 1) * P)) :=
        mul_le_mul_of_nonneg_right hrθ (by positivity)
      _ = Q * P := by dsimp [Q]; field_simp [hd.ne', hsin.ne']
  apply (sq_le_sq₀ (gradNorm_nonneg _) (mul_nonneg
    (mul_nonneg hQ.le (Real.sqrt_nonneg _)) (gradNorm_nonneg _))).mp
  rw [← poissonTriangle_gradNorm_sq_sum M (f : H[D])]
  calc
    _ ≤ ∑ K, Q ^ 2 * poissonTriangleVertexPatchEnergy M u K := by
      refine Finset.sum_le_sum fun K _ => ?_
      simpa only [mul_pow, Real.sq_sqrt (poissonTriangleVertexPatchEnergy_nonneg M u K)] using
        pow_le_pow_left₀ (gradNorm_nonneg _) (hlocal K) 2
    _ ≤ Q ^ 2 * (O * gradNorm u ^ 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (poissonTriangleVertexPatchEnergy_sum_le M hθ hθ' hangle u)
        (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hO.le]; ring

end
end ElmanSilvesterWathen.Chapter01
