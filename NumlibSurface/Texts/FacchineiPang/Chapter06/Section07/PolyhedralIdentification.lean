/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Numlib.Analysis.Calculus.PiecewiseAffine.FiberErrorBound
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section07.Identification

/-!
# Identification for piecewise affine KKT systems
-/

open Complementarity Constrained ContinuousLinearMap Filter
  InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => WithLp 2 (E × M)
local notation "W" => E × (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)

private noncomputable def toPair : U ≃L[ℝ] E × M := WithLp.prodContinuousLinearEquiv 2 ℝ E M

private noncomputable def primal : U →L[ℝ] E := (fst ℝ E M).comp toPair.toContinuousLinearMap

private noncomputable def multiplier : U →L[ℝ] M :=
  (snd ℝ E M).comp toPair.toContinuousLinearMap

private noncomputable def affineCoordinates {J : Type*} [Fintype J] (p : J → U →ᴬ[ℝ] ℝ) :
    U →ᴬ[ℝ] EuclideanSpace ℝ J :=
  let A : U →ₗ[ℝ] EuclideanSpace ℝ J :=
    (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun j => (p j).contLinear.toLinearMap)
  A.toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ U (WithLp.toLp 2 (fun j => p j 0))

private theorem affineCoordinates_apply {J : Type*} [Fintype J] (p : J → U →ᴬ[ℝ] ℝ)
    (z : U) (j : J) : affineCoordinates p z j = p j z := by
  change (p j).contLinear z + p j 0 = p j z
  exact (congrFun (p j).decomp z).symm

omit [FiniteDimensional ℝ E] in
private theorem gradient_continuousAffineMap_eq [CompleteSpace E] (a : E →ᴬ[ℝ] ℝ) (x : E) :
    gradient (fun z => a z) x = gradient (fun z => a z) 0 := by
  have ha (z : E) : fderiv ℝ (fun v => a v) z = a.contLinear := by
    have he : (fun v => a v) = fun v => a.contLinear v + a 0 := a.decomp
    rw [he, (a.contLinear.hasFDerivAt.add_const (a 0)).fderiv]
  simp only [gradient, ha]

private noncomputable def residualVector [CompleteSpace E] (F : E → E)
    (h : ι → E →ᴬ[ℝ] ℝ) (g : κ → E →ᴬ[ℝ] ℝ) (z : U) : W :=
  (vectorLagrangian F (fun i => h i) (fun j => g j) (primal z)
    (fun i => multiplier z (.inl i)) (fun j => multiplier z (.inr j)),
    WithLp.toLp 2 (fun i => h i (primal z)),
    WithLp.toLp 2 (fun j => min (multiplier z (.inr j)) (-g j (primal z))))

private theorem residualVector_isPiecewiseAffine [CompleteSpace E] {F : E → E}
    (hF : IsPiecewiseAffine F) (h : ι → E →ᴬ[ℝ] ℝ) (g : κ → E →ᴬ[ℝ] ℝ) :
    IsPiecewiseAffine (residualVector F h g) := by
  classical
  let L : U →L[ℝ] E :=
    (∑ i, ((PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inl i)).comp multiplier).smulRight
      (gradient (fun x => h i x) 0)) +
    ∑ j, ((PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).comp multiplier).smulRight
      (gradient (fun x => g j x) 0)
  have hL (z : U) : (residualVector F h g z).1 = F (primal z) + L z := by
    unfold residualVector vectorLagrangian
    simp only [gradient_continuousAffineMap_eq, L, add_apply, sum_apply, smulRight_apply,
      comp_apply, PiLp.proj_apply]
    abel
  let H (i : ι) : U →ᴬ[ℝ] ℝ := (h i).comp primal.toContinuousAffineMap
  let G (j : κ) : U →ᴬ[ℝ] ℝ := (-g j).comp primal.toContinuousAffineMap
  let C (j : κ) : U →ᴬ[ℝ] ℝ :=
    ((PiLp.proj 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).comp multiplier).toContinuousAffineMap
  let branch (J : Finset κ) := affineCoordinates (fun j => if j ∈ J then C j else G j)
  let p (f : E →ᴬ[ℝ] E) (J : Finset κ) : U →ᴬ[ℝ] W :=
    (f.comp primal.toContinuousAffineMap + L.toContinuousAffineMap).prod
      ((affineCoordinates H).prod (branch J))
  obtain ⟨S, hS⟩ := hF.2
  have hcont₁ : Continuous (fun z => (residualVector F h g z).1) := by
    simp only [hL]
    exact (hF.1.comp primal.continuous).add L.continuous
  have hcont₂ : Continuous (fun z : U => WithLp.toLp 2 (fun i => h i (primal z))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (H i).cont)
  have hcont₃ : Continuous (fun z : U =>
      WithLp.toLp 2 (fun j => min (multiplier z (.inr j)) (-g j (primal z)))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (C j).cont.min (G j).cont)
  refine ⟨hcont₁.prodMk (hcont₂.prodMk hcont₃),
    (S.product Finset.univ).image (fun q => p q.1 q.2), fun z => ?_⟩
  obtain ⟨f, hf, he⟩ := hS (primal z)
  let J := Finset.univ.filter (fun j : κ => multiplier z (.inr j) ≤ -g j (primal z))
  refine ⟨p f J, Finset.mem_image.mpr ⟨(f, J), Finset.mem_product.mpr
    ⟨hf, Finset.mem_univ _⟩, rfl⟩, ?_⟩
  apply Prod.ext
  · rw [hL, he]
    rfl
  · apply Prod.ext
    · ext i
      exact (affineCoordinates_apply H z i).symm
    · ext j
      change min (multiplier z (.inr j)) (-g j (primal z)) = branch J z j
      dsimp only [branch]
      rw [affineCoordinates_apply]
      by_cases hj : multiplier z (.inr j) ≤ -g j (primal z)
      · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, hj, ite_true, min_eq_left hj]
        rfl
      · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, hj, ite_false,
          min_eq_right (le_of_not_ge hj)]
        rfl

omit [FiniteDimensional ℝ E] in
private theorem residualVector_eq_zero [CompleteSpace E] {F : E → E}
    {h : ι → E →ᴬ[ℝ] ℝ} {g : κ → E →ᴬ[ℝ] ℝ} {z : U} :
    residualVector F h g z = 0 ↔
      multiplier z ∈ kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) (primal z) := by
  change _ ↔ IsVIKKTPoint F (fun i => h i) (fun j => g j) (primal z) _ _
  rw [isVIKKTPoint_iff]
  constructor
  · intro hz
    have hL := congrArg (fun v : W => v.1) hz
    have hH := congrArg (fun v : W => v.2.1) hz
    have hG := congrArg (fun v : W => v.2.2) hz
    have hh (i : ι) : h i (primal z) = 0 :=
      congrArg (fun w : EuclideanSpace ℝ ι => w i) hH
    have hg (j : κ) := (isComplementarityFunction_min (multiplier z (.inr j)) (-g j (primal z))).mp
      (congrArg (fun w : EuclideanSpace ℝ κ => w j) hG)
    exact ⟨⟨hh, fun j => neg_nonneg.mp (hg j).2.1⟩, hL, fun j => (hg j).1,
      fun j => by simpa only [mul_neg, neg_eq_zero] using (hg j).2.2⟩
  · rintro ⟨hz, hL, hl, hc⟩
    apply Prod.ext
    · exact hL
    · apply Prod.ext
      · exact PiLp.ext fun i => hz.1 i
      · exact PiLp.ext fun j =>
          (isComplementarityFunction_min (multiplier z (.inr j)) (-g j (primal z))).mpr
            ⟨hl j, neg_nonneg.mpr (hz.2 j), by rw [mul_neg, hc j, neg_zero]⟩

omit [FiniteDimensional ℝ E] in
private theorem norm_residualVector_le [CompleteSpace E] (F : E → E)
    (h : ι → E →ᴬ[ℝ] ℝ) (g : κ → E →ᴬ[ℝ] ℝ) (z : U) :
    ‖residualVector F h g z‖ ≤ kktResidual_6_2 F (fun i => h i) (fun j => g j)
      (primal z) (multiplier z) := by
  let R := residualVector F h g z
  change max ‖R.1‖ (max ‖R.2.1‖ ‖R.2.2‖) ≤ ‖R.1‖ + ‖R.2.1‖ + ‖R.2.2‖
  have h₁ := norm_nonneg R.1
  have h₂ := norm_nonneg R.2.1
  have h₃ := norm_nonneg R.2.2
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

omit [FiniteDimensional ℝ E] in
private theorem isClosed_affineKKT_fiber [CompleteSpace E] {F : E → E}
    {h : ι → E →ᴬ[ℝ] ℝ} {g : κ → E →ᴬ[ℝ] ℝ} {a : E}
    (hR : Continuous (residualVector F h g)) :
    IsClosed (kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a) := by
  have he : kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a =
      {p : M | residualVector F h g (WithLp.toLp 2 (a, p)) = 0} := by
    ext p
    exact (residualVector_eq_zero (F := F) (h := h) (g := g)
      (z := WithLp.toLp 2 (a, p))).symm
  rw [he]
  exact isClosed_eq (hR.comp (toPair.symm.continuous.comp
    (continuous_const.prodMk continuous_id))) continuous_const

/-- Affine constraints and a piecewise affine field give a uniform linear
bound near the multiplier fiber of an isolated primal KKT point. The
multiplier fiber may be unbounded. -/
theorem kkt_linear_bound_of_piecewiseAffine [CompleteSpace E] {F : E → E}
    (hF : IsPiecewiseAffine F) (h : ι → E →ᴬ[ℝ] ℝ) (g : κ → E →ᴬ[ℝ] ℝ) {a : E}
    (hKKT : (kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a).Nonempty)
    (hIso : ∀ᶠ x in 𝓝 a,
      (∃ μ lam, IsVIKKTPoint F (fun i => h i) (fun j => g j) x μ lam) → x = a) :
    let A := kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ z, primalMultiplierDistance a A z ≤ ε →
      primalMultiplierDistance a A z ≤
        c * kktResidual_6_2 F (fun i => h i) (fun j => g j) z.1 z.2 := by
  dsimp only
  let A := kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a
  let R := residualVector F h g
  have hR : IsPiecewiseAffine R := residualVector_isPiecewiseAffine hF h g
  have hAc : IsClosed A := isClosed_affineKKT_fiber hR.1
  obtain ⟨C, hC, ε₀, hε₀, hcorr⟩ := hR.exists_pos_correct_zero
  obtain ⟨L, hL⟩ := hR.exists_lipschitzWith
  obtain ⟨δ, hδ, hiso⟩ := Metric.eventually_nhds_iff_ball.mp hIso
  let B : ℝ := (L : ℝ) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  let ε := min (ε₀ / (2 * B)) (δ / (2 * (1 + C * B)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨2 * C, by positivity, ε, hε, ?_⟩
  rintro ⟨x, p⟩ hz
  let D := primalMultiplierDistance a A (x, p)
  change D ≤ ε at hz
  have hD : D = ‖x - a‖ + infDist p A := by
    change dist x a + infDist p A = _
    rw [dist_eq_norm]
  have hD₀ : 0 ≤ D := by rw [hD]; exact add_nonneg (norm_nonneg _) infDist_nonneg
  have hxD : ‖x - a‖ ≤ D := by rw [hD]; exact le_add_of_nonneg_right infDist_nonneg
  let z : U := WithLp.toLp 2 (x, p)
  obtain ⟨p₀, hp₀, hdist⟩ := hAc.exists_infDist_eq_dist hKKT p
  let z₀ : U := WithLp.toLp 2 (a, p₀)
  have hR₀ : R z₀ = 0 := residualVector_eq_zero.mpr hp₀
  have hnorm : ‖z - z₀‖ ≤ D := by
    have hs : ‖z - z₀‖ ^ 2 = ‖x - a‖ ^ 2 + ‖p - p₀‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z - z₀)
    apply (sq_le_sq₀ (norm_nonneg _) hD₀).mp
    rw [hs, hD, hdist, dist_eq_norm]
    nlinarith only [mul_nonneg (norm_nonneg (x - a)) (norm_nonneg (p - p₀))]
  have hRD : ‖R z‖ ≤ B * D := by
    have he := hL.dist_le_mul z z₀
    rw [hR₀, dist_zero_right, dist_eq_norm] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hnorm L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD₀))
  have hD₁ : D ≤ ε₀ / (2 * B) := hz.trans (min_le_left _ _)
  have hRsmall : ‖R z‖ < ε₀ := by
    have he := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hB)).mp hD₁
    nlinarith only [hRD, he, hε₀]
  obtain ⟨y, hy, hzy⟩ := hcorr z hRsmall
  have hyF : multiplier y ∈ kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) (primal y) :=
    residualVector_eq_zero.mp hy
  have hxY : ‖x - primal y‖ ≤ ‖z - y‖ := WithLp.norm_fst_le _ (z - y)
  have hpY : ‖p - multiplier y‖ ≤ ‖z - y‖ := WithLp.norm_snd_le _ (z - y)
  have hyD : dist (primal y) a ≤ (1 + C * B) * D := by
    have ht := dist_triangle (primal y) x a
    rw [dist_comm (primal y) x, dist_eq_norm x (primal y), dist_eq_norm x a] at ht
    have hstep := hzy.trans (mul_le_mul_of_nonneg_left hRD hC.le)
    linarith only [ht, hxY, hstep, hxD]
  have hyball : primal y ∈ ball a δ := by
    have hD₂ : D ≤ δ / (2 * (1 + C * B)) := hz.trans (min_le_right _ _)
    have he := (le_div_iff₀ (by positivity : 0 < 2 * (1 + C * B))).mp hD₂
    rw [mem_ball]
    nlinarith only [he, hyD, hδ]
  have hya := hiso (primal y) hyball ⟨_, _, hyF⟩
  rw [hya] at hyF hxY
  have hpdist : infDist p A ≤ ‖p - multiplier y‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hyF
  change D ≤ 2 * C * kktResidual_6_2 F (fun i => h i) (fun j => g j) x p
  have hd := norm_residualVector_le F h g z
  change ‖R z‖ ≤ kktResidual_6_2 F (fun i => h i) (fun j => g j) x p at hd
  have hf := hzy.trans (mul_le_mul_of_nonneg_left hd hC.le)
  linarith only [hD, hxY, hpY, hpdist, hf]

/-- The square-root and logarithmic identification functions of
**Proposition 6.7.3** of [facchinei2003finite] both apply to an isolated
primal KKT point with affine constraints and piecewise affine field. -/
theorem proposition_6_7_3_piecewiseAffine [CompleteSpace E] {F : E → E}
    (hF : IsPiecewiseAffine F) (h : ι → E →ᴬ[ℝ] ℝ) (g : κ → E →ᴬ[ℝ] ℝ) {a : E}
    (hKKT : (kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a).Nonempty)
    (hIso : ∀ᶠ x in 𝓝 a,
      (∃ μ lam, IsVIKKTPoint F (fun i => h i) (fun j => g j) x μ lam) → x = a) :
    let A := kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a
    let r := fun z : E × M => kktResidual_6_2 F (fun i => h i) (fun j => g j) z.1 z.2
    IsIdentificationFunction a A (fun z => √(r z)) ∧
      IsIdentificationFunction a A (fun z => logIdentificationScale (r z)) := by
  dsimp only
  let A := kktMultiplierSet_6_2 F (fun i => h i) (fun j => g j) a
  let r (z : E × M) := kktResidual_6_2 F (fun i => h i) (fun j => g j) z.1 z.2
  let R := fun z : E × M => residualVector F h g (WithLp.toLp 2 z)
  have hc := (residualVector_isPiecewiseAffine hF h g).1
  have hR : Continuous R := hc.comp toPair.symm.continuous
  have hA : IsClosed A := isClosed_affineKKT_fiber hc
  have hr : Continuous r := (hR.fst.norm.add hR.snd.fst.norm).add hR.snd.snd.norm
  have hr₀ (z : E × M) : 0 ≤ r z := by dsimp [r, kktResidual_6_2]; positivity
  have hz (p : M) (hp : p ∈ A) : r (a, p) = 0 := by
    have hRp : R (a, p) = 0 := residualVector_eq_zero.mpr hp
    change ‖(R (a, p)).1‖ + ‖(R (a, p)).2.1‖ + ‖(R (a, p)).2.2‖ = 0
    rw [hRp]
    simp
  obtain ⟨c, hc, ε, hε, hbound⟩ := kkt_linear_bound_of_piecewiseAffine hF h g hKKT hIso
  refine ⟨identification_sqrt_of_linear_bound hA hKKT hr hr₀ hz hc hε hbound, ?_⟩
  exact identification_log_of_holder_bound hA hKKT hr hr₀ hz hc hε one_pos
    (by simpa only [Real.rpow_one] using hbound)

end FacchineiPang.Chapter06
