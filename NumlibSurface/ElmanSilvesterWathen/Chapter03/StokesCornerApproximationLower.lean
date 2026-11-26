/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.HarmonicPolynomial
import Numlib.Analysis.Sobolev.DenyLions
import Numlib.Analysis.Sobolev.Dilation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCartesian

/-!
# Approximation lower bound at a reentrant corner

One nonzero derivative profile of degree `α - 1` separates the leading singular
velocity from every fixed-degree polynomial space on the reference cell. Physical
dilation in two dimensions gives the energy rate `h ^ α`. The degree bound is
a total-degree bound, so degree `2 * k` also covers tensor-product `Q_k` cells.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The lower estimate is conditional on a
  local expansion with a nonzero singular coefficient and a higher-order
  derivative remainder. The expansion for Example 3.1.2 is a separate problem.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped Asymptotics ENNReal Pointwise Topology

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "μ[" K "]" => volume.restrict (K : Set V)

private def cornerPolynomialToLp {K : Opens V} (hK : Bornology.IsBounded (K : Set V))
    (k : ℕ) : restrictTotalDegree (Fin 2) ℝ k →ₗ[ℝ] Lp ℝ 2 μ[K] :=
  (fnL ℝ b (k + 1) 2 K volume).toLinearMap.comp
    (SobolevEuclidean.polynomialToSobolevₗ (p := 2) hK)

private theorem cornerPolynomialToLp_ae {K : Opens V} (hK : Bornology.IsBounded (K : Set V))
    {k : ℕ} (q : restrictTotalDegree (Fin 2) ℝ k) :
    (cornerPolynomialToLp hK k q : V → ℝ) =ᵐ[μ[K]] evalBasis b q.1 :=
  (SobolevEuclidean.fn_ofPolynomial (k := k + 1) (p := 2) hK q.1).trans
    (Eventually.of_forall fun x ↦ (evalBasis_basisFun q.1 x).symm)

private theorem cornerProfile_ne_polynomial {K : Opens V} {α : ℝ} (hα : α < 1)
    {ψ : V → ℝ} (hψ : ContinuousOn ψ K) {x₀ : V} (hψ₀ : ψ x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    (hhom : ∀ t : ℝ, 0 < t → t ≤ 1 → ψ (t • x₀) = t ^ (α - 1) * ψ x₀)
    (q : MvPolynomial (Fin 2) ℝ) :
    ¬ ψ =ᵐ[μ[K]] evalBasis b q := by
  intro heq
  have he := Measure.eqOn_open_of_ae_eq heq K.isOpen hψ
    (contDiff_evalBasis b q).continuous.continuousOn
  have hlim :
      Tendsto (fun t : ℝ ↦ t ^ (1 - α) * evalBasis b q (t • x₀)) (𝓝[>] 0) (𝓝 0) := by
    have hp : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
      continuousAt_id.rpow_const (.inr (by linarith))
    have hq : ContinuousAt (fun t : ℝ ↦ evalBasis b q (t • x₀)) 0 :=
      ((contDiff_evalBasis b q).continuous.comp (continuous_id.smul continuous_const)).continuousAt
    have ht : Tendsto (fun t : ℝ ↦ t ^ (1 - α) * evalBasis b q (t • x₀)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ (1 - α) * evalBasis b q ((0 : ℝ) • x₀))) :=
      (hp.mul hq).continuousWithinAt
    simpa [Real.zero_rpow (show 1 - α ≠ 0 by linarith)] using ht
  have hconst : (fun t : ℝ ↦ t ^ (1 - α) * evalBasis b q (t • x₀)) =ᶠ[𝓝[>] 0]
      (fun _ ↦ ψ x₀) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      t ht ht'
    have hpos : 0 < t := ht
    rw [← he (hray t hpos (le_of_lt ht')), hhom t hpos (le_of_lt ht'),
      ← mul_assoc, ← Real.rpow_add hpos, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero,
      one_mul]
  exact hψ₀ (tendsto_nhds_unique
    (tendsto_const_nhds.congr' hconst.symm) hlim)

/-- A nonvanishing homogeneous derivative on a ray has positive reference `L²`
distance from all polynomials of any one fixed total degree. -/
private theorem cornerDerivative_polynomial_separation {K : Opens V}
    (hK : Bornology.IsBounded (K : Set V)) (k : ℕ) {α : ℝ} (hα : α < 1)
    {ψ : V → ℝ} (hψ : ContinuousOn ψ K) (hψ₂ : MemLp ψ 2 μ[K])
    {x₀ : V} (hψ₀ : ψ x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    (hhom : ∀ t : ℝ, 0 < t → t ≤ 1 → ψ (t • x₀) = t ^ (α - 1) * ψ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : restrictTotalDegree (Fin 2) ℝ k,
      δ ≤ ‖hψ₂.toLp ψ - cornerPolynomialToLp hK k q‖ := by
  let P := LinearMap.range (cornerPolynomialToLp hK k)
  have : FiniteDimensional ℝ P := Module.Finite.range _
  have hclosed : IsClosed (P : Set (Lp ℝ 2 μ[K])) := P.closed_of_finiteDimensional
  have hnot : hψ₂.toLp ψ ∉ P := by
    rintro ⟨q, hq⟩
    apply cornerProfile_ne_polynomial hα hψ hψ₀ hray hhom q.1
    exact hψ₂.coeFn_toLp.symm.trans (hq ▸ cornerPolynomialToLp_ae hK q)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hnot
  refine ⟨δ, hδ, fun q ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hmem : cornerPolynomialToLp hK k q ∈ P := ⟨q, rfl⟩
  apply (hball ?_) hmem
  rwa [Metric.mem_ball, dist_comm, dist_eq_norm]

private theorem corner_norm_eq_sqrt_integral {μ : Measure V} {u : Lp ℝ 2 μ}
    {f : V → ℝ} (he : (u : V → ℝ) =ᵐ[μ] f) :
    ‖u‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hsq : ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    exact integral_congr_ae (he.mono fun x hx ↦ by simp only [pow_two, hx])
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem cornerPhysicalDerivative_norm {K : Opens V} {h : ℝ} (hh : 0 < h)
    {e : V → ℝ} {g : Lp ℝ 2 μ[K]} (hg : (g : V → ℝ) =ᵐ[μ[K]] fun x ↦ e (h • x)) :
    Real.sqrt (∫ x in h • (K : Set V), e x ^ 2) = h * ‖g‖ := by
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure V)
    (fun x ↦ e x ^ 2) (K : Set V) hh
  have hdim : Module.finrank ℝ V = 2 := by simp
  rw [hdim, smul_eq_mul] at hs
  have he : (∫ x in h • (K : Set V), e x ^ 2) = h ^ 2 * (∫ x in (K : Set V), e (h • x) ^ 2) := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), one_mul]
  rw [he, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le,
    ← corner_norm_eq_sqrt_integral hg]

private theorem corner_norm_smul_sub_polynomial {K : Opens V}
    (hK : Bornology.IsBounded (K : Set V))
    {k : ℕ} {u : Lp ℝ 2 μ[K]} {δ : ℝ}
    (hδ : ∀ q : restrictTotalDegree (Fin 2) ℝ k, δ ≤ ‖u - cornerPolynomialToLp hK k q‖)
    (a : ℝ) (q : restrictTotalDegree (Fin 2) ℝ k) :
    |a| * δ ≤ ‖a • u - cornerPolynomialToLp hK k q‖ := by
  by_cases ha : a = 0
  · simp [ha]
  calc
    |a| * δ ≤ |a| * ‖u - cornerPolynomialToLp hK k (a⁻¹ • q)‖ :=
      mul_le_mul_of_nonneg_left (hδ _) (abs_nonneg _)
    _ = ‖a • (u - cornerPolynomialToLp hK k (a⁻¹ • q))‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = _ := by rw [smul_sub, map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Local physical derivative error forced by a homogeneous corner mode.
The expansion remainder `r` is measured on the reference cell after removing the
factor `h ^ (α - 1)`. The same positive gap works for every scale and trial polynomial. -/
theorem cornerDerivative_approximation_lower {K : Opens V}
    (hK : Bornology.IsBounded (K : Set V)) (k : ℕ) {α : ℝ} (hα : α < 1)
    {ψ : V → ℝ} (hψ : ContinuousOn ψ K) (hψ₂ : MemLp ψ 2 μ[K])
    {x₀ : V} (hψ₀ : ψ x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    (hhom : ∀ t : ℝ, 0 < t → t ≤ 1 → ψ (t • x₀) = t ^ (α - 1) * ψ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {h : ℝ}, 0 < h → ∀ (a : ℝ) {f g : V → ℝ}
      (r : Lp ℝ 2 μ[K]),
      (fun x ↦ f (h • x)) =ᵐ[μ[K]] (fun x ↦ h ^ (α - 1) * (a * ψ x + r x)) →
      (∃ q : restrictTotalDegree (Fin 2) ℝ k,
        (fun x ↦ g (h • x)) =ᵐ[μ[K]] evalBasis b q.1) →
      |a| * δ * h ^ α ≤
        Real.sqrt (∫ x in h • (K : Set V), (f x - g x) ^ 2) + h ^ α * ‖r‖ := by
  obtain ⟨δ, hδ, hgap⟩ := cornerDerivative_polynomial_separation hK k hα hψ hψ₂ hψ₀ hray hhom
  refine ⟨δ, hδ, ?_⟩
  intro h hh a f g r hf hg
  obtain ⟨q, hq⟩ := hg
  let s := h ^ (α - 1)
  have hs : 0 < s := Real.rpow_pos_of_pos hh _
  let v := a • hψ₂.toLp ψ - cornerPolynomialToLp hK k (s⁻¹ • q)
  have hv : |a| * δ ≤ ‖v‖ := corner_norm_smul_sub_polynomial hK hgap a _
  have he : (↑(s • (v + r)) : V → ℝ) =ᵐ[μ[K]] fun x ↦ f (h • x) - g (h • x) := by
    have hp : s • cornerPolynomialToLp hK k (s⁻¹ • q) = cornerPolynomialToLp hK k q := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [smul_add, show s • v = s • (a • hψ₂.toLp ψ) - cornerPolynomialToLp hK k q by
      dsimp only [v]
      rw [smul_sub, hp]]
    filter_upwards [Lp.coeFn_add (s • (a • hψ₂.toLp ψ) - cornerPolynomialToLp hK k q) (s • r),
      Lp.coeFn_sub (s • (a • hψ₂.toLp ψ)) (cornerPolynomialToLp hK k q),
      Lp.coeFn_smul s (a • hψ₂.toLp ψ), Lp.coeFn_smul a (hψ₂.toLp ψ), Lp.coeFn_smul s r,
      hψ₂.coeFn_toLp, cornerPolynomialToLp_ae hK q, hf, hq]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
    dsimp [s]
    ring
  have hscale : h * s = h ^ α := by
    change h * h ^ (α - 1) = h ^ α
    calc
      _ = h ^ (1 : ℝ) * h ^ (α - 1) := by rw [Real.rpow_one]
      _ = h ^ α := by rw [← Real.rpow_add hh, show 1 + (α - 1) = α by ring]
  have hphysical :
      Real.sqrt (∫ x in h • (K : Set V), (f x - g x) ^ 2) = h ^ α * ‖v + r‖ := by
    rw [cornerPhysicalDerivative_norm hh he, norm_smul, Real.norm_of_nonneg hs.le, ← mul_assoc,
      hscale]
  have ht : ‖v‖ ≤ ‖v + r‖ + ‖r‖ := by
    simpa only [add_sub_cancel_right, norm_neg] using norm_sub_le (v + r) r
  rw [hphysical, ← mul_add, mul_comm (|a| * δ)]
  exact mul_le_mul_of_nonneg_left (hv.trans ht) (Real.rpow_nonneg hh.le _)

private theorem corner_le_affinePreimage {K Ω : Opens V}
    {h : ℝ} (hh : h ≠ 0) (hcell : h • (K : Set V) ⊆ Ω) :
    K ≤ affinePreimage (EuclideanSpace.dilationEquiv hh) 0 Ω := by
  intro x hx
  rw [mem_affinePreimage, EuclideanSpace.dilationEquiv_apply, add_zero]
  exact hcell (smul_mem_smul_set hx)

private def cornerPullback {K Ω : Opens V}
    {h : ℝ} (hh : h ≠ 0) (hcell : h • (K : Set V) ⊆ Ω) :
    SobolevEuclidean 2 1 2 Ω → SobolevEuclidean 2 1 2 K :=
  fun u ↦ restrictL ℝ b 1 2 volume (corner_le_affinePreimage hh hcell)
    (SobolevEuclidean.dilationL hh u)

private theorem cornerPullback_fn {K Ω : Opens V}
    {h : ℝ} (hh : h ≠ 0) (hcell : h • (K : Set V) ⊆ Ω)
    (v : SobolevEuclidean 2 1 2 Ω) :
    fn (cornerPullback hh hcell v) =ᵐ[μ[K]] fun x ↦ fn v (h • x) := by
  have hle := corner_le_affinePreimage hh hcell
  exact (fn_restrictL hle _).trans
    (ae_mono (restrict_le_restrict_of_le hle) (SobolevEuclidean.fn_dilationL hh v))

private theorem cornerPullback_weakDeriv {K Ω : Opens V}
    {h : ℝ} (hh : h ≠ 0) (hcell : h • (K : Set V) ⊆ Ω)
    (v : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) :
    (weakDeriv (cornerPullback hh hcell v) (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[K]]
      fun x ↦ h * weakDeriv v (MultiIndexLE.single i) (h • x) := by
  have hle := corner_le_affinePreimage hh hcell
  exact (weakDeriv_restrictL hle _ _).trans
    (ae_mono (restrict_le_restrict_of_le hle) (SobolevEuclidean.weakDeriv_dilationL hh v i))

private theorem cornerPolynomial_weakDeriv_pullback {K Ω : Opens V}
    {h : ℝ} (hh : 0 < h) (hcell : h • (K : Set V) ⊆ Ω)
    (v : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) {k : ℕ}
    (hpoly : ∃ q : restrictTotalDegree (Fin 2) ℝ k,
      fn v =ᵐ[μ[h • (K : Set V)]] fun x ↦ evalBasis b q.1 (h⁻¹ • x)) :
    ∃ q : restrictTotalDegree (Fin 2) ℝ k,
      (fun x ↦ weakDeriv v (MultiIndexLE.single i) (h • x)) =ᵐ[μ[K]] evalBasis b q.1 := by
  obtain ⟨q, hq⟩ := hpoly
  have hmeasure : QuasiMeasurePreserving (h • · : V → V) μ[K] μ[h • (K : Set V)] :=
    (Measure.quasiMeasurePreserving_smul volume hh.ne').restrict (fun _ hx ↦ smul_mem_smul_set hx)
  have hv : fn (cornerPullback hh.ne' hcell v) =ᵐ[μ[K]] evalBasis b q.1 := by
    refine (cornerPullback_fn hh.ne' hcell v).trans ?_
    filter_upwards [hmeasure.ae_eq_comp hq] with x hx
    change fn v (h • x) = evalBasis b q.1 (h⁻¹ • (h • x)) at hx
    rwa [inv_smul_smul₀ hh.ne'] at hx
  have hw := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (cornerPullback hh.ne' hcell v)
    ((contDiff_evalBasis b q.1).of_le (by simp)) hv i
  let p : restrictTotalDegree (Fin 2) ℝ k :=
    ⟨pderiv i q.1, (mem_restrictTotalDegree _ _ _).2
      ((totalDegree_pderiv_le i q.1).trans
        ((Nat.sub_le _ _).trans ((mem_restrictTotalDegree _ _ _).1 q.2)))⟩
  refine ⟨h⁻¹ • p, ?_⟩
  filter_upwards [(cornerPullback_weakDeriv hh.ne' hcell v i).symm.trans hw] with x hx
  change h * weakDeriv v (MultiIndexLE.single i) (h • x) =
    fderiv ℝ (evalBasis b q.1) x (EuclideanSpace.single i 1) at hx
  rw [← EuclideanSpace.basisFun_toBasis_apply, fderiv_evalBasis_apply_basis] at hx
  change weakDeriv v (MultiIndexLE.single i) (h • x) = evalBasis b (h⁻¹ • p.1) x
  rw [show evalBasis b (h⁻¹ • p.1) x = h⁻¹ * evalBasis b (pderiv i q.1) x from smul_eval _ _ _,
    ← hx, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

private theorem cornerDerivative_norm_le_gradNorm {Ω : Opens V} {S : Set V} (hS : S ⊆ Ω)
    (u v : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) :
    Real.sqrt (∫ x in S,
      (weakDeriv u (MultiIndexLE.single i) x - weakDeriv v (MultiIndexLE.single i) x) ^ 2) ≤
      gradNorm (u - v) := by
  let m := MultiIndexLE.single i
  have hμ : μ[S] ≤ μ[Ω] := Measure.restrict_mono hS le_rfl
  let g := Lp.monoMeasureL hμ (weakDeriv (u - v) m)
  have hg : (g : V → ℝ) =ᵐ[μ[S]] fun x ↦ weakDeriv u m x - weakDeriv v m x := by
    refine (Lp.coeFn_monoMeasureL hμ _).trans (ae_mono hμ ?_)
    rw [sub_eq_add_neg, weakDeriv_add, ← neg_one_smul ℝ v, weakDeriv_smul, neg_one_smul,
      ← sub_eq_add_neg]
    exact Lp.coeFn_sub _ _
  rw [← corner_norm_eq_sqrt_integral hg]
  exact (Lp.norm_monoMeasureL_apply_le hμ _).trans (norm_weakDeriv_single_le_gradNorm (u - v) i)

/-- For a fixed reference corner cell, a homogeneous leading derivative gives a physical
(H^1)-seminorm lower bound against local polynomials. The cell is a homothetic copy
of `K`. The trial hypothesis concerns its values on that cell. -/
theorem cornerDerivative_approximation_gradNorm_lower {K Ω : Opens V}
    (hK : Bornology.IsBounded (K : Set V)) (k : ℕ) {α : ℝ} (hα : α < 1)
    {ψ : V → ℝ} (hψ : ContinuousOn ψ K) (hψ₂ : MemLp ψ 2 μ[K])
    {x₀ : V} (hψ₀ : ψ x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    (hhom : ∀ t : ℝ, 0 < t → t ≤ 1 → ψ (t • x₀) = t ^ (α - 1) * ψ x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {h : ℝ}, 0 < h → h • (K : Set V) ⊆ Ω →
      ∀ (u v : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) (a : ℝ) (r : Lp ℝ 2 μ[K]),
      (fun x ↦ weakDeriv u (MultiIndexLE.single i) (h • x))
        =ᵐ[μ[K]] (fun x ↦ h ^ (α - 1) * (a * ψ x + r x)) →
      (∃ q : restrictTotalDegree (Fin 2) ℝ k,
        fn v =ᵐ[μ[h • (K : Set V)]] fun x ↦ evalBasis b q.1 (h⁻¹ • x)) →
      |a| * δ * h ^ α ≤ gradNorm (u - v) + h ^ α * ‖r‖ := by
  obtain ⟨δ, hδ, hlower⟩ := cornerDerivative_approximation_lower hK k hα hψ hψ₂ hψ₀ hray hhom
  refine ⟨δ, hδ, ?_⟩
  intro h hh hcell u v i a r hu hv
  exact (hlower hh a r hu (cornerPolynomial_weakDeriv_pullback hh hcell v i hv)).trans
    (add_le_add_left (cornerDerivative_norm_le_gradNorm hcell u v i) _)

/-- A nonzero (C^1) mode of positive homogeneous degree has a nonzero coordinate
derivative. Its derivative is homogeneous of degree `α - 1` and is locally in
(L^2) wherever the mode has finite (H^1) energy. -/
theorem cornerMode_exists_derivative_profile {K U : Opens V} (hKU : K ≤ U)
    {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ContDiffOn ℝ 1 s U)
    (hcone : ∀ t : ℝ, 0 < t → MapsTo (t • ·) (U : Set V) U)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ (U : Set V), s (t • x) = t ^ α * s x)
    (henergy : ∃ S : SobolevEuclidean 2 1 2 K, fn S =ᵐ[μ[K]] s)
    {x₀ : V} (hx₀ : x₀ ∈ (K : Set V)) (hs₀ : s x₀ ≠ 0) :
    ∃ i : Fin 2, let ψ := fun x ↦ fderiv ℝ s x (b i)
      ψ x₀ ≠ 0 ∧ ContinuousOn ψ K ∧ MemLp ψ 2 μ[K] ∧
      ∀ t : ℝ, 0 < t → ∀ x ∈ (U : Set V), ψ (t • x) = t ^ (α - 1) * ψ x := by
  have hd (x : V) (hx : x ∈ (U : Set V)) : HasFDerivAt s (fderiv ℝ s x) x :=
    ((hs.differentiableOn (by simp) x hx).differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ s (t • x₀)) (fderiv ℝ s x₀ x₀) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const x₀
    simpa only [id_eq, one_smul, Function.comp_def] using
      ((hd x₀ (hKU hx₀)).comp_hasDerivAt_of_eq (1 : ℝ) h (one_smul ℝ x₀).symm)
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ α * s x₀) (α * s x₀) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (.inl one_ne_zero)).mul_const (s x₀)
  have heq : (fun t : ℝ ↦ s (t • x₀)) =ᶠ[𝓝 1] (fun t ↦ t ^ α * s x₀) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hhom t ht x₀ (hKU hx₀)
  have hradial : fderiv ℝ s x₀ x₀ = α * s x₀ := hderiv.unique (hp.congr_of_eventuallyEq heq)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, fderiv ℝ s x₀ (b i) ≠ 0 := by
    by_contra! h
    have hz : (fderiv ℝ s x₀).toLinearMap = 0 := Module.Basis.ext b fun i ↦ h i
    have := LinearMap.congr_fun hz x₀
    exact (mul_ne_zero hα.ne' hs₀) (hradial.symm.trans this)
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · exact ((hs.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const).mono hKU
  · obtain ⟨S, hS⟩ := henergy
    have h := SobolevEuclidean.weakDeriv_single_ae_eq S hS
      ((hs.mono hKU).hasWeakIteratedLineDerivOn_single K i)
    exact (Lp.memLp (weakDeriv S (MultiIndexLE.single i))).ae_eq (by simpa using h)
  · intro t ht x hx
    have hdiff : HasFDerivAt (fun y : V ↦ t • y) (t • ContinuousLinearMap.id ℝ V) x :=
      ((ContinuousLinearMap.id ℝ V).hasFDerivAt (x := x)).const_smul t
    have heq : (fun y ↦ s (t • y)) =ᶠ[𝓝 x] fun y ↦ t ^ α • s y := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      exact hhom t ht y hy
    have he := ((hd (t • x) (hcone t ht hx)).comp x hdiff).unique
      (((hd x hx).const_smul (t ^ α)).congr_of_eventuallyEq heq)
    have hv := congrArg (fun g : V →L[ℝ] ℝ ↦ g (b i)) he
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv
    rw [Real.rpow_sub_one ht.ne', div_mul_eq_mul_div]
    exact (eq_div_iff ht.ne').2 ((mul_comm _ t).trans hv)

/-- The velocity energy error on every eventually fitted mesh is at least
`c * h ^ α` if a velocity derivative has a nonzero leading corner coefficient
and its normalized remainder tends to zero in reference (L^2).
In particular the error is incompatible with an (O(h)) estimate. -/
theorem remark_3_10_corner_approximation_lower {K Ω : Opens V}
    (hK : Bornology.IsBounded (K : Set V)) (k : ℕ) {α : ℝ} (hα : α < 1)
    {ψ : V → ℝ} (hψ : ContinuousOn ψ K) (hψ₂ : MemLp ψ 2 μ[K])
    {x₀ : V} (hψ₀ : ψ x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    (hhom : ∀ t : ℝ, 0 < t → t ≤ 1 → ψ (t • x₀) = t ^ (α - 1) * ψ x₀)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ}
    (hzero : Tendsto h l (𝓝[>] 0)) (hcell : ∀ᶠ n in l, h n • (K : Set V) ⊆ Ω)
    (u : SobolevEuclidean 2 1 2 Ω) (i : Fin 2) {a : ℝ} (ha : a ≠ 0)
    (r : ι → Lp ℝ 2 μ[K]) (hr : Tendsto r l (𝓝 0))
    (hexp : ∀ᶠ n in l, (fun x ↦ weakDeriv u (MultiIndexLE.single i) (h n • x))
      =ᵐ[μ[K]] (fun x ↦ h n ^ (α - 1) * (a * ψ x + r n x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → SobolevEuclidean 2 1 2 Ω,
      (∀ᶠ n in l, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
        fn (v n) =ᵐ[μ[h n • (K : Set V)]] fun x ↦ evalBasis b q.1 ((h n)⁻¹ • x)) →
      (∀ᶠ n in l, c * h n ^ α ≤ gradNorm (u - v n)) ∧
      ¬ (fun n ↦ gradNorm (u - v n)) =O[l] h := by
  obtain ⟨δ, hδ, hlower⟩ :=
    cornerDerivative_approximation_gradNorm_lower (Ω := Ω) hK k hα hψ hψ₂ hψ₀ hray hhom
  let c := |a| * δ / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hh : ∀ᶠ n in l, 0 < h n := hzero self_mem_nhdsWithin
  have hrsmall : ∀ᶠ n in l, ‖r n‖ < c :=
    (by simpa only [norm_zero] using hr.norm : Tendsto (fun n ↦ ‖r n‖) l (𝓝 0))
      (Iio_mem_nhds hc)
  refine ⟨c, hc, fun v hv ↦ ?_⟩
  have herror : ∀ᶠ n in l, c * h n ^ α ≤ gradNorm (u - v n) := by
    filter_upwards [hh, hcell, hrsmall, hexp, hv] with n hn hnK hnR hnU hnV
    have hloc := hlower hn hnK u (v n) i a (r n) hnU hnV
    have hrle := mul_le_mul_of_nonneg_left hnR.le (Real.rpow_nonneg hn.le α)
    dsimp only [c] at hrle ⊢
    linarith
  refine ⟨herror, ?_⟩
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hdiv := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα)).comp hzero
  have hlarge : ∀ᶠ n in l, C / c < h n ^ (α - 1) :=
    (tendsto_atTop.1 hdiv) (C / c + 1) |>.mono fun n hn ↦ by
      change C / c + 1 ≤ h n ^ (α - 1) at hn
      linarith
  have hfalse : ∀ᶠ n in l, False := by
    filter_upwards [herror, hC, hh, hlarge] with n he hu hn hlarge
    rw [Real.rpow_sub_one hn.ne'] at hlarge
    have hlt := (div_lt_div_iff₀ hc hn).1 hlarge
    rw [Real.norm_of_nonneg (gradNorm_nonneg _), Real.norm_of_nonneg hn.le] at hu
    exact (not_lt_of_ge (he.trans hu)) (by simpa only [mul_comm] using hlt)
  exact hfalse.exists.choose_spec

private theorem cornerExpansion_weakDeriv {K Ω : Opens V} {h α a : ℝ}
    (hh : 0 < h) (hcell : h • (K : Set V) ⊆ Ω)
    (u : SobolevEuclidean 2 1 2 Ω) (S R : SobolevEuclidean 2 1 2 K) (i : Fin 2)
    (hvalue : (fun x ↦ fn u (h • x)) =ᵐ[μ[K]] fun x ↦ h ^ α * (a * fn S x + fn R x)) :
    (fun x ↦ weakDeriv u (MultiIndexLE.single i) (h • x)) =ᵐ[μ[K]]
      fun x ↦ h ^ (α - 1) * (a * weakDeriv S (MultiIndexLE.single i) x +
        weakDeriv R (MultiIndexLE.single i) x) := by
  have hP : cornerPullback hh.ne' hcell u = h ^ α • (a • S + R) := by
    apply ext_of_fn_ae_eq
    refine ((cornerPullback_fn hh.ne' hcell u).trans hvalue).trans ?_
    filter_upwards [fn_smul (h ^ α) (a • S + R), fn_add (a • S) R, fn_smul a S]
      with x hx hy hz
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hx hy hz
    rw [hx, hy, hz]
  have hD := (cornerPullback_weakDeriv hh.ne' hcell u i).symm
  rw [hP, weakDeriv_smul, weakDeriv_add, weakDeriv_smul] at hD
  let D := weakDeriv S (MultiIndexLE.single i)
  let E := weakDeriv R (MultiIndexLE.single i)
  filter_upwards [hD, Lp.coeFn_smul (h ^ α) (a • D + E), Lp.coeFn_add (a • D) E, Lp.coeFn_smul a D]
    with x hx hy hz hw
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hy hz hw
  change h * weakDeriv u (MultiIndexLE.single i) (h • x) = (↑(h ^ α • (a • D + E)) : V → ℝ) x at hx
  rw [hy, hz, hw] at hx
  rw [Real.rpow_sub_one hh.ne', div_mul_eq_mul_div]
  exact (eq_div_iff hh.ne').2 ((mul_comm _ h).trans hx)

/-- A nonzero homogeneous velocity component of degree `0 < α < 1` with a
nonzero coefficient forces a uniform lower bound `c * h ^ α` for every
fixed-degree trial family on a homothetic corner cell.

The local expansion is an almost-everywhere equality after pullback and
division by `h ^ α`. Its normalized remainder tends to zero in the reference
energy seminorm. The conclusion also excludes a first-order upper estimate. -/
theorem remark_3_10_homogeneous_mode_approximation_lower {K U Ω : Opens V}
    (hK : Bornology.IsBounded (K : Set V)) (hKU : K ≤ U) (k : ℕ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {s : V → ℝ} (hs : ContDiffOn ℝ 1 s U)
    (hcone : ∀ t : ℝ, 0 < t → MapsTo (t • ·) (U : Set V) U)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ (U : Set V), s (t • x) = t ^ α * s x)
    (S : SobolevEuclidean 2 1 2 K) (hS : fn S =ᵐ[μ[K]] s)
    {x₀ : V} (hs₀ : s x₀ ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → t ≤ 1 → t • x₀ ∈ (K : Set V))
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ}
    (hzero : Tendsto h l (𝓝[>] 0)) (hcell : ∀ᶠ n in l, h n • (K : Set V) ⊆ Ω)
    (u : SobolevEuclidean 2 1 2 Ω) {a : ℝ} (ha : a ≠ 0)
    (r : ι → SobolevEuclidean 2 1 2 K) (hr : Tendsto (fun n ↦ gradNorm (r n)) l (𝓝 0))
    (hexp : ∀ᶠ n in l,
      (fun x ↦ fn u (h n • x)) =ᵐ[μ[K]] fun x ↦ h n ^ α * (a * fn S x + fn (r n) x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → SobolevEuclidean 2 1 2 Ω,
      (∀ᶠ n in l, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
        fn (v n) =ᵐ[μ[h n • (K : Set V)]] fun x ↦ evalBasis b q.1 ((h n)⁻¹ • x)) →
      (∀ᶠ n in l, c * h n ^ α ≤ gradNorm (u - v n)) ∧
      ¬ (fun n ↦ gradNorm (u - v n)) =O[l] h := by
  have hx₀ : x₀ ∈ (K : Set V) := by simpa using hray 1 zero_lt_one le_rfl
  obtain ⟨i, hi, hc, hm, hd⟩ :=
    cornerMode_exists_derivative_profile hKU hα₀ hs hcone hhom ⟨S, hS⟩ hx₀ hs₀
  let R (n : ι) := weakDeriv (r n) (MultiIndexLE.single i)
  have hR : Tendsto R l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_weakDeriv_single_le_gradNorm (r n) i) hr
  have hD : (weakDeriv S (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[K]]
      fun x ↦ fderiv ℝ s x (b i) := by
    simpa using SobolevEuclidean.weakDeriv_single_ae_eq S hS
      ((hs.mono hKU).hasWeakIteratedLineDerivOn_single K i)
  have hexp' : ∀ᶠ n in l, (fun x ↦ weakDeriv u (MultiIndexLE.single i) (h n • x))
      =ᵐ[μ[K]] (fun x ↦ h n ^ (α - 1) * (a * fderiv ℝ s x (b i) + R n x)) := by
    filter_upwards [hzero self_mem_nhdsWithin, hcell, hexp] with n hn hnK hnU
    refine (cornerExpansion_weakDeriv hn hnK u S (r n) i hnU).trans ?_
    filter_upwards [hD] with x hx
    dsimp only [R]
    rw [hx]
  exact remark_3_10_corner_approximation_lower hK k hα₁ hc hm hi hray
    (fun t ht _ ↦ hd t ht x₀ (hKU hx₀)) hzero hcell u i ha R hR hexp'

open Chapter01 in
/-- On the fitted step of Example 3.1.2, the cell immediately above and to the right of
the reentrant vertex is exactly the dilation of the open unit square by the mesh width. -/
theorem stokesStepCornerCell_eq_dilate {m : ℕ} (hm : 0 < m) :
    ∃ c : StokesStepCell m, c.1.1.val = m ∧ c.1.2.val = m ∧
      ((stokesStepRectangle hm c).cell : Set V) =
        stokesStepWidth m • (EuclideanSpace.rect 0 1 0 1 : Set V) := by
  let c : StokesStepCell m := ⟨(⟨m, by omega⟩, ⟨m, by omega⟩), .inl le_rfl⟩
  let h := stokesStepWidth m
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh : 0 < h := by dsimp only [h, stokesStepWidth]; positivity
  have hprod : (m : ℝ) * h = 1 := mul_inv_cancel₀ hm₀
  have hcenter (i : Fin 2) : (stokesStepRectangle hm c).center i = h / 2 := by
    fin_cases i
    · change (stokesStepRectangle hm c).center 0 = h / 2
      simp only [stokesStepRectangle, planeVector_zero_coord]
      change -1 + (m : ℝ) * h + h / 2 = h / 2
      linarith
    · change (stokesStepRectangle hm c).center 1 = h / 2
      simp only [stokesStepRectangle, planeVector_one_coord]
      change -1 + (m : ℝ) * h + h / 2 = h / 2
      linarith
  have hlo (i : Fin 2) : (stokesStepRectangle hm c).coordLower i = 0 := by
    fin_cases i
    · change (stokesStepRectangle hm c).center 0 - h / 2 = 0
      rw [hcenter, sub_self]
    · change (stokesStepRectangle hm c).center 1 - h / 2 = 0
      rw [hcenter, sub_self]
  have hhi (i : Fin 2) : (stokesStepRectangle hm c).coordUpper i = h := by
    fin_cases i
    · change (stokesStepRectangle hm c).center 0 + h / 2 = h
      rw [hcenter]
      ring
    · change (stokesStepRectangle hm c).center 1 + h / 2 = h
      rw [hcenter]
      ring
  refine ⟨c, rfl, rfl, ?_⟩
  ext x
  rw [(stokesStepRectangle hm c).mem_cell_iff_coords x, Fin.forall_fin_two,
    mem_smul_set_iff_inv_smul_mem₀ hh.ne', EuclideanSpace.mem_rect]
  simp only [hlo, hhi, mem_Ioo, PiLp.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr hh), inv_mul_lt_iff₀ hh, mul_one, and_assoc]

/-- The reference unit square at the fitted step vertex is bounded and contains the
whole inward part of each ray through one of its points. Every physical copy supplied
by the fitted partition lies in the step domain. -/
theorem stokesStepCornerCell_geometry :
    let K := EuclideanSpace.rect 0 1 0 1
    Bornology.IsBounded (K : Set V) ∧
    (∀ x ∈ (K : Set V), ∀ t : ℝ, 0 < t → t ≤ 1 → t • x ∈ (K : Set V)) ∧
    (∀ m : ℕ, 0 < m → stokesStepWidth m • (K : Set V) ⊆ stepDomain) := by
  refine ⟨Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _),
    ?_, ?_⟩
  · intro x hx t ht ht₁
    rw [EuclideanSpace.mem_rect] at hx
    rw [EuclideanSpace.mem_rect]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_pos ht hx.1, (mul_le_of_le_one_left hx.1.le ht₁).trans_lt hx.2.1,
      mul_pos ht hx.2.2.1, (mul_le_of_le_one_left hx.2.2.1.le ht₁).trans_lt hx.2.2.2⟩
  · intro m hm
    obtain ⟨c, _, _, hc⟩ := stokesStepCornerCell_eq_dilate hm
    rw [← hc]
    exact (stokesStepPartition hm).cell_le c

/-- The physical widths on the fitted step converge to zero through positive values. -/
theorem stokesStepWidth_tendsto_zero_right :
    Tendsto stokesStepWidth atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < (n : ℝ)⁻¹
    positivity

local notation "StepΩ" => Opens.mk stepDomain isOpen_stepDomain
local notation "K₀" => EuclideanSpace.rect 0 1 0 1

/-- Conditional velocity energy lower bound for Example 3.1.2 on the actual fitted
Cartesian family. It suffices to have a nonzero singular coefficient in one
velocity component and an energy-small normalized remainder on the corner square. -/
theorem remark_3_10_step_approximation_lower {U : Opens V} (hKU : K₀ ≤ U) (k : ℕ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {s : V → ℝ} (hs : ContDiffOn ℝ 1 s U)
    (hcone : ∀ t : ℝ, 0 < t → MapsTo (t • ·) (U : Set V) U)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ (U : Set V), s (t • x) = t ^ α * s x)
    (S : SobolevEuclidean 2 1 2 K₀) (hS : fn S =ᵐ[μ[K₀]] s)
    {x₀ : V} (hx₀ : x₀ ∈ (K₀ : Set V)) (hs₀ : s x₀ ≠ 0)
    (u : StokesVelocity StepΩ) (j : Fin 2) {a : ℝ} (ha : a ≠ 0)
    (r : ℕ → SobolevEuclidean 2 1 2 K₀) (hr : Tendsto (fun m ↦ gradNorm (r m)) atTop (𝓝 0))
    (hexp : ∀ᶠ m in atTop,
      (fun x ↦ fn (u j) (stokesStepWidth m • x)) =ᵐ[μ[K₀]]
        (fun x ↦ stokesStepWidth m ^ α * (a * fn S x + fn (r m) x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℕ → StokesVelocity StepΩ,
      (∀ᶠ m in atTop, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
        fn (v m j) =ᵐ[μ[stokesStepWidth m • (K₀ : Set V)]]
          fun x ↦ evalBasis b q.1 ((stokesStepWidth m)⁻¹ • x)) →
      (∀ᶠ m in atTop, c * stokesStepWidth m ^ α ≤
        Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) ∧
      ¬ (fun m ↦ Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) =O[atTop]
        stokesStepWidth := by
  obtain ⟨hB, hR, hK⟩ := stokesStepCornerCell_geometry
  have hcell : ∀ᶠ m in atTop, stokesStepWidth m • (K₀ : Set V) ⊆ (StepΩ : Set V) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun m hm ↦ hK m hm
  obtain ⟨c, hc, hlower⟩ := remark_3_10_homogeneous_mode_approximation_lower
    hB hKU k hα₀ hα₁ hs hcone hhom S hS hs₀ (hR x₀ hx₀) stokesStepWidth_tendsto_zero_right
    hcell (u j) ha r hr hexp
  refine ⟨c, hc, fun v hv ↦ ?_⟩
  obtain ⟨he, hnot⟩ := hlower (fun m ↦ v m j) hv
  have hcomp (m : ℕ) : gradNorm (u j - v m j) ≤
      Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m)) := by
    let e := u - v m
    change gradNorm (e j) ≤ Real.sqrt (stokesVelocityForm StepΩ e e)
    rw [stokesVelocityForm_apply]
    simp_rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    calc
      _ = Real.sqrt (gradNorm (e j) ^ 2) := (Real.sqrt_sq (gradNorm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (gradNorm (e i)))
        (Finset.mem_univ j))
  refine ⟨he.mono fun m hm ↦ hm.trans (hcomp m), ?_⟩
  intro hO
  have hOcomp : (fun m ↦ gradNorm (u j - v m j)) =O[atTop]
      fun m ↦ Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_of_nonneg (gradNorm_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact hcomp m
  exact hnot (hOcomp.trans hO)

end

end ElmanSilvesterWathen.Chapter03
