/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.Regularity
import Numlib.Analysis.Sobolev.Embedding
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01

/-!
# Elman, Silvester and Wathen, Chapter 6: Interior regularity for constant-wind convection–diffusion

A local $H^1$ weak solution of the homogeneous equation (6.1) with constant wind has a smooth
representative that satisfies the physical differential equation in the interior. The result applies
on the open square of Example 6.1.3. This material accompanies Chapter 6 of [elman2014finite].
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Laplacian

namespace ElmanSilvesterWathen.Chapter06

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {ε : ℝ} {b : FlowSpace n}
  {u : FlowSpace n → ℝ} {w : Fin n → FlowSpace n → ℝ}

local notation "V" => FlowSpace n
local notation "e" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
local notation "β" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- For positive diffusivity and constant wind, the homogeneous test equation for (6.1)
upgrades local $H^1$ regularity to local $H^m$ for every natural $m$. -/
theorem memSobolevMultiIndexLoc_of_constantWind_test (hε : 0 < ε)
    (hu : MemSobolevMultiIndexLoc β u 1 2 Ω volume)
    (hw : ∀ i, HasWeakIteratedLineDerivOn ![e i] u (w i) Ω volume)
    (heq : ∀ φ : 𝓓(Ω, ℝ),
      ε * (∫ x in (Ω : Set V), ∑ i, w i x * fderiv ℝ φ x (e i)) +
      (∫ x in (Ω : Set V), (∑ i, b i * w i x) * φ x) = 0) :
    ∀ m : ℕ, MemSobolevMultiIndexLoc β u m 2 Ω volume := by
  let f : V → ℝ := fun x ↦ -ε⁻¹ * (∑ i, b i * w i x)
  have hf_test (φ : 𝓓(Ω, ℝ)) :
      (∫ x in (Ω : Set V), ∑ i, w i x * fderiv ℝ φ x (e i)) =
      ∫ x in (Ω : Set V), f x * φ x := by
    apply (mul_right_inj' (ne_of_gt hε)).mp
    rw [eq_neg_of_add_eq_zero_left (heq φ)]
    change -(∫ x in (Ω : Set V), (∑ i, b i * w i x) * φ x) =
      ε * ∫ x in (Ω : Set V), (-ε⁻¹ * (∑ i, b i * w i x)) * φ x
    simp_rw [mul_assoc, integral_const_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ (ne_of_gt hε),
      neg_mul, one_mul]
  have hstep (m : ℕ) (hm : MemSobolevMultiIndexLoc β u (m + 1) 2 Ω volume) :
      MemSobolevMultiIndexLoc β u (m + 2) 2 Ω volume := by
    have hwi (i : Fin n) : MemSobolevMultiIndexLoc β (w i) m 2 Ω volume :=
      hm.memSobolevMultiIndexLoc_weakDeriv (i := i) (by
        rw [EuclideanSpace.basisFun_toBasis_apply]
        exact hw i)
    have hf : MemSobolevMultiIndexLoc β f m 2 Ω volume := by
      intro U hUc hUΩ
      have hs := MemSobolevMultiIndex.finset_sum Finset.univ
        (f := fun i : Fin n ↦ b i • w i)
        (fun i _ ↦ (hwi i U hUc hUΩ).const_smul (b i))
      refine (hs.const_smul (-ε⁻¹)).congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [f, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact Elliptic.regularity_interior_higher m hu hw hf hf_test
  have hall (m : ℕ) : MemSobolevMultiIndexLoc β u (m + 1) 2 Ω volume := by
    induction m with
    | zero => exact hu
    | succ m ih => exact hstep m ih
  exact fun m ↦ (hall m).mono_order (Nat.le_succ m)

private theorem classicalConvection_const_eq_sum (b : V) (v : V → ℝ) (x : V) :
    classicalConvection (fun _ ↦ b) v x = ∑ i, b i * fderiv ℝ v x (e i) := by
  rw [classicalConvection, real_inner_comm, inner_gradient_left]
  have hb : ∑ i : Fin n, b i • e i = b := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr b
  conv_lhs => rw [← hb]
  simp [map_sum, smul_eq_mul]

private theorem integral_neg_laplacian_mul_test {v : V → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set V), ∑ i, fderiv ℝ v x (e i) * fderiv ℝ φ x (e i)) =
      ∫ x in (Ω : Set V), -Δ v x * φ x := by
  let D (i : Fin n) (x : V) := fderiv ℝ v x (e i)
  have hD (i : Fin n) : ContDiffOn ℝ 1 (D i) Ω :=
    (hv.fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply contDiffOn_const
  have hI (i : Fin n) : IntegrableOn (fun x ↦ fderiv ℝ (D i) x (e i) * φ x) Ω volume :=
    integrable_mul_testFunction
      (((hD i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const) φ
  have hibp (i : Fin n) :
      (∫ x in (Ω : Set V), D i x * fderiv ℝ φ x (e i)) =
        -(∫ x in (Ω : Set V), fderiv ℝ (D i) x (e i) * φ x) := by
    have h := ((hD i).hasWeakIteratedLineDerivOn_single Ω i).integral_smul_eq φ
    simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, pow_one,
      neg_one_mul, mul_comm] using h
  have hI' (i : Fin n) : IntegrableOn (fun x ↦ D i x * fderiv ℝ φ x (e i)) Ω volume :=
    integrable_mul_testFunction (hD i).continuousOn (φ.fderivApply (e i))
  change (∫ x in (Ω : Set V), ∑ i, D i x * fderiv ℝ φ x (e i)) = _
  rw [integral_finsetSum _ (fun i _ ↦ hI' i)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hI i), ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv Ω hv hx, ← Finset.sum_mul, neg_mul]

/-- A local $H^1$ solution of the homogeneous constant-wind weak equation for (6.1) agrees
almost everywhere with a smooth function solving the physical equation at every interior point.
The given weak coordinate derivatives agree almost everywhere with those of the representative. -/
theorem exists_contDiffOn_convectionDiffusionOperator_eq_zero_of_constantWind_test
    (hε : 0 < ε) (hu : MemSobolevMultiIndexLoc β u 1 2 Ω volume)
    (hw : ∀ i, HasWeakIteratedLineDerivOn ![e i] u (w i) Ω volume)
    (heq : ∀ φ : 𝓓(Ω, ℝ),
      ε * (∫ x in (Ω : Set V), ∑ i, w i x * fderiv ℝ φ x (e i)) +
      (∫ x in (Ω : Set V), (∑ i, b i * w i x) * φ x) = 0) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict (Ω : Set V)] v ∧
      (∀ x ∈ Ω, convectionDiffusionOperator ε (fun _ ↦ b) v x = 0) ∧
      ∀ i, w i =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ fderiv ℝ v x (e i) := by
  obtain ⟨v, hvs, huv⟩ := MemSobolevMultiIndexLoc.exists_contDiffOn
    (memSobolevMultiIndexLoc_of_constantWind_test hε hu hw heq)
  have hv₁ : ContDiffOn ℝ 1 v Ω := hvs.of_le (by simp)
  have hv₂ : ContDiffOn ℝ 2 v Ω := hvs.of_le (by simp)
  have hwv (i : Fin n) : w i =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ fderiv ℝ v x (e i) :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2
      (((hw i).congr_ae huv (Filter.EventuallyEq.refl _ _)).ae_eq
        (hv₁.hasWeakIteratedLineDerivOn_single Ω i))
  refine ⟨v, hvs, huv, ?_, hwv⟩
  let C := classicalConvection (fun _ ↦ b) v
  let L := convectionDiffusionOperator ε (fun _ ↦ b) v
  have hC : ContinuousOn C Ω := by
    rw [show C = fun x ↦ fderiv ℝ v x b from
      funext fun x ↦ by
        dsimp only [C]
        rw [classicalConvection, real_inner_comm, inner_gradient_left]]
    exact (hv₁.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have hΔ := Elliptic.continuousOn_laplacian Ω hv₂
  have hL : ContinuousOn L Ω := (continuousOn_const.mul hΔ).add hC
  have htest (φ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set V), L x * φ x) = 0 := by
    have hgrad := (Filter.eventually_all.2 hwv)
    have hdiff :
        (∫ x in (Ω : Set V), ∑ i, w i x * fderiv ℝ φ x (e i)) =
          ∫ x in (Ω : Set V), -Δ v x * φ x := by
      refine (integral_congr_ae (hgrad.mono fun x hx ↦ ?_)).trans
        (integral_neg_laplacian_mul_test hv₂ φ)
      simp only [hx]
    have hdrift :
        (∫ x in (Ω : Set V), (∑ i, b i * w i x) * φ x) =
          ∫ x in (Ω : Set V), C x * φ x := by
      refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
      simp only [C, classicalConvection_const_eq_sum, hx]
    have h := heq φ
    rw [hdiff, hdrift] at h
    have hsplit : (fun x ↦ L x * φ x) =
        fun x ↦ ε * (-Δ v x * φ x) + C x * φ x := by
      ext x
      dsimp only [L, C, convectionDiffusionOperator]
      ring
    have hI : Integrable (fun x : V ↦ ε * (-Δ v x * φ x))
        (volume.restrict (Ω : Set V)) := (integrable_mul_testFunction hΔ.neg φ).const_mul ε
    rw [hsplit, integral_add hI (integrable_mul_testFunction hC φ), integral_const_mul]
    exact h
  have hzero : L =ᵐ[volume.restrict (Ω : Set V)] 0 := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).2
      (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hL.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet) ?_)
    intro g hg hgc hgs
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set V))
      (fun x hx ↦ by rw [← show φ x = g x from rfl, φ.eq_zero_of_notMem hx, zero_smul])]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (htest φ)
    change g x * L x = L x * g x
    exact mul_comm _ _
  exact Measure.eqOn_open_of_ae_eq hzero Ω.isOpen hL continuousOn_const

end ElmanSilvesterWathen.Chapter06
