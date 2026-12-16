/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Optimization.LineSearch.BouligandQuadratic
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.OrthantStationarity

/-!
# Constrained Levenberg–Marquardt Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, §9.1.8, pp. 849–850.
We take the starting point to be feasible, as required by the definition of the
algorithm's constrained subproblem. The regularization acts on the scalar merit values.
-/

open Complementarity Filter InnerProductSpace Metric Optimization LineSearch Set Topology
open scoped InnerProductSpace

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => nonnegOrthant (Fin n)
local notation "θ" => fischerBurmeisterMerit

/-- The quadratic operator of (9.1.60). -/
noncomputable def quadratic_9_1_60 (H : E →L[ℝ] E) (r : ℝ) : E →L[ℝ] E :=
  H.adjoint * H + r • 1

private theorem inner_quadratic_9_1_60 (H : E →L[ℝ] E) (r : ℝ) (v : E) :
    inner ℝ (quadratic_9_1_60 H r v) v = ‖H v‖ ^ 2 + r * ‖v‖ ^ 2 := by
  simp only [quadratic_9_1_60, add_apply, mul_apply_eq_comp,
    smul_apply, one_apply_eq_self, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Algorithm 9.1.42. A selected FB model determines a minimizing constrained
quadratic direction. The unit sufficient-decrease test precedes dyadic Armijo. -/
structure algorithm_9_1_42 (F : E → E) (T : E → Set (E →L[ℝ] E))
    (ρ : ℝ → ℝ) (γ : ℝ) (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop where
  feasible : ∀ k, x k ∈ K
  nonstationary : ∀ k, ¬ equation_9_1_53_stationary F (x k)
  model : ∀ k, H k ∈ T (x k)
  direction : ∀ k, DirectionalQuadraticMinimizer (fderiv ℝ (θ F) (x k))
    (quadratic_9_1_60 (H k) (ρ (θ F (x k)))) K (x k) (d k)
  step : ∀ k, if θ F (x k + d k) ≤ γ * θ F (x k) then i k = 0
    else IsDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem orthant_dini_iff {f : E → ℝ} {a : E} (ha : a ∈ K)
    (hf : ContDiffAt ℝ 1 f a) :
    IsDiniStationary f K a ↔ IsNonlinearSolution (gradient f) a := by
  have hD := (hf.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
  have hC : Convex ℝ K := (Complementarity.nonnegOrthantCone (Fin n)).convex
  have hcone : ConvexAnalysis.IsCone K := fun r hr x hx ↦
    mem_nonnegOrthant_iff.mpr fun j ↦ mul_nonneg hr.le (hx j)
  have hzero : (0 : E) ∈ K := mem_nonnegOrthant_iff.mpr (by simp)
  rw [isDiniStationary_iff_bouligand_nonneg hC ha hD]
  change (∀ d ∈ feasibleSteps K a, 0 ≤ fderiv ℝ f a d) ↔ IsSolution K (gradient f) a
  rw [← isVariationalInequalitySolution_iff hcone hzero,
    isVariationalInequalitySolution_zero_zero_iff]
  simp only [ha, true_and, ← inner_gradient_left, mem_feasibleSteps]
  constructor
  · intro h y hy
    exact h (y - a) (by simpa only [add_sub_cancel] using hy)
  · intro h d hd
    simpa only [add_sub_cancel_left] using h (a + d) hd

/-- Theorem 9.1.43(a). Every accumulation point of the constrained LM
Fischer–Burmeister line search is constrained stationary. -/
theorem theorem_9_1_43_a {Ω : Set E} {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {ρ : ℝ → ℝ} {γ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hρc : ContinuousOn ρ (Ici 0)) (hρ0 : ρ 0 = 0) (hρ : ∀ t > 0, 0 < ρ t)
    (hγ : γ ∈ Ioo 0 1) (h : algorithm_9_1_42 F T ρ γ x d H i)
    {a : E} (ha : MapClusterPt a atTop x)
    (hT : Newton.IsLinearApproximationAt (fischerBurmeisterResidual F) T a) :
    equation_9_1_53_stationary F a := by
  let M k := quadratic_9_1_60 (H k) (ρ (θ F (x k)))
  have hθ (z : E) (hz : z ∈ K) : ContDiffAt ℝ 1 (θ F) z :=
    contDiffAt_fischerBurmeisterMerit (hF.contDiffAt (hΩ.mem_nhds (hKΩ hz)))
  have hKcl : IsClosed K := Complementarity.InteriorPoint.isClosed_nonnegOrthant
  have hKcv : Convex ℝ K := (Complementarity.nonnegOrthantCone (Fin n)).convex
  have hθn (z : E) : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  have hρn (z : E) : 0 ≤ ρ (θ F z) := by
    rcases (hθn z).eq_or_lt with hz | hz
    · rw [← hz, hρ0]
    · exact (hρ _ hz).le
  have hQ (k : ℕ) (v : E) : 0 ≤ inner ℝ (M k v) v := by
    rw [inner_quadratic_9_1_60]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (hρn _) (sq_nonneg _))
  have hBoule (z : E) (hz : z ∈ K) :
      bouligandDerivative (θ F) z = fderiv ℝ (θ F) z :=
    ((hθ z hz).hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
      |>.bouligandDerivative_eq
  have hdesc (k : ℕ) : fderiv ℝ (θ F) (x k) (d k) < 0 :=
    (h.direction k).bouligand_neg hKcv (h.feasible k)
      ((hθ _ (h.feasible k)).hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
      (hQ k) (fun hn ↦ h.nonstationary k
        ((orthant_dini_iff (h.feasible k) (hθ _ (h.feasible k))).mp hn))
  have hanti : Antitone (θ F ∘ x) := by
    apply antitone_nat_of_succ_le
    intro k
    change θ F (x (k + 1)) ≤ θ F (x k)
    have hk := h.step k
    rw [h.next]
    split at hk
    · rename_i htest
      rw [hk, dyadicStep, pow_zero, one_smul]
      exact htest.trans (mul_le_of_le_one_left (hθn _) hγ.2.le)
    · exact hk.1.trans (sub_le_self _ (by
        exact mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le) (neg_nonneg.mpr (hdesc k).le)))
  obtain ⟨κ, hκ, hxκ⟩ := ha.tendsto_subseq
  have haK : a ∈ K := hKcl.mem_of_tendsto hxκ (Eventually.of_forall fun k ↦ h.feasible (κ k))
  by_cases hθa : θ F a = 0
  · have hRa : fischerBurmeisterResidual F a = 0 := by
      unfold fischerBurmeisterMerit at hθa
      exact norm_eq_zero.mp (by nlinarith only [hθa])
    have hg := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      ((hF.contDiffAt (hΩ.mem_nhds (hKΩ haK))).differentiableAt one_ne_zero) hRa
    exact isNonlinearSolution_iff.mpr fun j ↦ ⟨haK j, by simp [hg], by simp [hg]⟩
  have hθapos : 0 < θ F a := lt_of_le_of_ne (hθn _) (Ne.symm hθa)
  let L := ⨅ k, θ F (x k)
  have hL : Tendsto (θ F ∘ x) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hθn _⟩
  have hθκ := (hθ a haK).continuousAt.tendsto.comp hxκ
  have hLa : L = θ F a := tendsto_nhds_unique (hL.comp hκ.tendsto_atTop) hθκ
  have hLgap := (hL.comp (tendsto_add_atTop_nat 1)).sub (hL.const_mul γ)
  have hLp : 0 < L - γ * L := by
    rw [hLa]
    nlinarith only [mul_pos (sub_pos.mpr hγ.2) hθapos]
  have hfail : ∀ᶠ k in atTop, ¬ θ F (x k + d k) ≤ γ * θ F (x k) := by
    filter_upwards [hLgap.eventually (lt_mem_nhds hLp)] with k hk htest
    have hzero := h.step k
    rw [ite_eq_left htest] at hzero
    have hnext := h.next k
    rw [hzero, dyadicStep, pow_zero, one_smul] at hnext
    rw [← hnext] at htest
    exact (sub_pos.mp hk).not_ge htest
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfail
  let u k := x (k + N)
  let v k := d (k + N)
  let j k := i (k + N)
  let A k := M (k + N)
  have hrun : BouligandQuadraticArmijoRun (θ F) K A γ u v j := by
    refine ⟨⟨fun k ↦ h.feasible _, ?_, fun k ↦ (h.direction (k + N)).1, ?_, ?_⟩, ?_⟩
    · intro k hk
      exact h.nonstationary _ ((orthant_dini_iff (h.feasible _) (hθ _ (h.feasible _))).mp hk)
    · intro k
      rw [hBoule _ (h.feasible _)]
      have hstep := h.step (k + N)
      rw [ite_eq_right (hN (k + N) (by omega))] at hstep
      exact hstep
    · intro k
      simpa only [u, v, j, show ∀ k : ℕ, k + 1 + N = k + N + 1 by omega] using h.next (k + N)
    · intro k
      rw [hBoule _ (h.feasible _)]
      exact h.direction (k + N)
  obtain ⟨C, hC, hHC⟩ := hT.eventually_norm_le_models
  let r := ρ (θ F a)
  have hr : 0 < r := hρ _ hθapos
  have hrκ : Tendsto (fun k ↦ ρ (θ F (x (κ k)))) atTop (𝓝 r) :=
    (hρc.continuousWithinAt (show θ F a ∈ Ici 0 from hθn _)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθκ
        (Eventually.of_forall fun k ↦ hθn _))
  have hlimBounds : ∀ᶠ k in atTop, r / 2 < ρ (θ F (x (κ k))) ∧
      ρ (θ F (x (κ k))) < r + 1 ∧ ‖H (κ k)‖ ≤ C := by
    filter_upwards [hrκ.eventually (Ioo_mem_nhds (show r / 2 < r by linarith)
      (lt_add_one r)), hxκ.eventually hHC] with k hk hb
    exact ⟨hk.1, hk.2, hb _ (h.model _)⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hlimBounds
  let χ k := κ (k + max N J) - N
  have hχid (k : ℕ) : χ k + N = κ (k + max N J) :=
    Nat.sub_add_cancel ((le_max_left N J).trans
      ((Nat.le_add_left _ _).trans (hκ.id_le _)))
  have hχ : StrictMono χ := by
    intro k l hkl
    have hh := hκ (Nat.add_lt_add_right hkl (max N J))
    rw [← hχid, ← hχid] at hh
    exact Nat.lt_of_add_lt_add_right hh
  have huχ : Tendsto (u ∘ χ) atTop (𝓝 a) := by
    refine (hxκ.comp (tendsto_add_atTop_nat (max N J))).congr fun k ↦ ?_
    change x (κ (k + max N J)) = x (χ k + N)
    rw [hχid]
  apply (orthant_dini_iff haK (hθ a haK)).mp
  refine hrun.isDiniStationary_of_tendsto hKcl hKcv hγ
    (fun z hz ↦ (hθ z hz).bouligandDifferentiableAt one_ne_zero) (fun k ↦ hQ (k + N))
    hχ huχ ((hθ a haK).hasStrictFDerivAt_fderiv one_ne_zero) (half_pos hr)
    (C := C ^ 2 + r + 1) ?_
  intro k z
  have hb := hJ (k + max N J) ((le_max_right N J).trans (Nat.le_add_left _ _))
  unfold A M
  rw [hχid, inner_quadratic_9_1_60]
  have hn : ‖H (κ (k + max N J)) z‖ ≤ C * ‖z‖ :=
    ((H _).le_opNorm z).trans (mul_le_mul_of_nonneg_right hb.2.2 (norm_nonneg z))
  have hns := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow] at hns
  constructor
  · nlinarith only [sq_nonneg ‖H (κ (k + max N J)) z‖,
      mul_le_mul_of_nonneg_right hb.1.le (sq_nonneg ‖z‖)]
  · nlinarith only [hns, mul_le_mul_of_nonneg_right hb.2.1.le (sq_nonneg ‖z‖)]

end FacchineiPang.Chapter09
