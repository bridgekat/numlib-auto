/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.MaximumPrinciple
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-!
# Elman, Silvester and Wathen, Chapter 11: Maximum principle for stationary cavity heat transport

The stationary heat equation (11.12) of [elman2014finite] preserves constant bounds on the hot and
cold wall traces. The thermal test space imposes insulation on the complementary walls as a natural
boundary condition. A bounded Stampacchia truncation gives an admissible test whose transport term
is the integral of the wind against the gradient of a primitive. The no-slip trace and weak
incompressibility cancel this integral by Green's identity.

## Main results

* `ElmanSilvesterWathen.Chapter11.rectangularCavity_temperature_maximumPrinciple` transfers any
  constant bounds on the essential wall trace to the stationary temperature.
* `ElmanSilvesterWathen.Chapter11.rectangularCavity_lateralTemperature_bounds` gives the bound
  $[-1/2,1/2]$ for the limiting lateral wall datum.
-/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

-- The bounded truncation has a Lipschitz primitive.
private def boundedTruncation (s : ℝ) : ℝ := 1 - Real.exp (-stampacchiaTruncation s)

private theorem boundedTruncation_deriv (s : ℝ) :
    deriv boundedTruncation s = Real.exp (-stampacchiaTruncation s) *
      deriv stampacchiaTruncation s := by
  have h := ((hasDerivAt_stampacchiaTruncation s).neg.exp).const_sub 1
  rw [deriv_stampacchiaTruncation]
  change deriv (fun t ↦ 1 - Real.exp (-stampacchiaTruncation t)) s = _
  simpa only [Pi.neg_apply, mul_neg, neg_neg] using h.deriv

private theorem boundedTruncation_le_one (s : ℝ) : boundedTruncation s ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

private theorem isStampacchiaTruncation_boundedTruncation :
    IsStampacchiaTruncation boundedTruncation 1 := by
  have h := isStampacchiaTruncation_stampacchiaTruncation
  have hderiv (s : ℝ) : 0 ≤ deriv boundedTruncation s := by
    rw [boundedTruncation_deriv]
    exact mul_nonneg (Real.exp_pos _).le (h.deriv_nonneg s)
  refine ⟨contDiff_const.sub (Real.contDiff_exp.comp h.contDiff.neg), ?_, hderiv, ?_, ?_⟩
  · intro s
    rw [abs_of_nonneg (hderiv s), boundedTruncation_deriv]
    calc
      _ ≤ 1 * deriv stampacchiaTruncation s :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg s)))
          (h.deriv_nonneg s)
      _ ≤ 1 := by simpa only [one_mul, abs_of_nonneg (h.deriv_nonneg s)] using h.abs_deriv_le s
  · intro s hs
    simp [boundedTruncation, h.eq_zero_of_nonpos s hs]
  · intro s hs
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (h.pos_of_pos s hs)))

private theorem temperatureConvection_eq_zero_of_primitive
    {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω} (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) {u : StokesVelocity Ω}
    (hu : stokesBoundaryTrace Ω T univ u = 0) (hdiv : stokesDivergence Ω u = 0)
    {θ v P : BoussinesqTemperature Ω}
    (hP : ∀ i : Fin d, (weakDeriv P (MultiIndexLE.single i) : FlowSpace d → ℝ)
      =ᵐ[volume.restrict (Ω : Set (FlowSpace d))]
        fun x ↦ weakDeriv θ (MultiIndexLE.single i) x * fn v x) :
    boussinesqTemperatureConvection Ω E u θ v = 0 := by
  have hGreen (i : Fin d) :
      ⟪weakDeriv (u i) (MultiIndexLE.single i), weakDeriv P 0⟫_ℝ +
        (∫ x in (Ω : Set (FlowSpace d)), fn (u i) x * weakDeriv P (MultiIndexLE.single i) x) =
          0 := by
    rw [L2.inner_eq_integral_mul]
    refine (T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top (u i) P i).trans
      (integral_eq_zero_of_ae ?_)
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp ((stokesFullTrace_eq_zero_iff Ω T u).mp hu i)]
      with x hx
    change T.traceL 2 ENNReal.ofNat_ne_top (u i) x = 0 at hx
    simp only [hx, zero_mul, Pi.zero_apply]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun i _ ↦ hGreen i)
  rw [Finset.sum_add_distrib, ← sum_inner, ← stokesDivergence_apply, hdiv, inner_zero_left,
    zero_add, Finset.sum_const_zero] at hsum
  rw [boussinesqTemperatureConvection_apply, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [hP i] with x hx
  rw [hx, mul_assoc]

private theorem truncation_dirichletForm_self_le {d : ℕ} {Ω : Opens (FlowSpace d)}
    {θ v : BoussinesqTemperature Ω} {K : ℝ} {G : ℝ → ℝ} (hG : IsStampacchiaTruncation G 1)
    (hv : fn v =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] fun x ↦ G (fn θ x - K)) :
    Elliptic.dirichletForm Ω v v ≤ Elliptic.dirichletForm Ω θ v := by
  rw [Elliptic.dirichletForm_apply_inner, Elliptic.dirichletForm_apply_inner]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  refine integral_mono_ae
    ((Lp.memLp (weakDeriv v (MultiIndexLE.single i))).integrable_mul
      (Lp.memLp (weakDeriv v (MultiIndexLE.single i))))
    ((Lp.memLp (weakDeriv θ (MultiIndexLE.single i))).integrable_mul
      (Lp.memLp (weakDeriv v (MultiIndexLE.single i)))) ?_
  filter_upwards [Elliptic.weakDeriv_single_ae_eq_of_fn_ae_eq_truncation hG hv i] with x hx
  have h₀ := hG.deriv_nonneg (fn θ x - K)
  have h₁ := (abs_le.mp (hG.abs_deriv_le (fn θ x - K))).2
  have hsq : deriv G (fn θ x - K) ^ 2 ≤ deriv G (fn θ x - K) := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right h₁ h₀
  rw [hx]
  calc
    _ = deriv G (fn θ x - K) ^ 2 * weakDeriv θ (MultiIndexLE.single i) x ^ 2 := by ring
    _ ≤ deriv G (fn θ x - K) * weakDeriv θ (MultiIndexLE.single i) x ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = _ := by ring

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "Ω" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "E" => cavityL4Embedding hL hH
local notation "X" => StokesVelocity Ω
local notation "Y" => BoussinesqTemperature Ω
local notation "μ" => volume.restrict (Ω : Set (FlowSpace 2))
local notation "Γ" => cavityThermalDirichlet L H
local notation "γ" => cavityTemperatureTrace hL hH
local notation "σ" => BoundaryData.σ B

private theorem rectangularCavity_temperature_le (heating : CavityHeating) {ε K : ℝ}
    (hε : 0 < ε) {u : X} {θ : Y}
    (hu : u ∈ cavityVelocityTests hL hH) (hdiv : stokesDivergence Ω u = 0)
    (htrace : ∀ᵐ x ∂(σ).restrict (Γ heating), γ heating θ x ≤ K)
    (hheat : ∀ s : cavityTemperatureTests hL hH heating,
      ε * Elliptic.dirichletForm Ω θ s + boussinesqTemperatureConvection Ω E u θ s = 0) :
    ∀ᵐ x ∂μ, fn θ x ≤ K := by
  let G := boundedTruncation
  have hG : IsStampacchiaTruncation G 1 := isStampacchiaTruncation_boundedTruncation
  obtain ⟨v, hv⟩ := Elliptic.exists_truncation_elem hG θ (K' := K)
    (Or.inl (B).isBounded.measure_lt_top.ne)
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω :=
    IsSobolevExtensionDomain.hasSmoothDensity
      ((rectangularCavity_isSobolevExtensionDomainAll hL hH).isSobolevExtensionDomain 2)
      ENNReal.ofNat_ne_top
  have hvTest : v ∈ cavityTemperatureTests hL hH heating := by
    change γ heating v = 0
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hcomp := (T).traceL_ae_eq_comp ENNReal.ofNat_ne_top hd (hG.contDiff_sub K)
      (hG.abs_deriv_sub_le K) hv
    filter_upwards [poissonBoundaryTrace_ae_eq T (Γ heating) v,
      ae_mono Measure.restrict_le_self hcomp, poissonBoundaryTrace_ae_eq T (Γ heating) θ,
      htrace] with x hvx hcx hθx hx
    change γ heating v x = 0
    change γ heating v x = (T).traceL 2 ENNReal.ofNat_ne_top v x at hvx
    change γ heating θ x = (T).traceL 2 ENNReal.ofNat_ne_top θ x at hθx
    rw [hvx, hcx, ← hθx]
    exact hG.eq_zero_of_nonpos _ (sub_nonpos.mpr hx)
  let F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, G (s - K)
  have hFd (t : ℝ) : HasDerivAt F (G (t - K)) t :=
    ((hG.contDiff_sub K).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hFd t).differentiableAt, by
      simpa only [funext (fun t ↦ (hFd t).deriv)] using (hG.contDiff_sub K).continuous⟩
  have hFb (t : ℝ) : |deriv F t| ≤ 1 := by
    rw [(hFd t).deriv, abs_of_nonneg (hG.nonneg _)]
    exact boundedTruncation_le_one _
  obtain ⟨P, hP⟩ := ((memSobolevMultiIndex θ).contDiff_comp (G := F) one_le_two hF
    (by simp [F]) hFb).exists_sobolevMultiIndex
  have hcancel : boussinesqTemperatureConvection Ω E u θ v = 0 := by
    apply temperatureConvection_eq_zero_of_primitive T E hu hdiv (P := P)
    intro i
    filter_upwards [weakDeriv_single_ae_eq_of_fn_ae_eq_comp hF hFb hP i, hv] with x hx hfx
    rw [hx, (hFd _).deriv, hfx, mul_comm]
  have hbalance := hheat ⟨v, hvTest⟩
  change ε * Elliptic.dirichletForm Ω θ v +
    boussinesqTemperatureConvection Ω E u θ v = 0 at hbalance
  rw [hcancel, add_zero] at hbalance
  have hdiff := (mul_eq_zero.mp hbalance).resolve_left hε.ne'
  have hzero := le_antisymm ((truncation_dirichletForm_self_le hG hv).trans_eq hdiff)
    (Elliptic.dirichletForm_self_nonneg Ω v)
  obtain ⟨C, -, -, hbound⟩ := rectangularCavity_H1Poincare hL hH heating
  have hnorm := hbound v hvTest
  rw [hzero, Real.sqrt_zero, mul_zero] at hnorm
  have hv₀ : v = 0 := norm_le_zero_iff.mp hnorm
  have hfv : fn v =ᵐ[μ] (0 : FlowSpace 2 → ℝ) := by
    rw [hv₀]
    exact fn_zero
  filter_upwards [hv, hfv] with x hx hx₀
  rw [hx₀, Pi.zero_apply] at hx
  exact le_of_not_gt fun h ↦ (hG.pos_of_pos _ (sub_pos.mpr h)).ne' hx.symm

/-- In a positive rectangular cavity, a stationary $H^1$ temperature with positive diffusion
lies almost everywhere between any constant bounds on its hot and cold arclength trace.
The $H^1$ wind has full no-slip trace and zero weak divergence. The homogeneous heat balance
uses tests with zero trace on the hot and cold walls and realizes insulation elsewhere. -/
theorem rectangularCavity_temperature_maximumPrinciple (heating : CavityHeating)
    {ε a b : ℝ} (hε : 0 < ε) {u : X} {θ : Y}
    (hu : u ∈ cavityVelocityTests hL hH) (hdiv : stokesDivergence Ω u = 0)
    (htrace : ∀ᵐ x ∂(σ).restrict (Γ heating), γ heating θ x ∈ Icc a b)
    (hheat : ∀ s : cavityTemperatureTests hL hH heating,
      ε * Elliptic.dirichletForm Ω θ s + boussinesqTemperatureConvection Ω E u θ s = 0) :
    ∀ᵐ x ∂μ, fn θ x ∈ Icc a b := by
  have hupper := rectangularCavity_temperature_le hL hH heating hε hu hdiv
    (htrace.mono fun _ hx ↦ hx.2) hheat
  have hnegTrace : ∀ᵐ x ∂(σ).restrict (Γ heating), γ heating (-θ) x ≤ -a := by
    rw [map_neg]
    filter_upwards [htrace, Lp.coeFn_neg (γ heating θ)] with x hx hn
    rw [hn, Pi.neg_apply]
    exact neg_le_neg hx.1
  have hnegHeat (s : cavityTemperatureTests hL hH heating) :
      ε * Elliptic.dirichletForm Ω (-θ) s + boussinesqTemperatureConvection Ω E u (-θ) s = 0 := by
    simpa only [map_neg, neg_apply, mul_neg, ← neg_add, neg_eq_zero]
      using hheat s
  have hlower := rectangularCavity_temperature_le hL hH heating hε hu hdiv hnegTrace hnegHeat
  filter_upwards [hupper, hlower, fn_neg θ] with x hx hy hn
  rw [hn, Pi.neg_apply, neg_le_neg_iff] at hy
  exact ⟨hy, hx⟩

/-- With a no-slip, solenoidal $H^1$ wind and positive thermal diffusion, a stationary
temperature for the limiting lateral wall datum of [elman2014finite] lies between $-1/2$
and $1/2$ Lebesgue-almost everywhere. -/
theorem rectangularCavity_lateralTemperature_bounds {ε : ℝ} (hε : 0 < ε)
    {u : X} {θ : Y} (hu : u ∈ cavityVelocityTests hL hH) (hdiv : stokesDivergence Ω u = 0)
    (htrace : θ ∈ cavityTemperatureTrial hL hH (heating := .lateral) (cavityLateralDatum hL hH))
    (hheat : ∀ s : cavityTemperatureTests hL hH .lateral,
      ε * Elliptic.dirichletForm Ω θ s + boussinesqTemperatureConvection Ω E u θ s = 0) :
    ∀ᵐ x ∂μ, fn θ x ∈ Icc (-(1 / 2)) (1 / 2) := by
  apply rectangularCavity_temperature_maximumPrinciple hL hH .lateral hε hu hdiv ?_ hheat
  change γ .lateral θ = cavityLateralDatum hL hH at htrace
  rw [htrace]
  change ∀ᵐ x ∂(rectangularCavityArclength L H).restrict
    (CavityWall.left.face L H ∪ CavityWall.right.face L H),
    cavityLateralDatum hL hH x ∈ Icc (-(1 / 2)) (1 / 2)
  rw [ae_restrict_union_eq, rectangularCavityArclength_restrict_face hL hH,
    rectangularCavityArclength_restrict_face hL hH]
  obtain ⟨hhot, hcold⟩ := cavityLateralDatum_wall_values hL hH
  exact ⟨hhot.mono fun x hx ↦ by rw [hx]; norm_num,
    hcold.mono fun x hx ↦ by rw [hx]; norm_num⟩

end

end ElmanSilvesterWathen.Chapter11
