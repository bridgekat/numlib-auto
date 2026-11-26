/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowAdjointWeight
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowConvectionRegularity

/-! # Variable Robin conjugation of the coordinate outlet adjoint

For a positive multiplier, the derivative of the multiplier combines with
the original wind in the adjoint boundary flux. A zero combined normal flux
replaces the Robin term by the natural boundary condition of mixed Poisson.
The resulting first- and zeroth-order terms are actual physical volume loads.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
private theorem robinWidth_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "hL" => robinWidth_pos
local notation "B" => rectangularCavityBoundaryData hL zero_lt_one
local notation "T" => rectangularCavity_traceFamily hL zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "N" => CavityWall.right.face (1 / 2) 1
local notation "Surf" => BoundaryData.σ B
local notation "Vol" => volume.restrict (D : Set V)
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "F" => poissonL2 D
local notation "V₂" => poissonVolumeValue
local notation "derived" => fun (u : H₁) i => weakDeriv u (MultiIndexLE.single i)
local notation "firstOrder" => (show 1 ≤ 2 by decide)

/-- The diffusive flux from multiplying the adjoint unknown by `m`, combined
with its advective flux. Its zero normal component is the Robin condition
`ε ∂ν log(m) + W · ν = 0` when the multiplier is positive. -/
def outflowRobinConjugateFlux (ε : ℝ) (m : V → ℝ) (W : V → V) (x : V) : V :=
  ε • gradient m x + m x • W x

/-- For a positive weight, the combined flux is the weight times the
prescribed logarithmic Robin expression in any normal direction. -/
theorem outflowRobinConjugateFlux_log (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) (W : V → V) (x ν : V) (hpos : 0 < m x) :
    ⟪outflowRobinConjugateFlux ε m W x, ν⟫_ℝ =
      m x * (ε * ⟪gradient (fun y => Real.log (m y)) x, ν⟫_ℝ + ⟪W x, ν⟫_ℝ) := by
  have hder := (hm.contDiff.differentiable (by norm_num) x).hasFDerivAt
  have hlog := (hder.log hpos.ne').fderiv
  rw [outflowRobinConjugateFlux, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, hlog, smul_apply, smul_eq_mul]
  field_simp

private theorem robinGradient_contDiff {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m) :
    ContDiff ℝ 1 (gradient m) := by
  rw [gradient_eq_toDualReal_symm]
  exact (InnerProductSpace.toDualReal V).symm.toContinuousLinearEquiv.contDiff.comp
    (hm.contDiff.fderiv_right (by norm_num))

private theorem robinFlux_contDiff (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) {W : V → V} (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (outflowRobinConjugateFlux ε m W) := by
  change ContDiff ℝ 1 (fun x => ε • gradient m x + m x • W x)
  exact ((contDiff_const : ContDiff ℝ 1 (fun _ : V => ε)).smul
    (robinGradient_contDiff hm)).add ((hm.of_le firstOrder).contDiff.smul hW)

private theorem robinDiffusionFlux_continuous (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) : Continuous (fun x => ε • gradient m x) :=
  (continuous_const : Continuous (fun _ : V => ε)).smul (robinGradient_contDiff hm).continuous

private theorem robinDivergence_memLp {J : V → V} (hJ : ContDiff ℝ 1 J) :
    MemLp (EuclideanSpace.div J) ⊤ Vol := by
  have hc : Continuous (EuclideanSpace.div J) := by
    unfold EuclideanSpace.div
    exact continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hJ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact hc.memLp_restrict_of_isCompact_closure (B).isBounded.isCompact_closure

private def robinDivergenceLoad {J : V → V} (hJ : ContDiff ℝ 1 J) : H₁ →L[ℝ] F :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL Vol ⊤ 2 2
    ((robinDivergence_memLp hJ).toLp (EuclideanSpace.div J))).comp V₂

private theorem robinDivergenceLoad_pair {J : V → V} (hJ : ContDiff ℝ 1 J) (u v : H₁) :
    ⟪robinDivergenceLoad hJ u, V₂ v⟫_ℝ =
      ∫ x, EuclideanSpace.div J x * fn u x * fn v x ∂Vol := by
  rw [poissonL2_inner]
  apply integral_congr_ae
  let d := (robinDivergence_memLp hJ).toLp (EuclideanSpace.div J)
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) d (V₂ u),
    (robinDivergence_memLp hJ).coeFn_toLp] with x hx hd
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 d (V₂ u)) x * fn v x = _
  rw [hx, show d x = EuclideanSpace.div J x from hd]
  rfl

/-- The first- and zeroth-order volume terms generated by the multiplier.
They are bounded as a single map from physical H¹ to physical volume L². -/
def outflowRobinConjugateLoad (ε : ℝ) {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    {W : V → V} (hW : ContDiff ℝ 1 W) : H₁ →L[ℝ] F :=
  let hJ := robinFlux_contDiff ε hm hW
  let hX : Continuous (fun x => ε • gradient m x) :=
    robinDiffusionFlux_continuous ε hm
  windDerivative D (closureWindLp B hJ.continuous.continuousOn) +
    windDerivative D (closureWindLp B hX.continuousOn) + robinDivergenceLoad hJ

private theorem robinMultiplier_mem {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m)
    {u : H₁} (hu : u ∈ K) : mulConstOffCompactL hm u ∈ K := by
  change poissonBoundaryTrace T Γ (mulConstOffCompactL hm u) = 0
  rw [outflowMultiplier_trace T (rectangularCavity_hasSmoothDensity hL zero_lt_one),
    show poissonBoundaryTrace T Γ u = 0 from hu, map_zero]

private theorem robinCombinedBoundary_zero {J : V → V}
    (hN : ∀ᵐ x ∂((Surf).restrict N), ⟪J x, (B).ν x⟫_ℝ = 0)
    (u v : H₁) (hv : v ∈ K) :
    (∫ x, ((T).traceL 2 ENNReal.ofNat_ne_top u) x *
      ((T).traceL 2 ENNReal.ofNat_ne_top v) x * ⟪J x, (B).ν x⟫_ℝ ∂Surf) = 0 := by
  let t := (T).traceL 2 ENNReal.ofNat_ne_top
  have hv' : poissonBoundaryTrace T Γ v = 0 := hv
  have htrace := (poissonBoundaryTrace_ae_eq T Γ v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv')
  have hΓ := measurableSet_rectangularOutflowEssential (1 / 2) 1
  have hNy : (Surf).restrict Γᶜ = (Surf).restrict N := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (B).ae_mem_frontier]
    rw [Measure.restrict_restrict hΓ.compl, Set.inter_comm, ← Set.sdiff_eq,
      Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL zero_lt_one)]
  have hside : ∀ᵐ x ∂((Surf).restrict Γᶜ), ⟪J x, (B).ν x⟫_ℝ = 0 := hNy ▸ hN
  have hzero : ∀ᵐ x ∂Surf, t v x = 0 ∨ ⟪J x, (B).ν x⟫_ℝ = 0 := by
    have hA := (ae_restrict_iff' hΓ).mp htrace
    have hB := (ae_restrict_iff' hΓ.compl).mp hside
    filter_upwards [hA, hB] with x hx hy
    exact (em (x ∈ Γ)).elim (fun hz => Or.inl (hx hz)) (fun hz => Or.inr (hy hz))
  have hz : (∫ _ : V, (0 : ℝ) ∂Surf) = 0 := integral_zero V ℝ
  exact (integral_congr_ae (hzero.mono fun x hx => by
    change t u x * t v x * ⟪J x, (B).ν x⟫_ℝ = 0
    rcases hx with h | h <;> simp [h])).trans hz

set_option maxHeartbeats 1500000 in
-- Integrate the product rule for each weak coordinate derivative.
private theorem robinWeakProduct (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) {W : V → V} (hW : ContDiff ℝ 1 W) (u v : H₁) :
    let M : H₁ →L[ℝ] H₁ := mulConstOffCompactL (hm.of_le firstOrder)
    let w := closureWindLp B hW.continuous.continuousOn
    let j := closureWindLp B (robinFlux_contDiff ε hm hW).continuous.continuousOn
    let k := closureWindLp B
      (robinDiffusionFlux_continuous ε hm).continuousOn
    convectionDiffusionForm D ε w v (M u) =
      ε * Elliptic.dirichletForm D u (M v) + convectionForm D j v u -
        convectionForm D k u v := by
  intro M w j k
  have hi (p q : H₁) : Integrable (fun x => ∑ i : Fin 2, derived p i x * derived q i x) Vol :=
    integrable_finsetSum _ fun i _ =>
      (Lp.memLp (derived p i)).integrable_mul (Lp.memLp (derived q i))
  have hc (b : Lp V ⊤ Vol) (p q : H₁) :
      Integrable (fun x => ⟪b x, gradFn p x⟫_ℝ * fn q x) Vol :=
    ((Lp.memLp (windDerivative D b p)).integrable_mul
      (Lp.memLp (V₂ q))).congr ((coeFn_windDerivative D b p).mul EventuallyEq.rfl)
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply,
    convectionForm_apply, convectionForm_apply, convectionForm_apply,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi v (M u)).const_mul ε) (hc w v (M u)),
    ← integral_add ((hi u (M v)).const_mul ε) (hc j v u)]
  have hsub := integral_sub (((hi u (M v)).const_mul ε).add (hc j v u)) (hc k u v)
  simp only [Pi.add_apply] at hsub
  rw [← hsub]
  apply integral_congr_ae
  filter_upwards [coeFn_closureWindLp B hW.continuous.continuousOn,
    coeFn_closureWindLp B (robinFlux_contDiff ε hm hW).continuous.continuousOn,
    coeFn_closureWindLp B
      (robinDiffusionFlux_continuous ε hm).continuousOn,
    fn_mulConstOffCompactL (hm.of_le firstOrder) u,
    ae_all_iff.2 (outflowMultiplier_weakDeriv (hm.of_le firstOrder) u),
    ae_all_iff.2 (outflowMultiplier_weakDeriv (hm.of_le firstOrder) v)]
    with x hxw hxj hxk hxu hgu hgv
  change ∀ i : Fin 2, derived (M u) i x =
    m x * derived u i x + fderiv ℝ m x (EuclideanSpace.single i 1) * fn u x at hgu
  change ∀ i : Fin 2, derived (M v) i x =
    m x * derived v i x + fderiv ℝ m x (EuclideanSpace.single i 1) * fn v x at hgv
  change ε * (∑ i : Fin 2, derived v i x * derived (M u) i x) +
    ⟪w x, gradFn v x⟫_ℝ * fn (M u) x =
    ε * (∑ i : Fin 2, derived u i x * derived (M v) i x) +
      ⟪j x, gradFn v x⟫_ℝ * fn u x - ⟪k x, gradFn u x⟫_ℝ * fn v x
  rw [show w x = W x from hxw, show j x = outflowRobinConjugateFlux ε m W x from hxj,
    show k x = ε • gradient m x from hxk, hxu, outflowRobinConjugateFlux]
  simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.real_inner_eq_sum,
    Fin.sum_univ_two, hgu, hgv, EuclideanSpace.gradient_apply, gradFn_apply]
  ring

set_option maxHeartbeats 800000 in
-- Combine the weak product identity with the Green identity for the conjugated flux.
/-- Sobolev weak Robin-to-Neumann conjugation on the physical half-square.
Green's identity cancels the actual outlet flux and retains its entire volume
divergence. The test function and the transformed unknown have zero traces
on the inlet and two walls. -/
theorem outflowHalfSquare_variableRobin_weak_conjugation (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) {W : V → V} (hW : ContDiff ℝ 1 W)
    (hout : ∀ᵐ x ∂((Surf).restrict N), ⟪outflowRobinConjugateFlux ε m W x, (B).ν x⟫_ℝ = 0)
    (u v : H₁) (hv : v ∈ K) :
    let M : H₁ →L[ℝ] H₁ := mulConstOffCompactL (hm.of_le firstOrder)
    let w := closureWindLp B hW.continuous.continuousOn
    convectionDiffusionForm D ε w v (M u) =
      ε * Elliptic.dirichletForm D u (M v) - ⟪outflowRobinConjugateLoad ε hm hW u, V₂ v⟫_ℝ := by
  intro M w
  let hJ := robinFlux_contDiff ε hm hW
  have hg := convectionForm_green B T (rectangularCavity_hasSmoothDensity hL zero_lt_one)
    hJ.continuous.continuousOn (hJ.contDiffOn.contDiffOnClosure (D).isOpen) u v
  rw [robinCombinedBoundary_zero hout u v hv, ← robinDivergenceLoad_pair hJ u v] at hg
  have he := robinWeakProduct ε hm hW u v
  dsimp only at he
  simp only [outflowRobinConjugateLoad, add_apply, inner_add_left]
  rw [← convectionForm_apply_inner, ← convectionForm_apply_inner]
  linarith only [he, hg]

set_option maxHeartbeats 1000000 in
-- The right-face normal trace is the first weak coordinate derivative.
private theorem robinPartialMultiplier {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    (u : H₂) :
    let M₁ : H₁ →L[ℝ] H₁ := mulConstOffCompactL (hm.of_le firstOrder)
    let M₂ : H₂ →L[ℝ] H₂ := mulConstOffCompactL hm
    let M' : H₁ →L[ℝ] H₁ := mulConstOffCompactL (hm.fderiv_apply (EuclideanSpace.single 0 1))
    let P : H₂ →L[ℝ] H₁ :=
      partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 D volume 0
    P (M₂ u) = M₁ (P u) + M' (poissonH2ToH1 u) := by
  intro M₁ M₂ M' P
  have hP (v : H₂) : fn (P v) = (derived (poissonH2ToH1 v) 0 : V → ℝ) := by
    change fn (partialDerivL ℝ _ 2 D volume 0 v) = _
    rw [partialDerivL_apply, fn_partialDeriv]
    rfl
  have hg := outflowMultiplier_weakDeriv (hm.of_le firstOrder) (poissonH2ToH1 u) 0
  rw [← outflowMultiplier_energy hm u, ← hP (M₂ u), ← hP u] at hg
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  filter_upwards [hg, fn_add (M₁ (P u)) (M' (poissonH2ToH1 u)),
    fn_mulConstOffCompactL (hm.of_le firstOrder) (P u),
    fn_mulConstOffCompactL (hm.fderiv_apply (EuclideanSpace.single 0 1)) (poissonH2ToH1 u)]
      with x hx hadd h₁ h₂
  rw [hx, hadd]
  change _ = fn (M₁ (P u)) x + fn (M' (poissonH2ToH1 u)) x
  rw [h₁, h₂]

set_option maxHeartbeats 1300000 in
-- Pass the weak product identity through the physical derivative and wall trace maps.
/-- The transformed homogeneous Neumann trace maps to the physical variable
Robin trace of the original adjoint unknown, almost everywhere on the outlet. -/
theorem outflowHalfSquare_variableRobin_trace (ε : ℝ) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 2 m) (W : V → V)
    (hout : ∀ᵐ x ∂((Surf).restrict N), ⟪outflowRobinConjugateFlux ε m W x, (B).ν x⟫_ℝ = 0)
    (u : H₂) (hu : rectangularOutletDerivative hL zero_lt_one u = 0) :
    let z : H₂ := mulConstOffCompactL hm u
    ∀ᵐ x ∂((Surf).restrict N),
      ε * rectangularOutletDerivative hL zero_lt_one z x +
        ⟪W x, (B).ν x⟫_ℝ * rectangularOutletTrace hL zero_lt_one (poissonH2ToH1 z) x = 0 := by
  intro z
  let h₁ := hm.of_le firstOrder
  let h' := hm.fderiv_apply (EuclideanSpace.single 0 1)
  let U := poissonH2ToH1 u
  let τ := rectangularOutletTrace hL zero_lt_one
  let P : H₂ →L[ℝ] H₁ :=
    partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 D volume 0
  have hprod : P z = mulConstOffCompactL h₁ (P u) + mulConstOffCompactL h' U :=
    robinPartialMultiplier hm u
  have hτ (p : V → ℝ) (hp : IsContDiffConstOffCompact 1 p) (v : H₁) :
      τ (mulConstOffCompactL hp v) = outflowL2Multiplier ((Surf).restrict N) hp (τ v) :=
    outflowMultiplier_trace T (rectangularCavity_hasSmoothDensity hL zero_lt_one) hp N v
  have hP : rectangularOutletDerivative hL zero_lt_one z =
      outflowL2Multiplier ((Surf).restrict N) h' (τ U) := by
    change τ (P z) = _
    rw [hprod, map_add, hτ, hτ, show τ (P u) = rectangularOutletDerivative hL zero_lt_one u
      from rfl, hu, map_zero, zero_add]
  have hM : τ (poissonH2ToH1 z) = outflowL2Multiplier ((Surf).restrict N) h₁ (τ U) := by
    rw [show poissonH2ToH1 z = mulConstOffCompactL h₁ U from outflowMultiplier_energy hm u, hτ]
  change ∀ᵐ x ∂((Surf).restrict N), ε * rectangularOutletDerivative hL zero_lt_one z x +
    ⟪W x, (B).ν x⟫_ℝ * τ (poissonH2ToH1 z) x = 0
  rw [hP, hM]
  filter_upwards [outflowL2Multiplier_ae_eq ((Surf).restrict N) h' (τ U),
    outflowL2Multiplier_ae_eq ((Surf).restrict N) h₁ (τ U), hout,
    ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1)] with x hp hq hx hface
  have hnormal : (B).ν x = EuclideanSpace.single 0 1 := by
    change rectangularCavityNormal (1 / 2) 1 x = _
    rw [rectangularCavityNormal_eq_wall hL zero_lt_one .right hface]
    simp [CavityWall.normal, planeVector]
  rw [outflowRobinConjugateFlux, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hnormal, inner_gradient_left] at hx
  rw [hp, hq, hnormal]
  change ε * (fderiv ℝ m x (EuclideanSpace.single 0 1) * τ U x) +
    ⟪W x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ * (m x * τ U x) = 0
  calc
    _ = (ε * fderiv ℝ m x (EuclideanSpace.single 0 1) +
      m x * ⟪W x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ) * τ U x := by ring
    _ = _ := by rw [hx, zero_mul]

local notation "Pconst" =>
  2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))

private theorem robinMultiplier_cancel {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    {a : ℝ} (ha : 0 < a) (hpos : ∀ x, a ≤ m x) (u : H₁) :
    let M : H₁ →L[ℝ] H₁ := mulConstOffCompactL (hm.of_le firstOrder)
    let I : H₁ →L[ℝ] H₁ := mulConstOffCompactL ((hm.inv ha hpos).of_le firstOrder)
    M (I u) = u := by
  intro M I
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  filter_upwards [fn_mulConstOffCompactL (hm.of_le firstOrder) (I u),
    fn_mulConstOffCompactL ((hm.inv ha hpos).of_le firstOrder) u] with x hx hy
  rw [hx, show fn (I u) x = (m x)⁻¹ * fn u x from hy, ← mul_assoc,
    mul_inv_cancel₀ (ha.trans_le (hpos x)).ne', one_mul]

private theorem robinInverseLoad_pair {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    {a : ℝ} (ha : 0 < a) (hpos : ∀ x, a ≤ m x) (f : F) (v : H₁) :
    let hi := (hm.inv ha hpos).of_le firstOrder
    let I : H₁ →L[ℝ] H₁ := mulConstOffCompactL hi
    let J := outflowL2Multiplier Vol hi
    ⟪J f, V₂ v⟫_ℝ = ⟪f, V₂ (I v)⟫_ℝ := by
  intro hi I J
  rw [poissonL2_inner, poissonL2_inner]
  apply integral_congr_ae
  filter_upwards [outflowL2Multiplier_ae_eq Vol hi f, fn_mulConstOffCompactL hi v] with x hf hv
  change J f x * fn v x = f x * fn (I v) x
  rw [hf, hv]
  ring

/-- The verified exact mixed Poisson solution upgrades any weak solution
with homogeneous essential data and a physical volume right-hand side. -/
theorem outflowHalfSquare_mixedPoisson_upgrade (f : F) (u : H₁) (hu : u ∈ K)
    (hweak : ∀ v ∈ K, Elliptic.dirichletForm D u v = ⟪f, V₂ v⟫_ℝ) :
    ∃ z : H₂, poissonH2ToH1 z = u ∧ rectangularOutletDerivative hL zero_lt_one z = 0 ∧
      ‖z‖ ≤ Pconst * ‖f‖ := by
  obtain ⟨z, hz, hzN, hzΔ, hbound⟩ := outflowHalfSquare_poissonH2 f
  obtain ⟨L, _, hP⟩ := rectangularOutflow_poincare hL zero_lt_one
  let e := poissonH2ToH1 z - u
  have he : e ∈ K := (K).sub_mem hz hu
  let Q := Elliptic.dirichletForm D
  have heq : Q e e = 0 := by
    have h := rectangularOutflow_green hL zero_lt_one z e he
    rw [hzΔ, hzN, inner_zero_left, add_zero] at h
    change Q (poissonH2ToH1 z - u) e = 0
    rw [map_sub Q, sub_apply]
    exact sub_eq_zero.mpr (h.trans (hweak e he).symm)
  have hgrad : gradNorm e = 0 := by
    change Elliptic.dirichletForm D e e = 0 at heq
    rwa [Elliptic.dirichletForm_self_eq_gradNorm_sq, sq_eq_zero_iff] at heq
  have hzu : poissonH2ToH1 z = u := by
    have h := hP e he
    rw [hgrad, mul_zero, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  exact ⟨z, hzu, hzN, hbound⟩

set_option maxHeartbeats 1300000 in
-- Use the reciprocal weight on tests to obtain the exact mixed Poisson volume load.
/-- A weak adjoint solution with the variable Robin coefficient is the
smooth weight times a homogeneous mixed Neumann solution. This upgrades
the solution to H² with an explicit bound in the physical multiplier norms,
the volume load norm, and the original solution's H¹ norm. -/
theorem outflowHalfSquare_variableRobin_H2_transfer {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m) (hpos : ∀ x, a ≤ m x)
    {W : V → V} (hW : ContDiff ℝ 1 W)
    (hout : ∀ᵐ x ∂((Surf).restrict N), ⟪outflowRobinConjugateFlux ε m W x, (B).ν x⟫_ℝ = 0)
    (f : F) (u : H₁) (hu : u ∈ K)
    (hweak : ∀ v ∈ K, convectionDiffusionForm D ε
      (closureWindLp B hW.continuous.continuousOn) v u = ⟪f, V₂ v⟫_ℝ) :
    let hi := (hm.inv ha hpos).of_le firstOrder
    let I : H₁ →L[ℝ] H₁ := mulConstOffCompactL hi
    let J := outflowL2Multiplier Vol hi
    let M₂ : H₂ →L[ℝ] H₂ := mulConstOffCompactL hm
    let R := outflowRobinConjugateLoad ε hm hW
    ∃ z : H₂, poissonH2ToH1 z = I u ∧ rectangularOutletDerivative hL zero_lt_one z = 0 ∧
      poissonH2ToH1 (M₂ z) = u ∧ ‖M₂ z‖ ≤
        ‖M₂‖ * (Pconst * (ε⁻¹ * (‖J‖ * (‖f‖ + ‖R‖ * (‖I‖ * ‖u‖))))) := by
  intro hi I J M₂ R
  let U := I u
  let g := ε⁻¹ • J (f + R U)
  have hU : U ∈ K := robinMultiplier_mem hi hu
  have hweak' (v : H₁) (hv : v ∈ K) : Elliptic.dirichletForm D U v = ⟪g, V₂ v⟫_ℝ := by
    have hR := outflowHalfSquare_variableRobin_weak_conjugation ε hm hW hout U (I v)
      (robinMultiplier_mem hi hv)
    dsimp only at hR
    rw [show mulConstOffCompactL (hm.of_le firstOrder) U = u from
        robinMultiplier_cancel hm ha hpos u,
      show mulConstOffCompactL (hm.of_le firstOrder) (I v) = v from
        robinMultiplier_cancel hm ha hpos v,
      hweak _ (robinMultiplier_mem hi hv)] at hR
    have he : ε * Elliptic.dirichletForm D U v = ⟪J (f + R U), V₂ v⟫_ℝ := by
      rw [robinInverseLoad_pair hm ha hpos, inner_add_left]
      linarith only [hR]
    have h := congrArg (fun x : ℝ => ε⁻¹ * x) he
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, ← real_inner_smul_left] at h
    exact h
  obtain ⟨z, hz, hn, hbound⟩ := outflowHalfSquare_mixedPoisson_upgrade g U hU hweak'
  have hsol : poissonH2ToH1 (M₂ z) = u := by
    rw [show poissonH2ToH1 (M₂ z) =
        mulConstOffCompactL (hm.of_le firstOrder) (poissonH2ToH1 z) from
          outflowMultiplier_energy hm z,
      hz]
    exact robinMultiplier_cancel hm ha hpos u
  have hg : ‖g‖ ≤ ε⁻¹ * (‖J‖ * (‖f‖ + ‖R‖ * (‖I‖ * ‖u‖))) := by
    rw [show g = ε⁻¹ • J (f + R U) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le)]
    have hRU : ‖R U‖ ≤ ‖R‖ * (‖I‖ * ‖u‖) :=
      (R.le_opNorm U).trans (mul_le_mul_of_nonneg_left (I.le_opNorm u) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right hRU ‖f‖))
        (norm_nonneg _))) (inv_nonneg.mpr hε.le)
  refine ⟨z, hz, hn, hsol, (M₂.le_opNorm z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (norm_nonneg _)

private theorem robinCoerciveWeakSolution (A : SesqForm ℝ H₁) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v ∈ K, c * ‖v‖ ^ 2 ≤ A v v) (f : F) :
    ∃ u : H₁, u ∈ K ∧ (∀ v ∈ K, A u v = ⟪f, V₂ v⟫_ℝ) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  let : CompleteSpace K := (rectangularOutflowSpace_isClosed hL zero_lt_one).completeSpace_coe
  let A₀ := A.restrict K
  have hA₀ : A₀.IsCoerciveWith c := (A₀.isCoerciveWith_real_iff c).2
    (fun v => hcoer v.val v.property)
  obtain ⟨u, hu, _⟩ := A₀.laxMilgram ((Elliptic.load D f).comp (K).subtypeL) hc hA₀
  have hweak (v : H₁) (hv : v ∈ K) : A u.val v = ⟪f, V₂ v⟫_ℝ := hu ⟨v, hv⟩
  refine ⟨u.val, u.property, hweak, ?_⟩
  by_cases hz : ‖u.val‖ = 0
  · rw [hz]
    positivity
  have hp := lt_of_le_of_ne (norm_nonneg u.val) (Ne.symm hz)
  have h := calc
    c * ‖u.val‖ ^ 2 ≤ A u.val u.val := hcoer u.val u.property
    _ = ⟪f, V₂ u.val⟫_ℝ := hweak u.val u.property
    _ ≤ ‖f‖ * ‖V₂ u.val‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖u.val‖ := mul_le_mul_of_nonneg_left (norm_fnL_apply_le _) (norm_nonneg _)
  have h' : (‖u.val‖ * c) * ‖u.val‖ ≤ ‖f‖ * ‖u.val‖ := by
    convert h using 1
    ring
  exact ((le_div_iff₀ hc).2 (le_of_mul_le_mul_right h' hp)).trans_eq (by ring)

private theorem robinHessian_le_norm (u : H₂) :
    Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
  have h : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt h, definition_1_8]
  exact le_add_of_nonneg_left (sq_nonneg _)

set_option maxHeartbeats 1350000 in
-- Identify the primal and the conjugated adjoint with exact mixed Poisson solves.
/-- Primal and adjoint Hessian regularity on the half-square for a smooth
wind with a variable normal component. The hypotheses give the coercivity
margin and a positive bounded multiplier with the prescribed outlet derivative.
Both estimates are for physical volume loads and the original trace space. -/
theorem convectionDiffusionOutflowHessianRegularity_variableRobin {ε a c : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 < c)
    {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m) (hpos : ∀ x, a ≤ m x)
    {W : V → V} (hW : ContDiff ℝ 1 W)
    (hout : ∀ᵐ x ∂((Surf).restrict N), ⟪outflowRobinConjugateFlux ε m W x, (B).ν x⟫_ℝ = 0)
    (hcoer : ∀ u ∈ K, c * ‖u‖ ^ 2 ≤
      convectionDiffusionForm D ε (closureWindLp B hW.continuous.continuousOn) u u) :
    ∃ Cp Ca : ℝ, 0 ≤ Cp ∧ 0 ≤ Ca ∧ GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm D ε (closureWindLp B hW.continuous.continuousOn))) K Cp Ca := by
  let w := closureWindLp B hW.continuous.continuousOn
  let A := convectionDiffusionForm D ε w
  let p := windDerivative D w
  let R := outflowRobinConjugateLoad ε hm hW
  let hi := (hm.inv ha hpos).of_le firstOrder
  let I : H₁ →L[ℝ] H₁ := mulConstOffCompactL hi
  let J := outflowL2Multiplier Vol hi
  let M₂ : H₂ →L[ℝ] H₂ := mulConstOffCompactL hm
  let Cp := Pconst * (ε⁻¹ * (1 + ‖p‖ * c⁻¹))
  let Ca := ‖M₂‖ * (Pconst * (ε⁻¹ * (‖J‖ * (1 + ‖R‖ * (‖I‖ * c⁻¹)))))
  refine ⟨Cp, Ca, by dsimp only [Cp]; positivity, by dsimp only [Ca]; positivity, ⟨?_, ?_⟩⟩
  · intro f
    obtain ⟨u, hu, hweak, hnorm⟩ := robinCoerciveWeakSolution A hc hcoer f
    let g := ε⁻¹ • (f - p u)
    have hweak' (v : H₁) (hv : v ∈ K) :
        Elliptic.dirichletForm D u v = ⟪g, V₂ v⟫_ℝ := by
      have h := hweak v hv
      change convectionDiffusionForm D ε w u v = _ at h
      rw [convectionDiffusionForm_apply, convectionForm_apply_inner] at h
      change _ = ⟪ε⁻¹ • (f - p u), V₂ v⟫_ℝ
      rw [real_inner_smul_left, inner_sub_left, ← h]
      field_simp
      ring
    obtain ⟨z, hz, _, hbound⟩ := outflowHalfSquare_mixedPoisson_upgrade g u hu hweak'
    have hg : ‖g‖ ≤ (ε⁻¹ * (1 + ‖p‖ * c⁻¹)) * ‖f‖ := by
      rw [show g = ε⁻¹ • (f - p u) from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hε.le)]
      calc
        _ ≤ ε⁻¹ * (‖f‖ + ‖p u‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _)
          (inv_nonneg.mpr hε.le)
        _ ≤ ε⁻¹ * (‖f‖ + ‖p‖ * (c⁻¹ * ‖f‖)) := by
          gcongr
          exact (p.le_opNorm u).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
        _ = _ := by ring
    refine ⟨z, hz.symm ▸ hu, fun v hv => ?_, (robinHessian_le_norm z).trans ?_⟩
    · change A (poissonH2ToH1 z) v = _
      rw [hz]
      exact hweak v hv
    · exact hbound.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by
        dsimp only [Cp]; ring))
  · intro f
    obtain ⟨u, hu, hweak, hnorm⟩ := robinCoerciveWeakSolution A.flip hc hcoer f
    obtain ⟨z, _, _, hz, hbound⟩ :=
      outflowHalfSquare_variableRobin_H2_transfer hε ha hm hpos hW hout f u hu hweak
    refine ⟨M₂ z, hz.symm ▸ hu, fun v hv => ?_, (robinHessian_le_norm (M₂ z)).trans ?_⟩
    · change A v (poissonH2ToH1 (M₂ z)) = _
      rw [hz]
      exact hweak v hv
    · refine hbound.trans ?_
      calc
        _ ≤ ‖M₂‖ * (Pconst * (ε⁻¹ * (‖J‖ * (‖f‖ + ‖R‖ * (‖I‖ * (c⁻¹ * ‖f‖)))))) := by
          gcongr
        _ = Ca * ‖f‖ := by dsimp only [Ca]; ring

set_option maxHeartbeats 1400000 in
-- The cutoff is identically one on a neighborhood of the closed rectangle.
/-- A smooth vertical profile of outlet speed has a positive multiplier
with the exact logarithmic normal derivative. Its value on the outlet is one,
and it is constant outside a compact set. -/
theorem exists_outflowVariableRobinMultiplier {ε : ℝ} (hε : 0 < ε)
    (b : ℝ → ℝ) (hb : ContDiff ℝ 2 b) :
    ∃ (m : V → ℝ) (a : ℝ), IsContDiffConstOffCompact 2 m ∧ 0 < a ∧
      (∀ x, a ≤ m x) ∧ ∀ᵐ x ∂((Surf).restrict N),
        m x = 1 ∧ ε * ⟪gradient m x, (B).ν x⟫_ℝ + b (x 1) = 0 := by
  obtain ⟨r, hr⟩ := (B).isBounded.closure.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  let px : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let py : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let q (x : V) := ε⁻¹ * (((1 / 2 : ℝ) - px x) * b (py x))
  let ψ (x : V) := χ x * q x
  let m (x : V) := Real.exp (ψ x)
  have hq : ContDiff ℝ 2 q := contDiff_const.mul
    ((contDiff_const.sub px.contDiff).mul (hb.comp py.contDiff))
  have hs : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hψ := IsContDiffConstOffCompact.of_hasCompactSupport (χ.contDiff.mul hq) hs
  have hm : IsContDiffConstOffCompact 2 m := by
    refine ⟨Real.contDiff_exp.comp hψ.contDiff, 1, ?_⟩
    refine hs.mono fun x hx => ?_
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h
    apply hx
    simp [m, h]
  obtain ⟨C, hC⟩ := hψ.exists_bound
  refine ⟨m, Real.exp (-C), hm, Real.exp_pos _, fun x => ?_, ?_⟩
  · exact Real.exp_le_exp.mpr ((abs_le.mp (hC x)).1)
  filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1),
    ae_mono Measure.restrict_le_self (B).ae_mem_frontier] with x hx hfront
  have hx0 : px x = (1 / 2 : ℝ) := hx.1
  have hxcl := hr (frontier_subset_closure hfront)
  have hxb : x ∈ Metric.ball (0 : V) (max r 0 + 1) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxcl).trans_lt (by linarith [le_max_left r 0]))
  have heq : m =ᶠ[𝓝 x] fun y => Real.exp (q y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
    change Real.exp (χ y * q y) = Real.exp (q y)
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hqx : q x = 0 := by simp [q, hx0]
  have hmx : m x = 1 := by rw [heq.eq_of_nhds, hqx, Real.exp_zero]
  refine ⟨hmx, ?_⟩
  change ε * ⟪gradient m x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ + b (x 1) = 0
  rw [rectangularCavityNormal_eq_wall hL zero_lt_one .right hx,
    show CavityWall.right.normal = EuclideanSpace.single 0 (1 : ℝ) by
      simp [CavityWall.normal, planeVector],
    inner_gradient_left, heq.fderiv_eq]
  have hxder := px.hasFDerivAt (x := x)
  have hyder := ((hb.comp py.contDiff).differentiable (by norm_num)).differentiableAt (x := x)
  have hψder := (((hxder.const_sub (1 / 2 : ℝ)).mul hyder.hasFDerivAt).const_mul ε⁻¹).exp
  change HasFDerivAt (fun y => Real.exp (q y)) _ x at hψder
  rw [hψder.fderiv]
  change ε * ((Real.exp (q x) • (ε⁻¹ •
    (((1 / 2 : ℝ) - px x) • fderiv ℝ (fun y => b (py y)) x + b (py x) • (-px))))
      (EuclideanSpace.single 0 1)) + b (x 1) = 0
  simp only [hqx, Real.exp_zero, one_smul, hx0, sub_self, zero_smul, zero_add,
    smul_apply, neg_apply, smul_eq_mul]
  have hp : px (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [px, EuclideanSpace.single]
  rw [hp, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  change b (x 1) * -1 + b (x 1) = 0
  ring

/-- A smooth outlet speed profile supplies the multiplier for physical
primal and adjoint Hessian regularity on the half-square. Coercivity is
imposed on the original convection–diffusion form. -/
theorem convectionDiffusionOutflowHessianRegularity_variableProfile {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) {W : V → V} (hW : ContDiff ℝ 1 W)
    (b : ℝ → ℝ) (hb : ContDiff ℝ 2 b)
    (hout : ∀ᵐ x ∂((Surf).restrict N), ⟪W x, (B).ν x⟫_ℝ = b (x 1))
    (hcoer : ∀ u ∈ K, c * ‖u‖ ^ 2 ≤
      convectionDiffusionForm D ε (closureWindLp B hW.continuous.continuousOn) u u) :
    ∃ Cp Ca : ℝ, 0 ≤ Cp ∧ 0 ≤ Ca ∧ GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm D ε (closureWindLp B hW.continuous.continuousOn))) K Cp Ca := by
  obtain ⟨m, a, hm, ha, hpos, hnormal⟩ := exists_outflowVariableRobinMultiplier hε b hb
  refine convectionDiffusionOutflowHessianRegularity_variableRobin hε ha hc hm hpos hW ?_ hcoer
  filter_upwards [hnormal, hout] with x hx hw
  rw [outflowRobinConjugateFlux, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hx.1, hw, one_mul]
  exact hx.2

set_option maxHeartbeats 1150000 in
-- Obtain the outlet profile from the ambient smooth wind and use its normal sign.
/-- A smooth solenoidal wind with a nonnegative, spatially varying outlet
normal component has primal and adjoint Hessian regularity on the half-square.
The normal profile supplies the multiplier and the flux sign gives coercivity. -/
theorem convectionDiffusionOutflowHessianRegularity_nonnegativeOutlet {ε : ℝ}
    (hε : 0 < ε) {W : V → V} (hW₂ : ContDiff ℝ 2 W)
    (hdiv : EuclideanSpace.div W =ᵐ[Vol] 0)
    (hN : ∀ᵐ x ∂((Surf).restrict N), 0 ≤ ⟪W x, (B).ν x⟫_ℝ) :
    ∃ Cp Ca : ℝ, 0 ≤ Cp ∧ 0 ≤ Ca ∧ GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm D ε (closureWindLp B hW₂.continuous.continuousOn))) K Cp Ca := by
  have hW : ContDiff ℝ 1 W := hW₂.of_le (by norm_num)
  let b (t : ℝ) := W (planeVector (1 / 2) t) 0
  have hline : ContDiff ℝ 2 (fun t => planeVector (1 / 2) t) := by
    unfold planeVector
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hb : ContDiff ℝ 2 b :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hW₂.comp hline)
  have hprofile : ∀ᵐ x ∂((Surf).restrict N), ⟪W x, (B).ν x⟫_ℝ = b (x 1) := by
    filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1)]
      with x hx
    have hnormal : (B).ν x = EuclideanSpace.single 0 1 := by
      change rectangularCavityNormal (1 / 2) 1 x = _
      rw [rectangularCavityNormal_eq_wall hL zero_lt_one .right hx]
      simp [CavityWall.normal, planeVector]
    have hx0 : x 0 = (1 / 2 : ℝ) := hx.1
    have hxy : planeVector (1 / 2) (x 1) = x := by
      ext j
      fin_cases j <;> simp [hx0]
    rw [hnormal]
    dsimp only [b]
    rw [hxy]
    simp [EuclideanSpace.inner_single_right]
  have hN' : ∀ᵐ x ∂((Surf).restrict (frontier (D : Set V) \ Γ)), 0 ≤ ⟪W x, (B).ν x⟫_ℝ := by
    rw [Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL zero_lt_one)]
    exact hN
  obtain ⟨p, hp, hP⟩ := rectangularOutflow_poincare hL zero_lt_one
  let c := ε / p ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  refine convectionDiffusionOutflowHessianRegularity_variableProfile hε hc hW b hb hprofile ?_
  intro u hu
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg u) (hP u hu) 2) hc.le
  have he : c * (p * gradNorm u) ^ 2 = ε * gradNorm u ^ 2 := by
    dsimp only [c]
    field_simp
  rw [he] at h
  exact h.trans (convectionDiffusion_coercive T
    (rectangularCavity_hasSmoothDensity hL zero_lt_one) hW.continuous.continuousOn
    (hW.contDiffOn.contDiffOnClosure (D).isOpen) hdiv
    (measurableSet_rectangularOutflowEssential _ _) hN' ε u hu)

end

end ElmanSilvesterWathen.Chapter07
