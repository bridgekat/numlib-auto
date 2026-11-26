/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.ExtensionCover
import NumlibSurface.ElmanSilvesterWathen.Chapter07.RectangularOutflow

/-! # Exponential conjugation of the physical outlet adjoint -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "d" => fun (u : H₁[_]) i => weakDeriv u (MultiIndexLE.single i)

variable {Ω : Opens V}

/-- A smooth multiplier constant off a compact set is a bounded multiplier
on volume or arclength L². -/
def outflowL2Multiplier (μ : Measure V) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 1 m) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let h : MemLp m ∞ μ :=
    memLp_top_of_bound hm.continuous.aestronglyMeasurable hm.exists_bound.choose
      (.of_forall hm.exists_bound.choose_spec)
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (h.toLp m)

/-- The bounded L² multiplier acts by the pointwise product. -/
theorem outflowL2Multiplier_ae_eq (μ : Measure V) {m : V → ℝ}
    (hm : IsContDiffConstOffCompact 1 m) (f : Lp ℝ 2 μ) :
    (outflowL2Multiplier μ hm f : V → ℝ) =ᵐ[μ] fun x => m x * f x := by
  let h : MemLp m ∞ μ :=
    memLp_top_of_bound hm.continuous.aestronglyMeasurable hm.exists_bound.choose
      (.of_forall hm.exists_bound.choose_spec)
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (h.toLp m) f,
    h.coeFn_toLp] with x hx hm'
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 (h.toLp m) f x = _
  rw [hx, hm']
  rfl

/-- A compactly supported smooth extension of the exponential weight on a
bounded domain. Derivatives on the open domain are those of the exponential. -/
theorem exists_outflowExponentialWeight (B : BoundaryData Ω) (t : ℝ) :
    ∃ m : V → ℝ, IsContDiffConstOffCompact 2 m ∧
      EqOn m (fun x => Real.exp (t * x 0)) (closure (Ω : Set V)) := by
  obtain ⟨r, hr⟩ := B.isBounded.closure.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) :=
    ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  let e (x : V) := Real.exp (t * x 0)
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContDiff ℝ 2 (p : V → ℝ) := p.contDiff
  have he : ContDiff ℝ 2 e := Real.contDiff_exp.comp (contDiff_const.mul hp)
  refine ⟨fun x => χ x * e x, .of_hasCompactSupport (χ.contDiff.mul he)
    χ.hasCompactSupport.mul_right, fun x hx => ?_⟩
  change χ x * e x = e x
  rw [χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
    (by linarith [le_max_left r 0]) (hr hx)), one_mul]

private theorem outflowMultiplier_grad {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m)
    (u : H₁[Ω]) (i : Fin 2) :
    (d (mulConstOffCompactL hm u) i : V → ℝ) =ᵐ[μ[Ω]] fun x =>
      m x * d u i x + fderiv ℝ m x (EuclideanSpace.single i 1) * fn u x := by
  have h := (SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single u i).mul_contDiffOn_one
    hm.contDiff.contDiffOn
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).2
  exact (SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single (mulConstOffCompactL hm u) i).ae_eq
    (h.congr_ae (fn_mulConstOffCompactL hm u).symm (EventuallyEq.rfl))

/-- The first weak derivative of a smooth Sobolev multiplier satisfies the product rule. -/
theorem outflowMultiplier_weakDeriv {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m)
    (u : H₁[Ω]) (i : Fin 2) :
    (d (mulConstOffCompactL hm u) i : V → ℝ) =ᵐ[μ[Ω]] fun x =>
      m x * d u i x + fderiv ℝ m x (EuclideanSpace.single i 1) * fn u x :=
  outflowMultiplier_grad hm u i

/-- Multiplication by the smooth weight commutes with the restricted
physical trace. This applies in particular to the three essential walls. -/
theorem outflowMultiplier_trace {B : BoundaryData Ω} (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m) (Γ : Set V) (u : H₁[Ω]) :
    poissonBoundaryTrace T Γ (mulConstOffCompactL hm u) =
      outflowL2Multiplier (B.σ.restrict Γ) hm (poissonBoundaryTrace T Γ u) := by
  let τ := poissonBoundaryTrace T Γ
  let M : H₁[Ω] →L[ℝ] H₁[Ω] := mulConstOffCompactL hm
  let U := outflowL2Multiplier (B.σ.restrict Γ) hm
  obtain ⟨g, hg, _, z, hz, hlim⟩ := hd.exists_seq_contDiff_one u
  have hseq : (fun n => τ (M (z n))) = fun n => U (τ (z n)) := by
    funext n
    have hz' : fn (M (z n)) =ᵐ[μ[Ω]] fun x => m x * g n x := by
      exact (fn_mulConstOffCompactL hm (z n)).trans ((EventuallyEq.rfl).mul (hz n))
    have h₁ : (τ (M (z n)) : V → ℝ) =ᵐ[B.σ.restrict Γ] fun x => m x * g n x :=
      (poissonBoundaryTrace_ae_eq T Γ _).trans (ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hz'
          (hm.continuous.mul (hg n).continuous).continuousOn))
    have h₂ : (τ (z n) : V → ℝ) =ᵐ[B.σ.restrict Γ] g n :=
      (poissonBoundaryTrace_ae_eq T Γ _).trans (ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (hz n) (hg n).continuous.continuousOn))
    exact Lp.ext (h₁.trans ((outflowL2Multiplier_ae_eq _ hm (τ (z n))).trans
      ((EventuallyEq.rfl).mul h₂)).symm)
  have h₁ := (τ.continuous.tendsto (M u)).comp ((M.continuous.tendsto u).comp hlim)
  have h₂ := (U.continuous.tendsto (τ u)).comp ((τ.continuous.tendsto u).comp hlim)
  change Tendsto (fun n => τ (M (z n))) atTop (𝓝 (τ (M u))) at h₁
  rw [hseq] at h₁
  exact tendsto_nhds_unique h₁ h₂

private theorem exponentialWeight_partial {m : V → ℝ} {t : ℝ}
    (hm : EqOn m (fun x => Real.exp (t * x 0)) (closure (Ω : Set V)))
    {x : V} (hx : x ∈ (Ω : Set V)) (i : Fin 2) :
    fderiv ℝ m x (EuclideanSpace.single i 1) =
      t * m x * (EuclideanSpace.single i (1 : ℝ) : V) 0 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hEq : m =ᶠ[𝓝 x] fun y => Real.exp (t * p y) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact hm (subset_closure hy)
  have hder := ((p.hasFDerivAt (x := x)).const_mul t).exp
  rw [hEq.fderiv_eq, hder.fderiv, hm (subset_closure hx)]
  change Real.exp (t * x 0) * (t * (EuclideanSpace.single i (1 : ℝ) : V) 0) = _
  ring

set_option maxHeartbeats 1250000 in
-- The derivative of the exponential cancels the convection term at the integrand level.
/-- Exact weighted symmetry of the physical convection–diffusion form.
With horizontal speed $b$, the weight is the exponential of the negative
horizontal coordinate times the ratio of speed to diffusivity.
The identity applies to arbitrary H¹ functions on the physical rectangle. -/
theorem rectangularOutflow_weighted_symmetry {L H ε speed : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hε : 0 < ε)
    {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m)
    (he : EqOn m (fun x => Real.exp ((-speed / ε) * x 0))
      (closure (rectangularCavity L H : Set V)))
    (u v : H₁[rectangularCavity L H]) :
    let M : H₁[rectangularCavity L H] →L[ℝ] H₁[rectangularCavity L H] :=
      mulConstOffCompactL hm
    let a := convectionDiffusionForm (rectangularCavity L H) ε
      (rectangularOutflowWind hL hH speed)
    a v (M u) = a u (M v) := by
  intro M a
  let G := rectangularCavity L H
  let w := rectangularOutflowWind hL hH speed
  have hw : (w : V → V) =ᵐ[μ[G]] fun _ => planeVector speed 0 :=
    coeFn_closureWindLp (rectangularCavityBoundaryData hL hH) continuousOn_const
  have hpair (p q : H₁[G]) : Integrable (fun x => ∑ i : Fin 2, d p i x * d q i x) μ[G] :=
    integrable_finsetSum _ fun i _ => (Lp.memLp (d p i)).integrable_mul (Lp.memLp (d q i))
  have hconv (p q : H₁[G]) :
      Integrable (fun x => ⟪w x, gradFn p x⟫_ℝ * fn q x) μ[G] :=
    ((Lp.memLp (windDerivative G w p)).integrable_mul
      (Lp.memLp (poissonVolumeValue q))).congr
      ((coeFn_windDerivative G w p).mul (EventuallyEq.rfl))
  have ha (p q : H₁[G]) : a p q =
      ∫ x, ε * (∑ i : Fin 2, d p i x * d q i x) + ⟪w x, gradFn p x⟫_ℝ * fn q x
        ∂μ[G] := by
    change convectionDiffusionForm G ε w p q = _
    rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_apply, convectionForm_apply,
      integral_add ((hpair p q).const_mul ε) (hconv p q), integral_const_mul]
  change a v (mulConstOffCompactL hm u) = a u (mulConstOffCompactL hm v)
  rw [ha, ha]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem G.isOpen.measurableSet, hw,
    fn_mulConstOffCompactL hm u, fn_mulConstOffCompactL hm v,
    ae_all_iff.2 (outflowMultiplier_grad hm u), ae_all_iff.2 (outflowMultiplier_grad hm v)]
    with x hx hxw hu hv hgu hgv
  have hx0 := exponentialWeight_partial he hx 0
  have hx1 := exponentialWeight_partial he hx 1
  have hinner (p : H₁[G]) : ⟪planeVector speed 0, gradFn p x⟫_ℝ = speed * d p 0 x := by
    rw [real_inner_comm]
    simp [planeVector, real_inner_smul_right, EuclideanSpace.inner_single_right, gradFn_apply]
  rw [hxw, hu, hv, hinner v, hinner u]
  simp only [Fin.sum_univ_two, hgu, hgv, hx0, hx1]
  have h0 : (EuclideanSpace.single 0 (1 : ℝ) : V) 0 = 1 := by simp [EuclideanSpace.single]
  have h1 : (EuclideanSpace.single 1 (1 : ℝ) : V) 0 = 0 := by simp [EuclideanSpace.single]
  simp only [h0, h1, mul_one, mul_zero, zero_mul, add_zero]
  field_simp [hε.ne']
  ring

/-- The H² and H¹ versions of the physical multiplier act compatibly. -/
theorem outflowMultiplier_energy {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    (u : H₂[Ω]) :
    poissonH2ToH1 (mulConstOffCompactL hm u) =
      mulConstOffCompactL (hm.of_le (show 1 ≤ 2 by decide)) (poissonH2ToH1 u) := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (fn_mulConstOffCompactL hm u).trans (fn_mulConstOffCompactL _ (poissonH2ToH1 u)).symm

set_option maxHeartbeats 1300000 in
-- Apply the exact product rule and then restrict it to the outlet trace.
/-- The exponential conjugation sends the primal homogeneous Neumann
condition on the outlet to the adjoint homogeneous Robin condition. -/
theorem rectangularOutflow_weighted_outlet {L H ε speed : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hε : 0 < ε)
    {m : V → ℝ} (hm : IsContDiffConstOffCompact 2 m)
    (he : EqOn m (fun x => Real.exp ((-speed / ε) * x 0))
      (closure (rectangularCavity L H : Set V)))
    (u : H₂[rectangularCavity L H]) (hu : rectangularOutletDerivative hL hH u = 0) :
    let z := mulConstOffCompactL hm u
    ε • rectangularOutletDerivative hL hH z +
      speed • rectangularOutletTrace hL hH (poissonH2ToH1 z) = 0 := by
  intro z
  let G := rectangularCavity L H
  let t := -speed / ε
  have hm₁ := hm.of_le (show 1 ≤ 2 by decide)
  let M : H₁[G] →L[ℝ] H₁[G] := mulConstOffCompactL hm₁
  let P : H₂[G] →L[ℝ] H₁[G] :=
    partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 G volume 0
  have hP (v : H₂[G]) : fn (P v) = (d (poissonH2ToH1 v) 0 : V → ℝ) := by
    change fn (partialDerivL ℝ _ 2 G volume 0 v) = _
    rw [partialDerivL_apply, fn_partialDeriv]
    rfl
  have hE : poissonH2ToH1 z = M (poissonH2ToH1 u) := outflowMultiplier_energy hm u
  have hgrad : P z = M (P u) + t • M (poissonH2ToH1 u) := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    have hd := outflowMultiplier_grad hm₁ (poissonH2ToH1 u) 0
    rw [← hE, ← hP z, ← hP u] at hd
    filter_upwards [hd, ae_restrict_mem G.isOpen.measurableSet,
      fn_add (M (P u)) (t • M (poissonH2ToH1 u)),
      fn_smul t (M (poissonH2ToH1 u)), fn_mulConstOffCompactL hm₁ (P u),
      fn_mulConstOffCompactL hm₁ (poissonH2ToH1 u)] with x hx0 hx hxadd hxsm hp hu
    rw [hx0, hxadd]
    change _ = fn (M (P u)) x + fn (t • M (poissonH2ToH1 u)) x
    rw [hxsm, Pi.smul_apply, smul_eq_mul, hp,
      show fn (M (poissonH2ToH1 u)) x = m x * fn (poissonH2ToH1 u) x from hu,
      exponentialWeight_partial he hx 0]
    simp [EuclideanSpace.single, t, mul_assoc]
  let τ := rectangularOutletTrace hL hH
  have hτ : τ (M (P u)) = 0 := by
    change poissonBoundaryTrace (rectangularCavity_traceFamily hL hH) _ (M (P u)) = 0
    rw [outflowMultiplier_trace _ (rectangularCavity_hasSmoothDensity hL hH)]
    change outflowL2Multiplier _ hm₁ (rectangularOutletDerivative hL hH u) = 0
    rw [hu, map_zero]
  change ε • τ (P z) + speed • τ (poissonH2ToH1 z) = 0
  rw [hgrad, hE, map_add, map_smul, hτ, zero_add, smul_smul]
  have ht : ε * t = -speed := by dsimp [t]; field_simp
  rw [ht, neg_smul, neg_add_cancel]

end

end ElmanSilvesterWathen.Chapter07
