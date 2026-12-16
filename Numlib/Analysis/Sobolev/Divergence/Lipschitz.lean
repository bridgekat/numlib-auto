/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Numlib.Analysis.Sobolev.Divergence
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphMeasure

/-!
# Gauss–Green on a Lipschitz epigraph

For a smooth compactly supported field, straighten each vertical slice of the epigraph.
Integration of a tangential derivative of the resulting Lipschitz function is zero.
Fubini and the fundamental theorem of calculus then give the graph flux.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

/-- The integral of a directional Fréchet derivative of a compactly supported Lipschitz
real function is zero. -/
theorem LipschitzWith.integral_fderiv_apply_eq_zero_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have hi := hf.continuous.integrable_of_hasCompactSupport hfc (μ := μ)
  have ht := hf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul' hfc
    (continuous_const : Continuous (fun _ : E ↦ (1 : ℝ))) v (μ := μ)
  have hzero (t : ℝ) : (∫ x, (t⁻¹ • (f (x + t • v) - f x)) * (1 : ℝ) ∂μ) = 0 := by
    simp only [mul_one, smul_eq_mul]
    have hshift : Integrable (fun x ↦ f (x + t • v)) μ :=
      (hf.continuous.comp (continuous_add_const _)).integrable_of_hasCompactSupport
        (hfc.comp_homeomorph (Homeomorph.addRight (t • v)))
    rw [integral_const_mul, integral_sub hshift hi, integral_add_right_eq_self, sub_self, mul_zero]
  have hlimit : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x, lineDeriv ℝ f x v ∂μ)) := by
    have heq : (fun t : ℝ ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * (1 : ℝ) ∂μ) =
        (fun _ ↦ (0 : ℝ)) := funext hzero
    rw [heq] at ht
    simpa only [mul_one] using ht
  have hz := tendsto_nhds_unique hlimit tendsto_const_nhds
  exact (integral_congr_ae ((hf.ae_differentiableAt (μ := μ)).mono
    fun x hx ↦ (hx.lineDeriv_eq_fderiv (v := v)).symm)).trans hz

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "V'" => EuclideanSpace ℝ (Fin d)

private def raisedGraph (g : V' → ℝ) (x : V') (s : ℝ) : V :=
  snocLast x (g x + s)

private theorem lipschitzWith_raisedGraph {g : V' → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) (s : ℝ) : LipschitzWith (1 + K) (fun x ↦ raisedGraph g x s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have heq : raisedGraph g x s - raisedGraph g y s = snocLast (x - y) (g x - g y) := by
    ext i
    induction i using Fin.lastCases <;> simp [raisedGraph, PiLp.sub_apply, add_sub_add_right_eq_sub]
  rw [heq]
  calc
    ‖snocLast (x - y) (g x - g y)‖ ≤ ‖x - y‖ + |g x - g y| := norm_snocLast_le _ _
    _ ≤ ‖x - y‖ + (K : ℝ) * ‖x - y‖ := by
      gcongr
      simpa only [Real.norm_eq_abs] using hg.norm_sub_le x y
    _ = ((1 + K : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

private theorem integral_castSucc_deriv_add_graph_slope_eq_zero {g : V' → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (s : ℝ) (i : Fin d) :
    (∫ x, fderiv ℝ f (raisedGraph g x s) (single i.castSucc 1) +
      fderiv ℝ g x (single i 1) * fderiv ℝ f (raisedGraph g x s) (single (Fin.last d) 1)) = 0 := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  let F (x : V') := f (raisedGraph g x s)
  have hF : LipschitzWith (L * (1 + K)) F := hL.comp (lipschitzWith_raisedGraph hg s)
  have hFc : HasCompactSupport F := by
    have h := hasCompactSupport_comp_snocLast_graph (g := fun x ↦ g x + s) hfc
    exact h
  refine (integral_congr_ae ((hg.ae_differentiableAt (μ := volume)).mono fun x hx ↦ ?_)).trans
    (hF.integral_fderiv_apply_eq_zero_of_hasCompactSupport hFc (single i 1))
  let A := ((initLastL d).symm : V' × ℝ →L[ℝ] V).comp
    ((ContinuousLinearMap.id ℝ V').prod (fderiv ℝ g x))
  have hD : HasFDerivAt (fun y ↦ raisedGraph g y s) A x :=
    (initLastL d).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hx.hasFDerivAt.add_const s))
  have h := (hf.differentiable one_ne_zero (raisedGraph g x s)).hasFDerivAt.comp x hD
  rw [show fderiv ℝ F x = _ from h.fderiv, ContinuousLinearMap.comp_apply,
    show A (single i 1) = _ from snocLast_add_fderiv_apply_single x i,
    map_add, map_smul, smul_eq_mul]

private theorem exists_integrable_raisedGraph_deriv {g : V' → ℝ} (hg : Continuous g)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ R > 0,
      (∀ (x : V') (s : ℝ), R < s → fderiv ℝ f (raisedGraph g x s) = 0) ∧
      ∀ (q : V' → ℝ) (M : ℝ), Measurable q → (∀ x, ‖q x‖ ≤ M) → ∀ w : V,
        Integrable (fun z : V' × ℝ ↦
          q z.1 * fderiv ℝ f (raisedGraph g z.1 z.2) w)
          (volume.prod (volume.restrict (Ioc (0 : ℝ) R))) := by
  obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_closedBall (0 : V)
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : V') R₀).exists_bound_of_continuousOn
    hg.continuousOn
  obtain ⟨M₀, hM₀⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  let R := max (R₀ + Cg) 0 + 1
  have hR : 0 < R := zero_lt_one.trans_le (le_add_of_nonneg_left (le_max_right _ _))
  have hsupport (x : V') (s : ℝ) (hx : raisedGraph g x s ∈ tsupport f) :
      x ∈ Metric.closedBall 0 R₀ ∧ s ≤ R := by
    have hnorm : ‖raisedGraph g x s‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ hx)
    have hxR : x ∈ Metric.closedBall 0 R₀ := by
      have hh := (norm_init_le (raisedGraph g x s)).trans hnorm
      simpa [raisedGraph, mem_closedBall_zero_iff] using hh
    have hs := (abs_apply_last_le (raisedGraph g x s)).trans hnorm
    have hs' : |g x + s| ≤ R₀ := by simpa [raisedGraph] using hs
    have hCg' : |g x| ≤ Cg := by simpa only [Real.norm_eq_abs] using hCg x hxR
    refine ⟨hxR, ?_⟩
    dsimp only [R]
    linarith only [le_abs_self (g x + s), neg_abs_le (g x), hs', hCg',
      le_max_left (R₀ + Cg) 0]
  refine ⟨R, hR, fun x s hs ↦ fderiv_of_notMem_tsupport ℝ
    fun h ↦ hs.not_ge (hsupport x s h).2, ?_⟩
  intro q M hqm hMq w
  let K : Set (V' × ℝ) := Metric.closedBall 0 R₀ ×ˢ univ
  let μ : Measure (V' × ℝ) := volume.prod (volume.restrict (Ioc (0 : ℝ) R))
  let A (z : V' × ℝ) := q z.1 * fderiv ℝ f (raisedGraph g z.1 z.2) w
  have hK : μ K < ⊤ := by
    dsimp only [K, μ]
    rw [Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : V') R₀).measure_lt_top
      measure_Ioc_lt_top
  have hΦ : Continuous (fun z : V' × ℝ ↦ raisedGraph g z.1 z.2) :=
    continuous_snocLast.comp (continuous_fst.prodMk
      ((hg.comp continuous_fst).add continuous_snd))
  have hAm : Measurable A :=
    (hqm.comp measurable_fst).mul
      (((hf.continuous_fderiv one_ne_zero).comp hΦ).clm_apply continuous_const).measurable
  have hnM : 0 ≤ M := (norm_nonneg (q 0)).trans (hMq 0)
  have hbound (z : V' × ℝ) : ‖A z‖ ≤ M * (M₀ * ‖w‖) := by
    rw [show A z = _ from rfl, norm_mul]
    exact mul_le_mul (hMq _) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM₀ _) (norm_nonneg _))) (norm_nonneg _) hnM
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (IntegrableOn.of_bound hK hAm.aestronglyMeasurable _ (ae_of_all _ hbound)) ?_
  intro z hz
  have hnot : raisedGraph g z.1 z.2 ∉ tsupport f := fun h ↦ hz
    ⟨(hsupport z.1 z.2 h).1, mem_univ _⟩
  simp [fderiv_of_notMem_tsupport ℝ hnot]

/-- A horizontal component of Gauss–Green on a Lipschitz epigraph for a smooth
compactly supported function. The right side is the horizontal component of the graph
flux, with its normalization canceled by the surface density. -/
theorem integral_fderiv_castSucc_epigraph_of_lipschitzWith {g : V' → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {f : V → ℝ} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (i : Fin d) :
    (∫ y in epigraph g, fderiv ℝ f y (single i.castSucc 1)) =
      ∫ x, f (snocLast x (g x)) * fderiv ℝ g x (single i 1) := by
  obtain ⟨R, hR, hout, hInt⟩ := exists_integrable_raisedGraph_deriv hg.continuous hf hfc
  let ν := volume.restrict (Ioc (0 : ℝ) R)
  let q (x : V') := fderiv ℝ g x (single i 1)
  let a (x : V') (s : ℝ) := fderiv ℝ f (raisedGraph g x s) (single i.castSucc 1)
  let b (x : V') (s : ℝ) := q x * fderiv ℝ f (raisedGraph g x s) (single (Fin.last d) 1)
  have hqm : Measurable q := measurable_fderiv_apply_const ℝ g _
  have hq (x : V') : ‖q x‖ ≤ K := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hg
  have ha : Integrable (Function.uncurry a) (volume.prod ν) := by
    change Integrable (fun z : V' × ℝ ↦ fderiv ℝ f (raisedGraph g z.1 z.2) (single i.castSucc 1)) _
    simpa only [one_mul] using
      hInt (fun _ ↦ 1) 1 measurable_const (fun _ ↦ by simp) (single i.castSucc 1)
  have hb : Integrable (Function.uncurry b) (volume.prod ν) :=
    hInt q K hqm hq _
  have hzero : (∫ x, ∫ s, a x s + b x s ∂ν) = 0 := by
    rw [integral_integral_swap (ha.add hb)]
    simp only [integral_castSucc_deriv_add_graph_slope_eq_zero hg hf hfc, integral_zero, a, b, q]
  have htail (x : V') (w : V) : (∫ s, fderiv ℝ f (raisedGraph g x s) w ∂ν) =
      ∫ s in Ioi (0 : ℝ), fderiv ℝ f (raisedGraph g x s) w := by
    symm
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun s hs ↦ by
        have hs' : R < s := lt_of_not_ge fun h ↦ hs.2 ⟨hs.1, h⟩
        simp [hout x s hs'])
  have hfc' : ContDiffOnClosure ℝ 1 f (epigraph g) :=
    hf.contDiffOn.contDiffOnClosure (isOpen_epigraph hg.continuous)
  have hf₀ : ContinuousOn f (closure (epigraph g)) := hf.continuous.continuousOn
  have hA : (∫ x, ∫ s, a x s ∂ν) =
      ∫ y in epigraph g, fderiv ℝ f y (single i.castSucc 1) := by
    rw [integral_epigraph_eq hg.continuous
      (integrableOn_fderiv_apply_epigraph hg.continuous hfc hfc' _)]
    apply integral_congr_ae
    filter_upwards with x
    exact (htail x _).trans (integral_Ioi_comp_add_left
      (fun y ↦ fderiv ℝ f (snocLast x y) (single i.castSucc 1)) (g x))
  obtain ⟨M, hM⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  have hB : (∫ x, ∫ s, b x s ∂ν) =
      -(∫ x, f (snocLast x (g x)) * q x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have hV := integral_Ioi_fderiv_last_eq hg.continuous hfc hf₀ hfc' (fun y _ ↦ hM y) x
    change ∫ s, q x * fderiv ℝ f (raisedGraph g x s) (single (Fin.last d) 1) ∂ν = _
    have hV' := (htail x (single (Fin.last d) 1)).trans
      ((integral_Ioi_comp_add_left
        (fun y ↦ fderiv ℝ f (snocLast x y) (single (Fin.last d) 1)) (g x)).trans hV)
    rw [integral_const_mul, hV']
    ring
  have hsum : (∫ x, ∫ s, a x s + b x s ∂ν) =
      (∫ x, ∫ s, a x s ∂ν) + (∫ x, ∫ s, b x s ∂ν) := by
    have h := integral_integral_add ha hb
    simp only [Function.uncurry_apply_pair] at h
    exact h
  rw [hsum, hA, hB] at hzero
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hzero)


/-- Gauss–Green for a smooth compactly supported vector field on an open Lipschitz epigraph.
The flux is expressed using the unnormalized outward normal in graph coordinates. -/
theorem integral_div_epigraph_of_lipschitzWith {g : V' → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {F : V → V} (hFc : HasCompactSupport F) (hF : ContDiff ℝ 1 F) :
    ∫ y in epigraph g, div F y
      = ∫ x, ⟪F (snocLast x (g x)), snocLast (gradient g x) (-1)⟫_ℝ := by
  have hgc := hg.continuous
  have ho := isOpen_epigraph hgc
  let f (j : Fin (d + 1)) (x : V) := F x j
  have hf (j : Fin (d + 1)) : ContDiff ℝ 1 (f j) := by
    change ContDiff ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ F)
    exact (EuclideanSpace.proj j).contDiff.comp hF
  have hfc (j : Fin (d + 1)) : HasCompactSupport (f j) :=
    hFc.comp_left (g := fun v : V ↦ v j) rfl
  have hf₁ (j : Fin (d + 1)) : ContDiffOnClosure ℝ 1 (f j) (epigraph g) :=
    (hf j).contDiffOn.contDiffOnClosure ho
  have hint (j : Fin (d + 1)) : IntegrableOn (fun y ↦ fderiv ℝ (f j) y (single j 1))
      (epigraph g) :=
    integrableOn_fderiv_apply_epigraph hgc (hfc j) (hf₁ j) _
  have hdiv (y : V) : div F y = ∑ j, fderiv ℝ (f j) y (single j 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := ((EuclideanSpace.proj j).hasFDerivAt.comp y
      (hF.differentiable one_ne_zero y).hasFDerivAt).fderiv
    rw [show f j = (EuclideanSpace.proj j) ∘ F from rfl, h]
    rfl
  have hlast : (∫ y in epigraph g, fderiv ℝ (f (Fin.last d)) y (single (Fin.last d) 1)) =
      -∫ x, f (Fin.last d) (snocLast x (g x)) := by
    obtain ⟨M, hM⟩ := ((hfc (Fin.last d)).fderiv ℝ).exists_bound_of_continuous
      ((hf _).continuous_fderiv one_ne_zero)
    rw [integral_epigraph_eq hgc (hint _), ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦
      integral_Ioi_fderiv_last_eq hgc (hfc _) (hf _).continuous.continuousOn
        (hf₁ _) (fun y _ ↦ hM y) x)
  rw [setIntegral_congr_fun ho.measurableSet (fun y _ ↦ hdiv y),
    integral_finsetSum _ (fun j _ ↦ hint j), Fin.sum_univ_castSucc, hlast]
  simp_rw [fun i : Fin d ↦ integral_fderiv_castSucc_epigraph_of_lipschitzWith hg
    (hfc i.castSucc) (hf i.castSucc) i]
  have hingraph (j : Fin (d + 1)) : Integrable (fun x ↦ f j (snocLast x (g x))) :=
    ((hf j).continuous.comp (continuous_snocLast_graph hgc)).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_snocLast_graph (hfc j))
  have hint_i (i : Fin d) : Integrable (fun x ↦
      f i.castSucc (snocLast x (g x)) * fderiv ℝ g x (single i 1)) := by
    refine (hingraph i.castSucc).mul_bdd (c := (K : ℝ))
      (measurable_fderiv_apply_const ℝ g _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    calc
      ‖fderiv ℝ g x (single i 1)‖ ≤ ‖fderiv ℝ g x‖ * ‖(single i 1 : V')‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ K := by
        rw [PiLp.norm_single, norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hg
  have hrhs : (∫ x, ⟪F (snocLast x (g x)), snocLast (gradient g x) (-1)⟫_ℝ)
      = ∫ x, (∑ i : Fin d, f i.castSucc (snocLast x (g x)) * fderiv ℝ g x (single i 1)) +
        -f (Fin.last d) (snocLast x (g x)) := by
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [inner_snocLast_neg_one, gradient_apply, f])
  rw [hrhs, integral_add (integrable_finsetSum _ fun i _ ↦ hint_i i) (hingraph _).fun_neg,
    integral_finsetSum _ (fun i _ ↦ hint_i i), integral_neg]

/-- Gauss–Green after a rigid change of frame on a Lipschitz epigraph. -/
theorem integral_div_graphEpigraph_of_lipschitzWith (T : V ≃ᵃⁱ[ℝ] V)
    {g : V' → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {F : V → V} (hFc : HasCompactSupport F) (hF : ContDiff ℝ 1 F) :
    ∫ y in T ⁻¹' epigraph g, div F y
      = ∫ x, ⟪F (T.symm (snocLast x (g x))),
          T.linearIsometryEquiv.symm (snocLast (gradient g x) (-1))⟫_ℝ := by
  let G (z : V) := T.linearIsometryEquiv (F (T.symm z))
  have hGc : HasCompactSupport G :=
    (hFc.comp_left (g := T.linearIsometryEquiv) (map_zero _)).comp_homeomorph T.symm.toHomeomorph
  have hG : ContDiff ℝ 1 G :=
    T.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.comp
      (hF.comp (contDiff_affineIsometryEquiv T.symm))
  have hdiv (y : V) : div F y = div G (T y) := by
    have hd := hF.differentiable one_ne_zero y
    change div F y = div (fun z ↦ T.linearIsometryEquiv (F (T.symm z))) (T y)
    rw [div_comp_affineIsometryEquiv T (by simpa using hd), T.symm_apply_apply]
  rw [setIntegral_congr_fun ((isOpen_epigraph hg.continuous).preimage T.continuous).measurableSet
    (fun y _ ↦ hdiv y), T.setIntegral_comp (fun z ↦ div G z),
    integral_div_epigraph_of_lipschitzWith hg hGc hG]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [G, LinearIsometryEquiv.inner_map_eq_flip])

/-- The graph surface density is measurable for a Lipschitz function. -/
theorem measurable_graphDensity (g : V' → ℝ) : Measurable (graphDensity g) := by
  have hg : Measurable (gradient g) :=
    (InnerProductSpace.toDual ℝ V').symm.continuous.measurable.comp (measurable_fderiv ℝ g)
  unfold graphDensity
  exact (continuous_const.add (continuous_norm.pow 2) |>.sqrt).measurable.comp hg

/-- The outward unit normal of a Lipschitz graph is a measurable vector field. -/
theorem measurable_graphNormal (T : V ≃ᵃⁱ[ℝ] V) (g : V' → ℝ) :
    Measurable (graphNormal T g) := by
  have h := (continuous_init.comp T.continuous).measurable
  have hg : Measurable (gradient g) :=
    (InnerProductSpace.toDual ℝ V').symm.continuous.measurable.comp (measurable_fderiv ℝ g)
  unfold graphNormal
  refine ((measurable_graphDensity g).comp h).inv.smul ?_
  exact T.linearIsometryEquiv.symm.continuous.measurable.comp
    (continuous_snocLast.measurable.comp ((hg.comp h).prodMk measurable_const))

/-- The density of graph arclength or surface area is bounded by the Lipschitz constant. -/
theorem graphDensity_le_of_lipschitzWith {g : V' → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (x : V') : graphDensity g x ≤ Real.sqrt (1 + (K : ℝ) ^ 2) := by
  unfold graphDensity
  apply Real.sqrt_le_sqrt
  rw [norm_gradient_eq]
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hg

/-- The weighted graph measure of a bounded piece of a Lipschitz graph is finite. -/
theorem isFiniteMeasure_graphMeasure_of_lipschitzWith (T : V ≃ᵃⁱ[ℝ] V) {g : V' → ℝ}
    {K : NNReal} (hg : LipschitzWith K g) {s : Set V'} (hs : Bornology.IsBounded s) :
    IsFiniteMeasure (graphMeasure T g s) := by
  refine ⟨?_⟩
  rw [graphMeasure_apply hg.continuous s MeasurableSet.univ, preimage_univ, inter_univ]
  have ht : ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * volume s < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.measure_lt_top
  refine lt_of_le_of_lt ?_ ht
  rw [← setLIntegral_const]
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (graphDensity_le_of_lipschitzWith hg x)

/-- Integration against the graph measure is weighted integration over its parameters. -/
theorem integral_graphMeasure_of_lipschitzWith (T : V ≃ᵃⁱ[ℝ] V) {g : V' → ℝ}
    {K : NNReal} (hg : LipschitzWith K g) (s : Set V') {f : V → ℝ}
    (hm : AEStronglyMeasurable f (graphMeasure T g s)) :
    ∫ x, f x ∂graphMeasure T g s
      = ∫ x in s, graphDensity g x * f (graphParam T g x) := by
  rw [graphMeasure, integral_map (continuous_graphParam hg.continuous).aemeasurable hm]
  have h := integral_withDensity_eq_integral_smul (μ := volume.restrict s)
    (measurable_graphDensity g).real_toNNReal (fun x ↦ f (graphParam T g x))
  simp only [ENNReal.ofReal] at h ⊢
  rw [h]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (graphDensity_pos x).le, smul_eq_mul])


end EuclideanSpace

open EuclideanSpace

/-- Gauss–Green in a Lipschitz boundary chart. The field is smooth and supported
inside the chart ball. The boundary term uses the weighted graph measure and outward
unit normal. -/
theorem IsBoundaryGraphAt.integral_div_eq_graphMeasure_of_lipschitzWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (h : Ω ∩ Metric.ball x₀ r = Metric.ball x₀ r ∩ T ⁻¹' epigraph g)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hFs : tsupport F ⊆ Metric.ball x₀ r) (hF : ContDiff ℝ 1 F) :
    ∫ y in Ω, div F y
      = ∫ x, ⟪F x, graphNormal T g x⟫_ℝ ∂graphMeasure T g (graphDomain T g x₀ r) := by
  have hFc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_tsupport F).trans (hFs.trans Metric.ball_subset_closedBall))
  have hV := (isOpen_epigraph hg.continuous).preimage T.continuous
  have hdivZero (y : EuclideanSpace ℝ (Fin (d + 1))) (hy : y ∉ Metric.ball x₀ r) :
      div F y = 0 := by
    rw [div, fderiv_of_notMem_tsupport ℝ (fun h ↦ hy (hFs h))]
    simp
  have hsub (s : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hs : MeasurableSet s) :
      (∫ y in s, div F y) = ∫ y in s ∩ Metric.ball x₀ r, div F y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs inter_subset_left
      fun y hy ↦ hdivZero y (fun hb ↦ hy.2 ⟨hy.1, hb⟩)
  rw [hsub Ω hΩ.measurableSet, h, inter_comm, ← hsub _ hV.measurableSet,
    integral_div_graphEpigraph_of_lipschitzWith T hg hFc hF,
    integral_graphMeasure_of_lipschitzWith T hg _ (hF.continuous.aestronglyMeasurable.inner
      (measurable_graphNormal T g).aestronglyMeasurable)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [graphNormal, init_apply_graphParam, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ (graphDensity_ne_zero _), one_mul]
    rfl
  · have hF0 : F (graphParam T g x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hFs hmem)
    rw [hF0, inner_zero_left, mul_zero]
