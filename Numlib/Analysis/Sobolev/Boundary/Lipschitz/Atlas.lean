/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphOverlap
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.ContDiffDomain
import Numlib.Analysis.Sobolev.Boundary.GaussGreen.ClosureGaussGreen

/-!
# Surface measure, outward normals and Gauss–Green for Lipschitz atlases
-/

open Bornology Filter MeasureTheory Set TopologicalSpace EuclideanSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (d + 1))
local notation "𝔼'" => EuclideanSpace ℝ (Fin d)

/-- A finite Lipschitz graph cover of the boundary with a smooth subordinate partition. -/
structure LipschitzGraphAtlas (d : ℕ) (Ω : Set 𝔼) where
  /-- Number of graph charts. -/
  n : ℕ
  /-- Centers of the chart balls. -/
  x : Fin n → 𝔼
  /-- Radii of the chart balls. -/
  r : Fin n → ℝ
  /-- Rigid coordinate frame of each chart. -/
  T : Fin n → (𝔼 ≃ᵃⁱ[ℝ] 𝔼)
  /-- Graph defining each chart. -/
  g : Fin n → 𝔼' → ℝ
  /-- Lipschitz constants of the graphs. -/
  K : Fin n → NNReal
  /-- The graph functions are Lipschitz. -/
  lip : ∀ i, LipschitzWith (K i) (g i)
  /-- The domain is the strict epigraph in each chart ball. -/
  graph : ∀ i, Ω ∩ Metric.ball (x i) (r i) =
    Metric.ball (x i) (r i) ∩ T i ⁻¹' epigraph (g i)
  /-- The interior cutoff. -/
  η : 𝔼 → ℝ
  /-- The boundary chart cutoffs. -/
  θ : Fin n → 𝔼 → ℝ
  /-- The interior cutoff is smooth. -/
  η_smooth : ContDiff ℝ ∞ η
  /-- The boundary chart cutoffs are smooth. -/
  θ_smooth : ∀ i, ContDiff ℝ ∞ (θ i)
  /-- Boundary cutoffs are nonnegative. -/
  θ_nonneg : ∀ i y, 0 ≤ θ i y
  /-- Partition of unity. -/
  part : ∀ y, η y + ∑ i, θ i y = 1
  /-- The interior cutoff has support away from the boundary. -/
  η_interior : Disjoint (tsupport η) (frontier Ω)
  /-- The boundary cutoffs have compact support. -/
  θ_compact : ∀ i, HasCompactSupport (θ i)
  /-- Each boundary cutoff is supported in its chart ball. -/
  θ_support : ∀ i, tsupport (θ i) ⊆ Metric.ball (x i) (r i)

/-- The boundary of a bounded Lipschitz domain admits a finite Lipschitz atlas. -/
theorem IsLipschitzDomain.exists_lipschitzGraphAtlas {Ω : Set 𝔼} (hΩ : IsLipschitzDomain Ω)
    (hb : Bornology.IsBounded Ω) : Nonempty (LipschitzGraphAtlas d Ω) := by
  obtain ⟨s, hs, hcov⟩ := hΩ.isBoundaryOfClass.exists_finite_cover hb
  let e := s.equivFin
  have hq (i : Fin s.card) : ∃ (T : 𝔼 ≃ᵃⁱ[ℝ] 𝔼) (g : 𝔼' → ℝ) (K : NNReal),
      LipschitzWith K g ∧ Ω ∩ Metric.ball (e.symm i).1.1 (e.symm i).1.2 =
        Metric.ball (e.symm i).1.1 (e.symm i).1.2 ∩ T ⁻¹' epigraph g := by
    obtain ⟨T, g, ⟨K, hK⟩, heq⟩ := (hs _ (e.symm i).2).2.2
    exact ⟨T, g, K, hK, heq⟩
  choose T g K hlip hgraph using hq
  have hcov' : frontier Ω ⊆ ⋃ i : Fin s.card, Metric.ball (e.symm i).1.1 (e.symm i).1.2 := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hcov hy)
    refine mem_iUnion.2 ⟨e ⟨q, hq⟩, ?_⟩
    simpa using hyq
  have hK : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨η, θ, hη, hθ, _, hθI, hpart, hc, hsub, hdisj⟩ :=
    hK.exists_contDiff_partitionOfUnity (fun _ ↦ Metric.isOpen_ball) hcov'
  exact ⟨⟨s.card, fun i ↦ (e.symm i).1.1, fun i ↦ (e.symm i).1.2, T, g, K, hlip,
    hgraph, η, θ, hη, hθ, (fun i y ↦ (hθI i y).1), hpart, hdisj, hc, hsub⟩⟩

namespace LipschitzGraphAtlas

/-- Arclength or surface area contributed by the unweighted graph of one chart. -/
def localMeasure {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (i : Fin a.n) : Measure 𝔼 :=
  graphMeasure (a.T i) (a.g i) (graphDomain (a.T i) (a.g i) (a.x i) (a.r i))

/-- Surface measure assembled from the weighted graphs. -/
def measure {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    : Measure 𝔼 :=
  ∑ i, (a.localMeasure i).withDensity (fun x ↦ ENNReal.ofReal (a.θ i x))

/-- The outward unit normal almost everywhere, obtained by the partition sum of chart normals. -/
def normal {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (x : 𝔼) : 𝔼 :=
  ∑ i, a.θ i x • graphNormal (a.T i) (a.g i) x

private theorem isFiniteMeasure_localMeasure {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (i : Fin a.n) : IsFiniteMeasure (a.localMeasure i) :=
  isFiniteMeasure_graphMeasure_of_lipschitzWith _ (a.lip i) (isBounded_graphDomain _ _)

private theorem isFiniteMeasure_measure {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    : IsFiniteMeasure a.measure := by
  classical
  have hi (i : Fin a.n) : IsFiniteMeasure ((a.localMeasure i).withDensity
      (fun x ↦ ENNReal.ofReal (a.θ i x))) := by
    let := a.isFiniteMeasure_localMeasure i
    obtain ⟨C, hC⟩ := (a.θ_compact i).exists_bound_of_continuous (a.θ_smooth i).continuous
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hC x)))) (by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  let := hi
  unfold measure
  infer_instance

private theorem ae_mem_chart {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (i : Fin a.n) :
    ∀ᵐ x ∂a.localMeasure i, x ∈ frontier Ω ∩ Metric.ball (a.x i) (a.r i) := by
  rw [localMeasure, ← IsBoundaryGraphAt.graphParam_image_graphDomain (a.lip i).continuous
    (a.graph i)]
  exact ae_mem_image_graphMeasure (a.lip i).continuous
    (measurableSet_graphDomain (a.lip i).continuous _ _)

private theorem ae_of_ae_local {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    {P : 𝔼 → Prop}
    (h : ∀ i, ∀ᵐ x ∂a.localMeasure i, P x) : ∀ᵐ x ∂a.measure, P x := by
  rw [measure, ae_finsetSum_measure_iff]
  exact fun i _ ↦ (withDensity_absolutelyContinuous _ _).ae_le (h i)

private theorem ae_mem_frontier {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    : ∀ᵐ x ∂a.measure, x ∈ frontier Ω :=
  a.ae_of_ae_local (fun i ↦ (a.ae_mem_chart i).mono fun _ hx ↦ hx.1)

private theorem sum_θ_eq_one {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    {x : 𝔼} (hx : x ∈ frontier Ω) : ∑ i, a.θ i x = 1 := by
  have hη : a.η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ disjoint_left.1 a.η_interior h hx
  simpa only [hη, zero_add] using a.part x

private theorem ae_overlap {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (i j : Fin a.n) : ∀ᵐ x ∂a.localMeasure i,
    x ∈ Metric.ball (a.x j) (a.r j) →
      graphNormal (a.T i) (a.g i) x = graphNormal (a.T j) (a.g j) x := by
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1
  rw [localMeasure, graphMeasure_restrict (a.lip i).continuous _ Metric.isOpen_ball.measurableSet,
    graphDomain, ← preimage_inter]
  apply ae_graphNormal_eq_on_overlap (a.lip i) (a.lip j)
    (Metric.isOpen_ball.inter Metric.isOpen_ball)
  exact inter_inter_preimage_epigraph_eq (a.graph i) (a.graph j)

private theorem ae_normal_eq_local {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (i : Fin a.n) :
    ∀ᵐ x ∂a.localMeasure i, a.normal x = graphNormal (a.T i) (a.g i) x := by
  filter_upwards [a.ae_mem_chart i, ae_all_iff.2 (a.ae_overlap i)] with x hx h
  unfold normal
  calc
    _ = ∑ j, a.θ j x • graphNormal (a.T i) (a.g i) x := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hxj : x ∈ Metric.ball (a.x j) (a.r j)
      · rw [h j hxj]
      · simp only [image_eq_zero_of_notMem_tsupport (fun h' ↦ hxj (a.θ_support j h')),
          zero_smul]
    _ = _ := by rw [← Finset.sum_smul, a.sum_θ_eq_one hx.1, one_smul]

/-- The atlas normal agrees with the chart normal almost everywhere on each chart ball. -/
theorem ae_normal_eq_of_mem_chart {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (j : Fin a.n) : ∀ᵐ x ∂a.measure,
    x ∈ Metric.ball (a.x j) (a.r j) → a.normal x = graphNormal (a.T j) (a.g j) x :=
  a.ae_of_ae_local fun i ↦ by
    filter_upwards [a.ae_normal_eq_local i, a.ae_overlap i j] with x hx h
    exact fun hxj ↦ hx.trans (h hxj)

private theorem measurable_normal {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    : Measurable a.normal :=
  Finset.measurable_fun_sum _ fun i _ ↦
    (a.θ_smooth i).continuous.measurable.smul (measurable_graphNormal _ _)

private theorem ae_norm_normal {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    : ∀ᵐ x ∂a.measure, ‖a.normal x‖ = 1 :=
  a.ae_of_ae_local fun i ↦ (a.ae_normal_eq_local i).mono fun x hx ↦
    hx ▸ norm_graphNormal (T := a.T i) (g := a.g i) x

/-- Gauss–Green for a smooth ambient field and the atlas surface data. -/
theorem integral_div_eq_of_contDiff {Ω : Set 𝔼} (a : LipschitzGraphAtlas d Ω)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {F : 𝔼 → 𝔼}
    (hF : ContDiff ℝ 1 F) :
    ∫ y in Ω, EuclideanSpace.div F y = ∫ x, ⟪F x, a.normal x⟫_ℝ ∂a.measure := by
  have hF₁ := hF.contDiffOn.contDiffOnClosure hΩ
  have hθ₁ : ∀ i, ContDiffOnClosure ℝ 1 (a.θ i) Ω := fun i ↦
    ((a.θ_smooth i).of_le (by simp)).contDiffOn.contDiffOnClosure hΩ
  have hθ₀₁ : ContDiffOnClosure ℝ 1 a.η Ω :=
    (a.η_smooth.of_le (by simp)).contDiffOn.contDiffOnClosure hΩ
  obtain ⟨G, hGdef⟩ : ∃ G : Fin a.n → 𝔼 → 𝔼, G = fun i y ↦ a.θ i y • F y := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀def⟩ : ∃ G₀ : 𝔼 → 𝔼, G₀ = fun y ↦ a.η y • F y := ⟨_, rfl⟩
  have hG₁ : ∀ i, ContDiffOnClosure ℝ 1 (G i) Ω := fun i ↦ by
    rw [hGdef]; exact (hθ₁ i).smul hΩ hF₁
  have hG₀₁ : ContDiffOnClosure ℝ 1 G₀ Ω := by
    rw [hG₀def]; exact hθ₀₁.smul hΩ hF₁
  -- pointwise decomposition of `div F` on `Ω`
  have hdiv : ∀ y ∈ Ω, EuclideanSpace.div F y
      = EuclideanSpace.div G₀ y + ∑ i, EuclideanSpace.div (G i) y := fun y hy ↦ by
    have hF' : DifferentiableAt ℝ F y :=
      (hF₁.1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hy)
    have hd : ∀ i, DifferentiableAt ℝ (G i) y := fun i ↦ by
      rw [hGdef]; exact ((a.θ_smooth i).differentiable (by simp) y).smul hF'
    have hd₀ : DifferentiableAt ℝ G₀ y := by
      rw [hG₀def]; exact (a.η_smooth.differentiable (by simp) y).smul hF'
    have hFeq : F = G₀ + fun y ↦ ∑ i, G i y := by
      funext z
      simp only [hGdef, hG₀def, Pi.add_apply, ← Finset.sum_smul, ← add_smul, a.part,
        one_smul]
    conv_lhs => rw [hFeq]
    rw [EuclideanSpace.div_add hd₀ (DifferentiableAt.fun_sum fun i _ ↦ hd i),
      EuclideanSpace.div_finset_sum _ fun i _ ↦ hd i]
  have hint₀ : IntegrableOn (EuclideanSpace.div G₀) Ω := hG₀₁.integrableOn_div hΩ hb
  have hint : ∀ i, IntegrableOn (EuclideanSpace.div (G i)) Ω := fun i ↦
    (hG₁ i).integrableOn_div hΩ hb
  rw [setIntegral_congr_fun hΩ.measurableSet hdiv,
    integral_add hint₀ (integrable_finsetSum _ fun i _ ↦ hint i),
    integral_finsetSum _ fun i _ ↦ hint i]
  -- the interior piece vanishes
  have h₀ : ∫ y in Ω, EuclideanSpace.div G₀ y = 0 := by
    rw [hG₀def]
    exact EuclideanSpace.integral_div_smul_eq_zero_of_disjoint_tsupport_frontier hΩ hb
      (a.η_smooth.of_le (by simp)) a.η_interior hF₁.1
  -- the chart pieces
  have hpiece : ∀ i, ∫ y in Ω, EuclideanSpace.div (G i) y
      = ∫ x, a.θ i x • ⟪F x, a.normal x⟫_ℝ ∂(a.localMeasure i) := fun i ↦ by
    rw [hGdef]
    have hGs : tsupport (fun y ↦ a.θ i y • F y) ⊆ Metric.ball (a.x i) (a.r i) :=
      (tsupport_smul_subset_left _ _).trans (a.θ_support i)
    have hG : ContDiff ℝ 1 (fun y ↦ a.θ i y • F y) :=
      ((a.θ_smooth i).of_le (by simp)).smul hF
    rw [IsBoundaryGraphAt.integral_div_eq_graphMeasure_of_lipschitzWith hΩ (a.T i)
      (a.lip i) (a.graph i) hGs hG]
    apply integral_congr_ae
    filter_upwards [a.ae_normal_eq_local i] with x hx
    rw [hx, real_inner_smul_left, smul_eq_mul]
  simp_rw [h₀, hpiece, zero_add]
  -- the atlas measure recombines
  let := a.isFiniteMeasure_measure
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hInt : Integrable (fun x ↦ ⟪F x, a.normal x⟫_ℝ) a.measure := by
    refine Integrable.of_bound (hF.continuous.aestronglyMeasurable.inner
      a.measurable_normal.aestronglyMeasurable) C ?_
    filter_upwards [a.ae_mem_frontier, a.ae_norm_normal] with x hx hn
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hn, mul_one]
      exact hC x (frontier_subset_closure hx))
  symm
  rw [measure, integral_finsetSum_measure fun i hi ↦ hInt.mono_measure
    (Finset.single_le_sum (f := fun j ↦ (a.localMeasure j).withDensity
      (fun x ↦ ENNReal.ofReal (a.θ j x))) (fun _ _ ↦ bot_le) hi)]
  apply Finset.sum_congr rfl
  intro i _
  have hm : Measurable (fun x ↦ (a.θ i x).toNNReal) :=
    (a.θ_smooth i).continuous.measurable.real_toNNReal
  have heq := integral_withDensity_eq_integral_smul (μ := a.localMeasure i) hm
    (fun x ↦ ⟪F x, a.normal x⟫_ℝ)
  simp only [ENNReal.ofReal] at heq ⊢
  rw [heq]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (a.θ_nonneg i x)])

end LipschitzGraphAtlas

namespace LipschitzGraphAtlas

/-- The surface measure and normals of the Lipschitz atlas give physical boundary data. -/
def boundaryData {U : Opens 𝔼} (a : LipschitzGraphAtlas d (U : Set 𝔼))
    (hU : IsLipschitzDomain (U : Set 𝔼)) (hb : IsBounded (U : Set 𝔼)) :
    BoundaryData U where
  σ := a.measure
  ν := a.normal
  isBounded := hb
  isFiniteMeasure := a.isFiniteMeasure_measure
  measure_compl_frontier := ae_iff.1 a.ae_mem_frontier
  aestronglyMeasurable_ν := a.measurable_normal.aestronglyMeasurable
  ae_norm_ν := a.ae_norm_normal
  integral_div_eq := fun _ hF₀ hF₁ ↦ by
    let := a.isFiniteMeasure_measure
    exact EuclideanSpace.integral_div_eq_of_hasUniformSmoothDensity hb
      (hU.hasUniformSmoothDensity hb ENNReal.one_ne_top)
      (a.ae_mem_frontier.mono fun _ hx ↦ frontier_subset_closure hx)
      a.measurable_normal.aestronglyMeasurable a.ae_norm_normal
      (fun _ hF ↦ a.integral_div_eq_of_contDiff U.isOpen hb hF) hF₀ hF₁

/-- A smooth weighted sum of inward chart directions, with reversed sign and a common
scaling, gives a strictly outward transversal field for the Lipschitz atlas. -/
theorem hasTransversalField {U : Opens 𝔼} (a : LipschitzGraphAtlas d (U : Set 𝔼))
    (hU : IsLipschitzDomain (U : Set 𝔼)) (hb : IsBounded (U : Set 𝔼)) :
    (a.boundaryData hU hb).HasTransversalField := by
  change ∃ w : 𝔼 → 𝔼, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
    ∀ᵐ x ∂a.measure, 1 ≤ ⟪w x, a.normal x⟫_ℝ
  let M (i : Fin a.n) := Real.sqrt (1 + (a.K i : ℝ) ^ 2)
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range M).bddAbove
  let c := max c₀ 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMc (i : Fin a.n) : M i ≤ c := (hc₀ ⟨i, rfl⟩).trans (le_max_left _ _)
  let v (i : Fin a.n) : 𝔼 :=
    (a.T i).linearIsometryEquiv.symm (-EuclideanSpace.single (Fin.last d) (1 : ℝ))
  refine ⟨fun x ↦ c • ∑ i, a.θ i x • v i, ?_, ?_, ?_⟩
  · have h1 (i : Fin a.n) : ContDiff ℝ 1 (a.θ i) := (a.θ_smooth i).of_le (by simp)
    have h2 : ContDiff ℝ 1 fun x ↦ ∑ i, a.θ i x • v i :=
      ContDiff.sum fun i _ ↦ (h1 i).smul_const (v i)
    exact h2.const_smul c
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i ↦ a.θ_compact i) fun x hx ↦ ?_
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    refine hx ?_
    change c • ∑ i, a.θ i x • v i = 0
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [image_eq_zero_of_notMem_tsupport (hnot i), zero_smul],
      smul_zero]
  · filter_upwards [a.ae_mem_frontier, ae_all_iff.2 a.ae_normal_eq_of_mem_chart] with x hx hν
    have key (i : Fin a.n) : a.θ i x * c⁻¹ ≤ a.θ i x * ⟪v i, a.normal x⟫_ℝ := by
      by_cases hs : x ∈ tsupport (a.θ i)
      · refine mul_le_mul_of_nonneg_left ?_ (a.θ_nonneg i x)
        rw [hν i (a.θ_support i hs)]
        change c⁻¹ ≤ ⟪(a.T i).linearIsometryEquiv.symm (-single (Fin.last d) 1),
          graphNormal (a.T i) (a.g i) x⟫_ℝ
        rw [IsContDiffDomain.inner_symm_neg_single_last_graphNormal]
        exact inv_anti₀ (graphDensity_pos (g := a.g i) (init (a.T i x)))
          ((graphDensity_le_of_lipschitzWith (a.lip i) _).trans (hMc i))
      · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
    calc
      (1 : ℝ) = c * ∑ i, a.θ i x * c⁻¹ := by
        rw [← Finset.sum_mul, a.sum_θ_eq_one hx, one_mul, mul_inv_cancel₀ hc.ne']
      _ ≤ c * ∑ i, a.θ i x * ⟪v i, a.normal x⟫_ℝ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ key i) hc.le
      _ = ⟪c • ∑ i, a.θ i x • v i, a.normal x⟫_ℝ := by
        rw [real_inner_smul_left, sum_inner]
        simp_rw [real_inner_smul_left]

end LipschitzGraphAtlas

namespace IsLipschitzDomain

/-- A finite Lipschitz graph atlas chosen for the boundary. -/
def lipschitzGraphAtlas {U : Opens 𝔼} (hU : IsLipschitzDomain (U : Set 𝔼))
    (hb : IsBounded (U : Set 𝔼)) : LipschitzGraphAtlas d (U : Set 𝔼) :=
  Classical.choice (hU.exists_lipschitzGraphAtlas hb)

/-- Boundary surface measure, outward normal and Gauss–Green on a bounded Lipschitz domain. -/
def boundaryData {U : Opens 𝔼} (hU : IsLipschitzDomain (U : Set 𝔼))
    (hb : IsBounded (U : Set 𝔼)) : BoundaryData U := (hU.lipschitzGraphAtlas hb).boundaryData hU hb

/-- The bounded Sobolev trace and its Green identity on a bounded Lipschitz domain. -/
def traceFamily {U : Opens 𝔼} (hU : IsLipschitzDomain (U : Set 𝔼))
    (hb : IsBounded (U : Set 𝔼)) : (hU.boundaryData hb).TraceFamily :=
  BoundaryData.traceFamily _ ((hU.lipschitzGraphAtlas hb).hasTransversalField hU hb)
    (fun _ _ hp ↦ hU.hasSmoothDensity hb hp) fun _ _ hp ↦ hU.hasUniformSmoothDensity hb hp

end IsLipschitzDomain
