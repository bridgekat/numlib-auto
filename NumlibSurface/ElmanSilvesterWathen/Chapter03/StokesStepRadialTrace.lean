/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import Numlib.Analysis.Sobolev.Boundary.LipschitzKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepExteriorReciprocity

/-!
# The physical no-slip trace on the two step corner rays

The polar endpoint parametrizations preserve Euclidean arclength exactly.
They pull the full Sobolev velocity trace of the prescribed step solution
back to the zero function in the radius variable. Localization identifies
the same trace with any representative continuous in a neighborhood of
the wall, so the exterior reciprocity theorem can use the weak inlet
boundary data directly for its no-slip condition.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The radial trace is an
  almost-everywhere Sobolev assertion. A continuous representative gives
  pointwise no-slip, and the corner expansion requires further regularity.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "basisE" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" a "]" => StokesReferenceData.essentialBoundary (example_3_1_2 a)
local notation "β" => (3 * Real.pi / 4)
local notation "X" => stokesStepCornerAnnularPoint
local notation "J" => Ioo (0 : ℝ) 1

/-- The lower angular endpoint runs down the vertical wall of the step. -/
theorem stokesStepCornerAnnularPoint_neg_wall (r : ℝ) :
    X r (-β) = EuclideanSpace.single (1 : Fin 2) (-r) := by
  have hangle : -β + Real.pi / 4 = -(Real.pi / 2) := by ring
  simp only [stokesStepCornerAnnularPoint, Curvilinear.polarPoint, hangle,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
    mul_zero, mul_neg, mul_one, zero_smul, zero_add, EuclideanSpace.basisFun_apply]
  ext j
  fin_cases j <;> simp [EuclideanSpace.single, PiLp.smul_apply]

/-- The upper angular endpoint runs left along the horizontal wall. -/
theorem stokesStepCornerAnnularPoint_pos_wall (r : ℝ) :
    X r β = EuclideanSpace.single (0 : Fin 2) (-r) := by
  have hangle : β + Real.pi / 4 = Real.pi := by ring
  simp only [stokesStepCornerAnnularPoint, Curvilinear.polarPoint, hangle,
    Real.cos_pi, Real.sin_pi, mul_zero, mul_neg, mul_one, zero_smul,
    add_zero, EuclideanSpace.basisFun_apply]
  ext j
  fin_cases j <;> simp [EuclideanSpace.single, PiLp.smul_apply]

/-- Radius along either physical wall is Euclidean arclength. -/
theorem stokesStepCornerRay_isometry {θ : ℝ} (hθ : θ ∈ ({-β, β} : Set ℝ)) :
    Isometry (fun r ↦ X r θ) := by
  have single_isometry (i : Fin 2) : Isometry (fun r : ℝ ↦ EuclideanSpace.single i (-r)) := by
    refine isometry_iff_dist_eq.2 fun r s ↦ ?_
    change dist (PiLp.single 2 i (-r) : V) (PiLp.single 2 i (-s) : V) = dist r s
    rw [PiLp.dist_single_same, dist_neg_neg]
  rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
  · simpa only [stokesStepCornerAnnularPoint_neg_wall] using single_isometry 1
  · simpa only [stokesStepCornerAnnularPoint_pos_wall] using single_isometry 0

private theorem cornerEndpoint_mem_closure {r θ : ℝ} (hr : r ∈ J)
    (hθ : θ ∈ Icc (-β) β) : X r θ ∈ closure stepDomain := by
  have hcont : Continuous (X r) := by
    unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
    fun_prop
  have hp : -β ≠ β := ne_of_lt (by linarith [Real.pi_pos])
  rw [← closure_Ioo hp] at hθ
  change θ ∈ (X r) ⁻¹' closure stepDomain
  have hsub : Ioo (-β) β ⊆ (X r) ⁻¹' closure stepDomain :=
    fun t ht ↦ subset_closure (stokesStepCornerAnnularPoint_mem hr.1 hr.2 ht)
  exact closure_minimal hsub (isClosed_closure.preimage hcont) hθ

private theorem cornerRay_coords (r : ℝ) {θ : ℝ}
    (hθ : θ ∈ ({-β, β} : Set ℝ)) :
    ((X r θ) 0 = 0 ∧ (X r θ) 1 = -r) ∨
    ((X r θ) 0 = -r ∧ (X r θ) 1 = 0) := by
  rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
  · left
    simp [stokesStepCornerAnnularPoint_neg_wall, EuclideanSpace.single]
  · right
    simp [stokesStepCornerAnnularPoint_pos_wall, EuclideanSpace.single]

/-- The open unit-radius portions of both rays lie on the essential
stationary walls, with the inlet and natural outlet outside these portions. -/
theorem stokesStepCornerRay_essential_noSlip (a : ℝ) {r θ : ℝ} (hr : r ∈ J)
    (hθ : θ ∈ ({-β, β} : Set ℝ)) :
    X r θ ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity (X r θ) = 0 := by
  have hβ : -β ≤ β := by linarith [Real.pi_pos]
  have hθI : θ ∈ Icc (-β) β := by
    rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
    · exact ⟨le_rfl, hβ⟩
    · exact ⟨hβ, le_rfl⟩
  have hc := cornerEndpoint_mem_closure hr hθI
  have hcoords := cornerRay_coords r hθ
  have hnonpos : (X r θ) 0 ≤ 0 ∧ (X r θ) 1 ≤ 0 := by
    rcases hcoords with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;> constructor <;>
      linarith [hr.1]
  have hnotinlet : (X r θ) 0 ≠ -1 := by
    rcases hcoords with ⟨h₀, _⟩ | ⟨h₀, _⟩ <;> rw [h₀] <;> linarith [hr.2]
  have hnotoutlet : (X r θ) 0 ≠ 5 := by linarith [hnonpos.1]
  refine ⟨⟨?_, fun h ↦ hnotoutlet h.1⟩, ?_⟩
  · rw [isOpen_stepDomain.frontier_eq]
    exact ⟨hc, fun hx ↦ hx.2 hnonpos⟩
  · simp [example_3_1_2, hnotinlet]

/-- Restricted Lebesgue radius on any measurable subset of the open wall
segment pushes forward to exactly the physical step arclength on its image. -/
theorem stokesStepCornerRay_map_volume {s : Set ℝ} (hs : MeasurableSet s) (hsJ : s ⊆ J)
    {θ : ℝ} (hθ : θ ∈ ({-β, β} : Set ℝ)) :
    Measure.map (fun r ↦ X r θ) (volume.restrict s) =
      (B).σ.restrict ((fun r ↦ X r θ) '' s) := by
  let f : ℝ → V := fun r ↦ X r θ
  have hi : Isometry f := stokesStepCornerRay_isometry hθ
  have he := hi.isClosedEmbedding.measurableEmbedding
  have hσ : (B).σ = μH[1].restrict (frontier stepDomain) :=
    stokesStepDomain_isLipschitzDomain.boundaryData_σ_eq_restrict_hausdorffArclength
      («Ω» := stokesStepOpenDomain) stokesStepDomain_bounded
  have hsub : f '' s ⊆ frontier stepDomain := by
    rintro _ ⟨r, hr, rfl⟩
    exact (stokesStepCornerRay_essential_noSlip 0 (hsJ hr) hθ).1.1
  have hm := hi.map_hausdorffMeasure (d := 1) (Or.inl (by norm_num))
  rw [hausdorffMeasure_real] at hm
  have hm' := congrArg (fun m : Measure V ↦ m.restrict (f '' s)) hm
  rw [Measure.restrict_map hi.continuous.measurable (he.measurableSet_image.2 hs),
    Set.preimage_image_eq _ hi.injective,
    Measure.restrict_restrict_of_subset (image_subset_range _ _)] at hm'
  change Measure.map f (volume.restrict s) = (B).σ.restrict (f '' s)
  rw [hσ, Measure.restrict_restrict_of_subset hsub]
  exact hm'

/-- The full physical Sobolev trace of a velocity satisfying the prescribed
essential data vanishes Lebesgue-almost everywhere in radius on both rays. -/
theorem stokesStepCornerRay_trace_noSlip {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {θ : ℝ} (hθ : θ ∈ ({-β, β} : Set ℝ)) (i : Fin 2) :
    (fun r ↦ ((T).traceL 2 ENNReal.ofNat_ne_top (u i)) (X r θ)) =ᵐ[volume.restrict J] 0 := by
  let f : ℝ → V := fun r ↦ X r θ
  have hi : Isometry f := stokesStepCornerRay_isometry hθ
  have he := hi.isClosedEmbedding.measurableEmbedding
  have hS : f '' J ⊆ Γ[a] := by
    rintro _ ⟨r, hr, rfl⟩
    exact (stokesStepCornerRay_essential_noSlip a hr hθ).1
  have hu' := hu i
  rw [stokesBoundaryTrace_apply] at hu'
  have htr := (poissonBoundaryTrace_ae_eq T Γ[a] (u i)).symm.trans hu'
  have hval : ∀ᵐ x ∂(B).σ.restrict (f '' J), ((T).traceL 2 ENNReal.ofNat_ne_top (u i)) x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hS le_rfl) htr,
      ae_restrict_mem (he.measurableSet_image.2 measurableSet_Ioo)] with x hx hxS
    obtain ⟨r, hr, rfl⟩ := hxS
    rw [hx, (stokesStepCornerRay_essential_noSlip a hr hθ).2, PiLp.zero_apply]
  have hm := stokesStepCornerRay_map_volume (s := J) measurableSet_Ioo Subset.rfl hθ
  exact he.ae_map_iff.1 (hm.symm ▸ hval)

/-- The unique prescribed weak solution has zero full Sobolev velocity trace
at almost every radius along either physical corner wall. -/
theorem example_3_1_2_existsUnique_weakSolution_with_radialTrace (a : ℝ) :
    ∃! s : U × P,
      (∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] s.1) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω s.1 = 0 ∧
      (∀ v : (stokesBoundaryTrace Ω T Γ[a]).ker,
        stokesVelocityForm Ω s.1 v - stokesPressureForm Ω s.2 v = 0) ∧
      ∀ θ ∈ ({-β, β} : Set ℝ), ∀ i : Fin 2,
        (fun r ↦ ((T).traceL 2 ENNReal.ofNat_ne_top (s.1 i)) (X r θ)) =ᵐ[volume.restrict J] 0 := by
  obtain ⟨s, ⟨ht, hd, hm⟩, hs⟩ := example_3_1_2_existsUnique_weakSolution a
  refine ⟨s, ⟨ht, hd, hm, fun _ hθ i ↦ stokesStepCornerRay_trace_noSlip ht hθ i⟩, ?_⟩
  exact fun w hw ↦ hs w ⟨hw.1, hw.2.1, hw.2.2.1⟩

private theorem stepBoundary_exists_mulL {χ : V → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    ∃ M : Lp ℝ 2 ((B).σ) →L[ℝ] Lp ℝ 2 ((B).σ),
      ∀ v, (M v : V → ℝ) =ᵐ[(B).σ] fun x ↦ χ x * v x := by
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ
  have hmem (v : Lp ℝ 2 ((B).σ)) : MemLp (fun x ↦ χ x * v x) 2 ((B).σ) := by
    refine ((Lp.memLp v).const_mul C).of_le
      (hχ.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)
  let m (v : Lp ℝ 2 ((B).σ)) : Lp ℝ 2 ((B).σ) := (hmem v).toLp _
  have hm (v : Lp ℝ 2 ((B).σ)) :
      (m v : V → ℝ) =ᵐ[(B).σ] fun x ↦ χ x * v x := (hmem v).coeFn_toLp
  let L : Lp ℝ 2 ((B).σ) →ₗ[ℝ] Lp ℝ 2 ((B).σ) :=
    { toFun := m
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [hm (u + v), hm u, hm v, Lp.coeFn_add u v, Lp.coeFn_add (m u) (m v)]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add])
      map_smul' := fun c v ↦ Lp.ext (by
        filter_upwards [hm (c • v), hm v, Lp.coeFn_smul c v, Lp.coeFn_smul c (m v)]
          with x h₁ h₂ h₃ h₄
        rw [RingHom.id_apply]
        change m (c • v) x = (c • m v) x
        rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring) }
  refine ⟨L.mkContinuous C ?_, hm⟩
  intro v
  change ‖m v‖ ≤ C * ‖v‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm v] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem stepVolume_exists_mulL {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∃ M : H →L[ℝ] H, ∀ u, fn (M u) =ᵐ[volume.restrict stepDomain] fun x ↦ χ x * fn u x := by
  let G : Opens V := ⊤
  obtain ⟨E, hE⟩ := stokesStepDomain_isLipschitzDomain.exists_extensionL_two
    («Ω» := stokesStepOpenDomain) stokesStepDomain_bounded
  have hcut : IsSobolevCutoff G χ := IsSobolevCutoff.of_hasCompactSupport hχ hχc (subset_univ _)
  let C := extendZeroMulL ℝ basisE 2 volume hcut
  let R := restrictL ℝ basisE 1 2 volume (le_top : Ω ≤ G)
  refine ⟨R.comp (C.comp E), fun u ↦ ?_⟩
  change fn (R (C (E u))) =ᵐ[volume.restrict stepDomain] _
  have hR := fn_restrictL (le_top : Ω ≤ G) (C (E u))
  have hC := fn_extendZeroMulL hcut (E u)
  refine hR.trans ?_
  filter_upwards [ae_restrict_of_ae hC, hE u] with x hx hux
  have hxG : x ∈ (G : Set V) := trivial
  rw [show fn (C (E u)) x = _ from hx, Set.indicator_of_mem hxG, smul_eq_mul, hux]

private theorem stepTrace_mul_eq {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {M : H →L[ℝ] H} (hM : ∀ u, fn (M u) =ᵐ[volume.restrict stepDomain] fun x ↦ χ x * fn u x)
    (u : H) :
    ((T).traceL 2 ENNReal.ofNat_ne_top (M u) : V → ℝ) =ᵐ[(B).σ]
      fun x ↦ χ x * (T).traceL 2 ENNReal.ofNat_ne_top u x := by
  obtain ⟨L, hL⟩ := stepBoundary_exists_mulL hχ.continuous hχc
  let tr := (T).traceL 2 ENNReal.ofNat_ne_top
  have hd := stokesStepDomain_isLipschitzDomain.hasSmoothDensity
    («Ω» := stokesStepOpenDomain) (p := 2) stokesStepDomain_bounded ENNReal.ofNat_ne_top
  have h : ⇑(tr.comp M) = ⇑(L.comp tr) := by
    apply Continuous.ext_on hd.dense_smoothRestrictions
      (tr.comp M).continuous (L.comp tr).continuous
    intro w hw
    obtain ⟨g, hg, _, hwg⟩ := hw
    have hMul : fn (M w) =ᵐ[volume.restrict stepDomain] fun x ↦ χ x * g x := by
      filter_upwards [hM w, hwg] with x hx hy
      rw [hx, hy]
    have htrMul := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (M w) (fun x ↦ χ x * g x)
      hMul (hχ.mul hg).continuous.continuousOn
    have htr := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top w g hwg hg.continuous.continuousOn
    apply Lp.ext
    change (tr (M w) : V → ℝ) =ᵐ[(B).σ] (L (tr w) : V → ℝ)
    filter_upwards [htrMul, htr, hL (tr w)] with x hx hy hz
    rw [hx, hz, hy]
  have heq : tr (M u) = L (tr u) := congrFun h u
  rw [show (T).traceL 2 ENNReal.ofNat_ne_top (M u) = L (tr u) from heq]
  exact hL (tr u)

/-- On a compact part of an open boundary neighborhood, a continuous
local representative of a physical step Sobolev scalar agrees with its
full trace. The representative is specified only inside the neighborhood. -/
theorem stokesStep_trace_ae_eq_on_compact {O K : Set V}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (u : H) {v : V → ℝ} (hv : ContinuousOn v (closure stepDomain ∩ O))
    (hrep : fn u =ᵐ[volume.restrict (stepDomain ∩ O)] v) :
    ((T).traceL 2 ENNReal.ofNat_ne_top u : V → ℝ) =ᵐ[(B).σ.restrict K] v := by
  obtain ⟨χ, hχ, hOne, hχc, hχO⟩ := hK.exists_contDiff_eqOn_one_hasCompactSupport hO hKO
  obtain ⟨M, hM⟩ := stepVolume_exists_mulL hχ hχc
  let q (x : V) := χ x * v x
  have hq : ContinuousOn q (closure stepDomain) := by
    apply continuousOn_of_locally_continuousOn
    intro x hx
    by_cases h : x ∈ O
    · exact ⟨O, hO, h, hχ.continuous.continuousOn.mul hv⟩
    · have hxC : x ∈ (tsupport χ)ᶜ := fun hxC ↦ h (hχO hxC)
      refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, hxC, ?_⟩
      refine (continuousOn_const : ContinuousOn (fun _ : V ↦ (0 : ℝ)) _).congr ?_
      intro y hy
      change χ y * v y = (0 : ℝ)
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_mul]
  have hrep' := (ae_restrict_iff' (isOpen_stepDomain.inter hO).measurableSet).1 hrep
  have hqRep : fn (M u) =ᵐ[volume.restrict stepDomain] q := by
    filter_upwards [hM u, ae_restrict_of_ae hrep', ae_restrict_mem isOpen_stepDomain.measurableSet]
      with x hx hux hxD
    by_cases hxO : x ∈ O
    · rw [hx, hux ⟨hxD, hxO⟩]
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxO (hχO h)
      rw [hx, show q x = χ x * v x from rfl, h0, zero_mul, zero_mul]
  have htq := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (M u) q hqRep hq
  have hmul := stepTrace_mul_eq hχ hχc hM u
  filter_upwards [ae_restrict_of_ae htq, ae_restrict_of_ae hmul,
    ae_restrict_mem hK.isClosed.measurableSet] with x hx hy hxK
  have hχx : χ x = 1 := hOne hxK
  change (T).traceL 2 ENNReal.ofNat_ne_top u x = v x
  have hh := hy.symm.trans hx
  change χ x * (T).traceL 2 ENNReal.ofNat_ne_top u x = χ x * v x at hh
  simpa only [hχx, one_mul] using hh

/-- A local continuous representative of a velocity with the prescribed
essential data satisfies pointwise no-slip wherever a corner ray meets its
open neighborhood. -/
theorem stokesStepCornerRay_noSlip_of_localRepresentative {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {O : Set V} (hO : IsOpen O) {v : V → V}
    (hv : ContinuousOn v (closure stepDomain ∩ O))
    (hrep : ∀ i : Fin 2, fn (u i) =ᵐ[volume.restrict (stepDomain ∩ O)] fun x ↦ v x i)
    {r θ : ℝ} (hr : r ∈ J) (hθ : θ ∈ ({-β, β} : Set ℝ)) (hp : X r θ ∈ O) :
    v (X r θ) = 0 := by
  let f : ℝ → V := fun t ↦ X t θ
  have hiso : Isometry f := stokesStepCornerRay_isometry hθ
  have hopen : IsOpen (J ∩ f ⁻¹' O) := isOpen_Ioo.inter (hO.preimage hiso.continuous)
  obtain ⟨δ, hd, hδ⟩ := (Metric.isOpen_iff.1 hopen) r ⟨hr, hp⟩
  let s := Metric.closedBall r (δ / 2)
  have hs : s ⊆ J ∩ f ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hδ
  have hsJ : s ⊆ J := hs.trans inter_subset_left
  have hsO : f '' s ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hs ht).2
  have hsc : IsCompact (f '' s) := (isCompact_closedBall r (δ / 2)).image hiso.continuous
  have hm := stokesStepCornerRay_map_volume (s := s) Metric.isClosed_closedBall.measurableSet hsJ hθ
  apply PiLp.ext
  intro i
  have hg : ContinuousOn (fun x ↦ v x i) (closure stepDomain ∩ O) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hv
  have ht := stokesStep_trace_ae_eq_on_compact hO hsc hsO (u i) hg (hrep i)
  have ht' : ∀ᵐ x ∂(volume.restrict s).map f,
      (T).traceL 2 ENNReal.ofNat_ne_top (u i) x = v x i :=
    hm.symm ▸ ht
  have hrad : (fun t ↦ (T).traceL 2 ENNReal.ofNat_ne_top (u i) (f t))
      =ᵐ[volume.restrict s] (fun t ↦ v (f t) i) :=
    hiso.isClosedEmbedding.measurableEmbedding.ae_map_iff.1 ht'
  have hzero := stokesStepCornerRay_trace_noSlip hu hθ i
  have hz : (fun t ↦ v (f t) i) =ᵐ[volume.restrict s] 0 :=
    hrad.symm.trans (ae_mono (Measure.restrict_mono hsJ le_rfl) hzero)
  have hball : Metric.ball r (δ / 2) ⊆ s := Metric.ball_subset_closedBall
  have hz' := ae_mono (Measure.restrict_mono hball le_rfl) hz
  have hf : MapsTo f (Metric.ball r (δ / 2)) (closure stepDomain ∩ O) := by
    intro t ht
    have hts := hs (hball ht)
    exact ⟨frontier_subset_closure (stokesStepCornerRay_essential_noSlip a hts.1 hθ).1.1, hts.2⟩
  have hpoint := Measure.eqOn_open_of_ae_eq hz' Metric.isOpen_ball
    (hg.comp hiso.continuous.continuousOn hf) continuousOn_const
    (Metric.mem_ball_self (by linarith : 0 < δ / 2))
  simpa only [f, Pi.zero_apply, PiLp.zero_apply] using hpoint

/-- At a radius where the classical representative is differentiable in
an ambient neighborhood, no-slip follows from its almost-everywhere
identification with the physical weak velocity and its prescribed trace. -/
theorem stokesStepCornerRay_noSlip_of_contDiffAt {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {v : V → V} {r θ : ℝ} (hr : r ∈ J) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hv : ContDiffAt ℝ 1 v (X r θ))
    (hrep : ∀ i : Fin 2, fn (u i) =ᵐ[volume.restrict stepDomain] fun x ↦ v x i) :
    v (X r θ) = 0 := by
  obtain ⟨S, hS, hc⟩ := hv.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨O, hOS, hO, hxO⟩ := mem_nhds_iff.1 hS
  exact stokesStepCornerRay_noSlip_of_localRepresentative hu hO
    (hc.continuousOn.mono (inter_subset_right.trans hOS))
    (fun i ↦ ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hrep i)) hr hθ hxO

/-- For an annular classical representative of the prescribed weak fields,
the radial no-slip condition of exterior reciprocity follows from the weak
essential boundary data. The remaining closed-sector regularity is an
explicit hypothesis. -/
theorem stokesStepReciprocalTractionFlux_eq_weakInletConormal_of_radialTrace
    {u : V → V} {p : V → ℝ} {w e z : U} {π pw : P} {α a c : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) (hroot : Real.sin (2 * β * α) = α)
    (hreg : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ Icc (-β) β,
      ContDiffAt ℝ 2 u (X r θ) ∧ ContDiffAt ℝ 1 p (X r θ))
    (hU : StokesEquations (stokesStepOpenAnnularSector a (3 / 4)) u p 0)
    (hw : ∀ i : Fin 2, fn (w i) =ᵐ[volume.restrict stepDomain] fun x ↦ u x i)
    (ht : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[c] w) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[c]]
      fun x ↦ (example_3_1_2 c).wallVelocity x i)
    (hz : IsStokesStepDualCorrection c α z π)
    (hdiv : stokesDivergence Ω w = 0)
    (hmom : ∀ v : (stokesBoundaryTrace Ω T Γ[c]).ker,
      stokesVelocityForm Ω w v - stokesPressureForm Ω pw v = 0)
    (he : stokesBoundaryTrace Ω T Γ[c] e = stokesBoundaryTrace Ω T Γ[c] w) :
    stokesStepReciprocalTractionFlux u (-stokesStepCornerVelocity (-α)) p
      (-stokesStepCornerPressure (-α)) a = stokesStepDualWeakConormal α z π e := by
  refine stokesStepReciprocalTractionFlux_eq_weakInletConormal ha ha' hroot hreg
    (fun r hr θ hθ ↦ ?_) hU
    (fun i ↦ ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hw i)) hz hdiv hmom he
  have hβ : -β ≤ β := by linarith [Real.pi_pos]
  have hθI : θ ∈ Icc (-β) β := by
    rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
    · exact ⟨le_rfl, hβ⟩
    · exact ⟨hβ, le_rfl⟩
  have hrI : r ∈ J := ⟨ha.trans_le hr.1, hr.2.trans_lt (by norm_num)⟩
  exact stokesStepCornerRay_noSlip_of_contDiffAt ht hrI hθ
    ((hreg r hr θ hθI).1.of_le (by decide)) hw

/-- Localize a prescribed step velocity to a compact part of a stationary
wall neighborhood. The localized scalar belongs to physical $H^1_0$ and
agrees with the original scalar in the indicated compact set. -/
theorem stokesStep_exists_H1Zero_eq_on_compact {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {O K : Set V} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hwall : ∀ x ∈ frontier stepDomain ∩ O,
      x ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity x = 0) (i : Fin 2) :
    ∃ w : H, w ∈ SobolevEuclideanZero 2 1 2 Ω ∧
      fn w =ᵐ[volume.restrict (stepDomain ∩ K)] fn (u i) := by
  obtain ⟨χ, hχ, hOne, hχc, hχO⟩ := hK.exists_contDiff_eqOn_one_hasCompactSupport hO hKO
  obtain ⟨M, hM⟩ := stepVolume_exists_mulL hχ hχc
  let w := M (u i)
  have htrace := hu i
  rw [stokesBoundaryTrace_apply] at htrace
  have hfull := (poissonBoundaryTrace_ae_eq T Γ[a] (u i)).symm.trans htrace
  have hfull' := (ae_restrict_iff' (measurableSet_stokesStepEssential a)).1 hfull
  have hz : (T).traceL 2 ENNReal.ofNat_ne_top w = 0 := by
    apply Lp.ext
    filter_upwards [stepTrace_mul_eq hχ hχc hM (u i), hfull', (B).ae_mem_frontier,
      Lp.coeFn_zero ℝ 2 (B).σ] with x hx htr hxF hxz
    change (0 : Lp ℝ 2 (B).σ) x = 0 at hxz
    rw [hx, hxz]
    by_cases hxO : x ∈ O
    · obtain ⟨hxΓ, hval⟩ := hwall x ⟨hxF, hxO⟩
      rw [htr hxΓ, hval, PiLp.zero_apply, mul_zero]
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hxS ↦ hxO (hχO hxS)
      rw [hzero, zero_mul]
  refine ⟨w, stokesStepDomain_isLipschitzDomain.mem_zero_of_traceL_eq_zero
    stokesStepDomain_bounded 2 ENNReal.ofNat_ne_top hz, ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hM (u i)),
    ae_restrict_mem (isOpen_stepDomain.measurableSet.inter hK.isClosed.measurableSet)]
    with x hx hxK
  have hχx : χ x = 1 := hOne hxK.2
  change fn w x = fn (u i) x
  rw [hx, hχx, one_mul]

end

end ElmanSilvesterWathen.Chapter03
