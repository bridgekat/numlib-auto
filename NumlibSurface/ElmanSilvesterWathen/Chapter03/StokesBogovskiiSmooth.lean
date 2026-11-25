/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.BogovskiiSmooth
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Compactly supported pressure lifts in the physical Stokes spaces -/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

/-- A classical compactly supported C¹ field yields a velocity in the
homogeneous trace test space, with its classical divergence as weak divergence. -/
theorem exists_stokesVelocity_with_classicalDivergence {Ω : Opens V} {B : BoundaryData Ω}
    (T : B.TraceFamily) {F : V → V} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) (hFs : tsupport F ⊆ Ω) :
    ∃ v : (stokesBoundaryTrace Ω T Set.univ).ker,
      (⇑(stokesDivergence Ω v) : V → ℝ) =ᵐ[μ[Ω]] EuclideanSpace.div F := by
  have hreg (i : Fin 2) : ContDiff ℝ 1 (fun x ↦ F x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hsupp (i : Fin 2) : Function.support (fun x ↦ F x i) ⊆ Function.support F := by
    intro x hx
    by_contra hnot
    have hz : F x = 0 := not_not.mp hnot
    apply hx
    change F x i = 0
    rw [hz]
    rfl
  have hex (i : Fin 2) := SobolevEuclidean.mem_zero_of_contDiff_hasCompactSupport
    (Ω := Ω) (p := 2) ENNReal.ofNat_ne_top (hreg i) (hFc.mono (hsupp i))
    ((closure_mono (hsupp i)).trans hFs)
  choose u hzero hu using hex
  let v : StokesVelocity Ω := WithLp.toLp 2 u
  have htrace : v ∈ (stokesBoundaryTrace Ω T Set.univ).ker := by
    rw [LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    funext i
    change stokesBoundaryTrace Ω T Set.univ v i = 0
    rw [stokesBoundaryTrace_apply]
    simp [v, Chapter01.poissonBoundaryTrace, T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      (hzero i)]
  refine ⟨⟨v, htrace⟩, ?_⟩
  have hsum : stokesDivergence Ω v = ∑ i : Fin 2, weakDeriv (u i) (MultiIndexLE.single i) := by
    simp [stokesDivergence, v]
  change (⇑(stokesDivergence Ω v) : V → ℝ) =ᵐ[μ[Ω]] _
  rw [hsum]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hp i := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (u i) (hreg i) (hu i) i
  filter_upwards [ae_all_iff.2 hp] with x hx
  unfold EuclideanSpace.div
  refine Finset.sum_congr rfl fun i _ ↦ (hx i).trans ?_
  have he : fderiv ℝ (fun y ↦ F y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F x) := by
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ F) x = _
    rw [fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
      (hF.differentiable one_ne_zero x), ContinuousLinearMap.fderiv]
  rw [he]
  rfl

/-- A mean-zero pressure with a compactly supported C¹ representative on a
planar domain star-shaped with respect to a ball has an exact physical
divergence lift with homogeneous boundary trace. -/
theorem exists_stokesDivergenceLift_of_compactSupport_pressure {Ω : Opens V}
    {B : BoundaryData Ω} (T : B.TraceFamily) {c : V} {r : ℝ} (hr : 0 < r)
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V))
    {q : StokesPressure Ω} {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) (hq : (⇑q : V → ℝ) =ᵐ[μ[Ω]] f)
    (hmean : ∫ x in (Ω : Set V), q x = 0) :
    ∃ v : (stokesBoundaryTrace Ω T Set.univ).ker, stokesDivergence Ω v = q := by
  have hmean' : ∫ x, f x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hfs hx')))]
    rw [← integral_congr_ae hq, hmean]
  obtain ⟨F, hF, hFc, hFs, hdiv⟩ :=
    EuclideanSpace.exists_compactSupport_div_eq_on_starShapedBall hr hstar hf hfc hfs hmean'
  obtain ⟨v, hv⟩ := exists_stokesVelocity_with_classicalDivergence T hF hFc hFs
  refine ⟨v, Lp.ext ?_⟩
  rw [hdiv] at hv
  exact hv.trans hq.symm


/-- Qualitative pressure uniqueness for an enclosed planar domain star-shaped
with respect to a ball. The lift of a normalized compact test gives the
distributional identity for the pressure without a quantitative inf–sup constant. -/
theorem stokesFullDirichlet_pressureAnnihilator_iff_of_starShapedBall
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily) {c : V} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V))
    (p : StokesPressure Ω) :
    letI := B.isFiniteMeasure_volume_restrict
    (∀ v : (stokesBoundaryTrace Ω T Set.univ).ker, stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, p = t • stokesConstantPressure Ω := by
  let : IsFiniteMeasure (μ[Ω]) := B.isFiniteMeasure_volume_restrict
  constructor
  · intro hp
    obtain ⟨η, hη, hηc, hηs, hηint⟩ :=
      EuclideanSpace.exists_normalized_bump_ball (c := c) hr
    have hηΩ : tsupport η ⊆ (Ω : Set V) := hηs.trans hball
    have hηLp : MemLp η 2 μ[Ω] := hη.continuous.memLp_of_hasCompactSupport hηc
    let t := ∫ x in (Ω : Set V), η x * p x
    refine ⟨t, Lp.ext ?_⟩
    have hloc : LocallyIntegrableOn (fun x ↦ p x - t) (Ω : Set V) volume :=
      ((Lp.memLp p).locallyIntegrableOn (by norm_num)).sub (locallyIntegrableOn_const t)
    have htests (φ : V → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
        ∫ x, φ x • (p x - t) = 0 := by
      let a := ∫ x, φ x
      let f : V → ℝ := φ - a • η
      have hf : ContDiff ℝ 1 f := (hφ.sub (hη.const_smul a)).of_le (by simp)
      have hfc : HasCompactSupport f := hφc.sub (hηc.smul_left (f := fun _ : V ↦ a))
      have hfs : tsupport f ⊆ (Ω : Set V) := by
        refine (closure_minimal (s := Function.support f) (t := tsupport φ ∪ tsupport η) ?_
          (isClosed_closure.union isClosed_closure)).trans (union_subset hφs hηΩ)
        intro x hx
        by_contra hn
        have hφ₀ := image_eq_zero_of_notMem_tsupport (f := φ) (fun h ↦ hn (Or.inl h))
        have hη₀ := image_eq_zero_of_notMem_tsupport (f := η) (fun h ↦ hn (Or.inr h))
        apply hx
        change φ x - a * η x = 0
        simp [hφ₀, hη₀]
      have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
      have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
      have hfmean : ∫ x, f x = 0 := by
        change (∫ x, φ x - a * η x) = 0
        rw [integral_sub hφi (hηi.const_mul a), integral_const_mul, hηint, mul_one]
        exact sub_self a
      have hfLp : MemLp f 2 μ[Ω] := hf.continuous.memLp_of_hasCompactSupport hfc
      let q : StokesPressure Ω := hfLp.toLp f
      have hq : (⇑q : V → ℝ) =ᵐ[μ[Ω]] f := hfLp.coeFn_toLp
      have hqmean : ∫ x in (Ω : Set V), q x = 0 := by
        rw [integral_congr_ae hq, setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hfs hx'))), hfmean]
      obtain ⟨v, hv⟩ := exists_stokesDivergenceLift_of_compactSupport_pressure
        T hr hstar hf hfc hfs hq hqmean
      have hpv := hp v
      change ⟪p, stokesDivergence Ω v⟫_ℝ = 0 at hpv
      rw [hv, L2.inner_eq_integral_mul] at hpv
      have hprod : ∫ x in (Ω : Set V), p x * f x = 0 := by
        refine Eq.trans ?_ hpv
        apply integral_congr_ae
        filter_upwards [hq] with x hx
        rw [hx]
      have hφLp : MemLp φ 2 μ[Ω] := hφ.continuous.memLp_of_hasCompactSupport hφc
      have hφp := hφLp.integrable_mul_two (Lp.memLp p)
      have hηp := hηLp.integrable_mul_two (Lp.memLp p)
      simp_rw [show ∀ x, p x * f x = φ x * p x - a * (η x * p x) from fun x ↦ by
        change p x * (φ x - a * η x) = _
        ring] at hprod
      rw [integral_sub hφp (hηp.const_mul a), integral_const_mul] at hprod
      have ha : ∫ x in (Ω : Set V), φ x = a :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hφs hx')))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (Ω : Set V)) (fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hx' ↦ hx (hφs hx')),
            zero_smul])]
      simp_rw [smul_eq_mul, mul_sub]
      rw [integral_sub hφp (hφi.integrableOn.mul_const t), integral_mul_const, ha]
      exact hprod
    have hp₀ := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc htests
    have hpeq : (⇑p : V → ℝ) =ᵐ[μ[Ω]] fun _ ↦ t :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).2 (hp₀.mono fun x hx hxΩ ↦ sub_eq_zero.mp (hx hxΩ))
    have hc : (⇑(stokesConstantPressure Ω) : V → ℝ) =ᵐ[μ[Ω]] fun _ ↦ 1 :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    refine hpeq.trans ((Lp.coeFn_smul t (stokesConstantPressure Ω)).trans ?_).symm
    filter_upwards [hc] with x hx
    simp [Pi.smul_apply, hx]
  · rintro ⟨t, rfl⟩ v
    have hv : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
      (stokesConstantPressure_inner Ω (stokesDivergence Ω v)).trans
        (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
    rw [map_smul, smul_apply, hv, smul_zero]


/-- The physical divergence on homogeneous full-trace velocities has dense
range in the mean-zero pressure space of a planar domain star-shaped with
respect to a ball. -/
theorem stokesDivergence_fullTrace_range_closure_of_starShapedBall
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily) {c : V} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) :
    letI := B.isFiniteMeasure_volume_restrict
    (LinearMap.range ((stokesDivergence Ω).comp
      (stokesBoundaryTrace Ω T Set.univ).ker.subtypeL).toLinearMap).topologicalClosure =
      stokesMeanZeroPressure Ω := by
  let : IsFiniteMeasure (μ[Ω]) := B.isFiniteMeasure_volume_restrict
  let D := (stokesDivergence Ω).comp (stokesBoundaryTrace Ω T Set.univ).ker.subtypeL
  let R := LinearMap.range D.toLinearMap
  have hR : Rᗮ = ℝ ∙ stokesConstantPressure Ω := by
    ext p
    rw [Submodule.mem_span_singleton, R.mem_orthogonal' p]
    have heq := stokesFullDirichlet_pressureAnnihilator_iff_of_starShapedBall T hr hball hstar p
    constructor
    · intro hp
      obtain ⟨t, ht⟩ := heq.mp fun v ↦ hp _ ⟨v, rfl⟩
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, ht⟩ z ⟨v, rfl⟩
      exact (heq.mpr ⟨t, ht.symm⟩) v
  change R.topologicalClosure = stokesMeanZeroPressure Ω
  rw [← R.orthogonal_orthogonal_eq_closure, hR]
  ext p
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, mem_stokesMeanZeroPressure_iff_inner]

end ElmanSilvesterWathen.Chapter03
