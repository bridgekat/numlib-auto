/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.CurvilinearLaplacian
import Numlib.Analysis.Sobolev.Affine
import Numlib.Analysis.Sobolev.Reflection
import Numlib.Analysis.Sobolev.SeminormCompare
import Numlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace

/-! # Centerline reflection for the driven Stokes cavity -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Gradient InnerProductSpace Laplacian RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => squareStokesDomain

/-- Reflection across the vertical centerline of the driven cavity. -/
def cavityReflection : V ≃ₗᵢ[ℝ] V :=
  hyperplaneReflection (EuclideanSpace.single 0 1)

private theorem cavityReflection_firstBasis :
    cavityReflection (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 :=
  hyperplaneReflection_apply_self _

private theorem cavityReflection_secondBasis :
    cavityReflection (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  apply hyperplaneReflection_apply_of_inner_eq_zero
  simp [EuclideanSpace.inner_single_right]

/-- The reflection reverses the horizontal coordinate and fixes the vertical coordinate. -/
theorem cavityReflection_coordinates (x : V) :
    cavityReflection x 0 = -x 0 ∧ cavityReflection x 1 = x 1 := by
  have he : planeVector (x 0) (x 1) = x := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨planeVector_zero_coord _ _, planeVector_one_coord _ _⟩
  have hx : cavityReflection x = planeVector (-x 0) (x 1) := by
    conv_lhs => rw [← he]
    simp [planeVector, map_add, map_smul, cavityReflection_firstBasis, cavityReflection_secondBasis]
  rw [hx]
  exact ⟨planeVector_zero_coord _ _, planeVector_one_coord _ _⟩

/-- The centerline reflection preserves the physical square. -/
theorem cavityReflection_mem_square (x : V) :
    cavityReflection x ∈ (G : Set V) ↔ x ∈ (G : Set V) := by
  change ((cavityReflection x) 0 ∈ Ioo (-1 : ℝ) 1 ∧ (cavityReflection x) 1 ∈ Ioo (-1 : ℝ) 1) ↔
    (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)
  rw [(cavityReflection_coordinates x).1, (cavityReflection_coordinates x).2]
  simp only [mem_Ioo]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, h₂⟩
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, h₂⟩

/-- Every one of the three prescribed lid speeds is an even scalar profile. -/
theorem cavityLidSpeed_neg (lid : CavityLid) (t : ℝ) :
    cavityLidSpeed lid (-t) = cavityLidSpeed lid t := by
  have hc : -t ∈ Icc (-1 : ℝ) 1 ↔ t ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, by linarith⟩
  have ho : -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, by linarith⟩
  have h4 : (-t) ^ 4 = t ^ 4 := by ring
  cases lid <;> simp [cavityLidSpeed, hc, ho, h4]

/-- The prescribed lid velocity agrees with the signed reflected velocity. -/
theorem cavityLidVelocity_reflect (lid : CavityLid) (x : V) :
    -cavityReflection ((example_3_1_3 lid).wallVelocity (cavityReflection x)) =
      (example_3_1_3 lid).wallVelocity x := by
  change -cavityReflection (if cavityReflection x 1 = 1 then
      planeVector (cavityLidSpeed lid (cavityReflection x 0)) 0 else 0) =
    if x 1 = 1 then planeVector (cavityLidSpeed lid (x 0)) 0 else 0
  rw [(cavityReflection_coordinates x).1, (cavityReflection_coordinates x).2, cavityLidSpeed_neg]
  by_cases hx : x 1 = 1
  · simp only [hx, ite_true]
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp [(cavityReflection_coordinates (planeVector (cavityLidSpeed lid (x 0)) 0)).1]
    · simp [(cavityReflection_coordinates (planeVector (cavityLidSpeed lid (x 0)) 0)).2]
  · simp [hx]

/-- The reflected velocity preserves the direction of driving along the lid. -/
def cavityReflectedVelocity (u : V → V) (x : V) : V :=
  -cavityReflection (u (cavityReflection x))

/-- The reflected Stokes pressure has the opposite sign. -/
def cavityReflectedPressure (p : V → ℝ) (x : V) : ℝ :=
  -p (cavityReflection x)

set_option maxHeartbeats 1000000 in
-- Keep the isometry abstract so the kernel need not unfold the reflection.
private theorem signedReflection_laplacian (e : V ≃ₗᵢ[ℝ] V) (u : V → V) {x : V}
    (h : ContDiffAt ℝ 2 u (e x)) :
    (Δ (fun y => -e (u (e y)))) x = -e ((Δ u) (e x)) := by
  let R : V →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ContDiffAt ℝ 2 (u ∘ e) x := h.comp x R.contDiff.contDiffAt
  change (Δ ((-R) ∘ (u ∘ e))) x = _
  calc
    _ = (-R) ((Δ (u ∘ e)) x) := hu.laplacian_CLM_comp_left
    _ = (-R) ((Δ u) (e x)) := congrArg (fun y : V => (-R) y) (e.laplacian_comp_right u x)
    _ = _ := by simp only [R, neg_apply]; rfl

private theorem cavityReflection_gradient (p : V → ℝ) {x : V}
    (hp : DifferentiableAt ℝ p (cavityReflection x)) :
    ∇ (cavityReflectedPressure p) x = -cavityReflection ((∇ p) (cavityReflection x)) := by
  let R : V →L[ℝ] V := cavityReflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hg (q : V → ℝ) (z : V) (i : Fin 2) :
      (∇ q z) i = fderiv ℝ q z (EuclideanSpace.single i 1) := by
    calc
      _ = ⟪∇ q z, EuclideanSpace.single i 1⟫_ℝ := by
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      _ = _ := inner_gradient_left
  have hep : fderiv ℝ (fun y => p (cavityReflection y)) x =
      (fderiv ℝ p (cavityReflection x)).comp R :=
    (hp.hasFDerivAt.comp x R.hasFDerivAt).fderiv
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [hg]
    change (fderiv ℝ (fun y => -p (cavityReflection y)) x) (EuclideanSpace.single 0 1) = _
    rw [fderiv_fun_neg, hep]
    change -(fderiv ℝ p (cavityReflection x) (cavityReflection (EuclideanSpace.single 0 1))) = _
    simp [cavityReflection_firstBasis, (cavityReflection_coordinates _).1, hg]
  · rw [hg]
    change (fderiv ℝ (fun y => -p (cavityReflection y)) x) (EuclideanSpace.single 1 1) = _
    rw [fderiv_fun_neg, hep]
    change -(fderiv ℝ p (cavityReflection x) (cavityReflection (EuclideanSpace.single 1 1))) = _
    simp [cavityReflection_secondBasis, (cavityReflection_coordinates _).2, hg]

private theorem cavityReflection_div (u : V → V) {x : V}
    (hu : DifferentiableAt ℝ u (cavityReflection x)) :
    EuclideanSpace.div (cavityReflectedVelocity u) x =
      -EuclideanSpace.div u (cavityReflection x) := by
  let R : V →L[ℝ] V := cavityReflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hU : HasFDerivAt (cavityReflectedVelocity u)
      ((-R).comp ((fderiv ℝ u (cavityReflection x)).comp R)) x :=
    (-R).hasFDerivAt.comp x (hu.hasFDerivAt.comp x R.hasFDerivAt)
  rw [EuclideanSpace.div, EuclideanSpace.div, hU.fderiv]
  simp only [Fin.sum_univ_two, ContinuousLinearMap.comp_apply, neg_apply]
  change (-cavityReflection (fderiv ℝ u (cavityReflection x)
      (cavityReflection (EuclideanSpace.single 0 1)))) 0 +
      (-cavityReflection (fderiv ℝ u (cavityReflection x)
      (cavityReflection (EuclideanSpace.single 1 1)))) 1 = _
  simp only [cavityReflection_firstBasis, cavityReflection_secondBasis, map_neg, PiLp.neg_apply,
    (cavityReflection_coordinates _).1, (cavityReflection_coordinates _).2]
  ring

/-- **Example 3.1.3** of [elman2014finite]. The homogeneous interior Stokes
equations are invariant under centerline reflection with the lid-preserving
velocity sign. The pressure acquires the same overall sign. -/
theorem cavityReflection_stokesEquations {u : V → V} {p : V → ℝ}
    (hu : ContDiffOn ℝ 2 u (G : Set V)) (hp : ContDiffOn ℝ 1 p (G : Set V))
    (hs : StokesEquations (G : Set V) u p 0) :
    StokesEquations (G : Set V) (cavityReflectedVelocity u) (cavityReflectedPressure p) 0 := by
  intro x hx
  have hx' := (cavityReflection_mem_square x).2 hx
  have hn := squareStokesDomain.isOpen.mem_nhds hx'
  have hU := hu.contDiffAt hn
  have hP := hp.differentiableOn (by decide) |>.differentiableAt hn
  obtain ⟨hm, hd⟩ := hs _ hx'
  refine ⟨?_, ?_⟩
  · have hΔ : Δ (cavityReflectedVelocity u) x = -cavityReflection ((Δ u) (cavityReflection x)) :=
      signedReflection_laplacian cavityReflection u hU
    rw [hΔ, cavityReflection_gradient p hP]
    have he := congrArg (fun z : V => -cavityReflection z) hm
    simpa only [Pi.zero_apply, map_add, map_neg, map_zero, neg_zero, neg_add_rev, add_comm] using he
  · simp only [cavityReflection_div u (hU.differentiableAt (by decide)), hd, neg_zero]


private theorem cavityReflection_preimage_square :
    cavityReflection ⁻¹' (G : Set V) = (G : Set V) := by
  ext x
  exact cavityReflection_mem_square x

private theorem cavityReflection_maps_frontier :
    MapsTo cavityReflection (frontier (G : Set V)) (frontier (G : Set V)) := by
  intro x hx
  change x ∈ cavityReflection.toContinuousLinearEquiv.toHomeomorph ⁻¹' frontier (G : Set V)
  rw [Homeomorph.preimage_frontier]
  change x ∈ frontier (cavityReflection ⁻¹' (G : Set V))
  rwa [cavityReflection_preimage_square]

/-- Reflection preserves the pressure's integral normalization up to its sign. -/
theorem cavityReflectedPressure_integral (p : V → ℝ) :
    (∫ x in (G : Set V), cavityReflectedPressure p x) = -(∫ x in (G : Set V), p x) := by
  have hm := cavityReflection.measurePreserving.restrict_preimage
    squareStokesDomain.isOpen.measurableSet
  rw [cavityReflection_preimage_square] at hm
  change (∫ x in (G : Set V), -p (cavityReflection x)) = _
  rw [integral_neg]
  congr 1
  exact hm.integral_comp
    cavityReflection.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding p

/-- **Example 3.1.3** of [elman2014finite]. Uniqueness of the mean-zero
pressure in the closure-continuous classical class gives antisymmetry about
the vertical centerline, and hence a zero pressure on that line. -/
theorem cavity_pressure_antisymm_classical (lid : CavityLid) {u : V → V} {p : V → ℝ}
    (huc : ContinuousOn u (closure (G : Set V))) (hpc : ContinuousOn p (closure (G : Set V)))
    (hu : ContDiffOn ℝ 2 u (G : Set V)) (hp : ContDiffOn ℝ 1 p (G : Set V))
    (hwall : EqOn u (example_3_1_3 lid).wallVelocity (frontier (G : Set V)))
    (hs : StokesEquations (G : Set V) u p 0)
    (hn : (∫ x in (G : Set V), p x) = 0)
    (huniq : ∀ (v : V → V) (q : V → ℝ),
      ContinuousOn v (closure (G : Set V)) → ContinuousOn q (closure (G : Set V)) →
      ContDiffOn ℝ 2 v (G : Set V) → ContDiffOn ℝ 1 q (G : Set V) →
      EqOn v (example_3_1_3 lid).wallVelocity (frontier (G : Set V)) →
      StokesEquations (G : Set V) v q 0 →
      (∫ x in (G : Set V), q x) = 0 → EqOn q p (G : Set V)) :
    (∀ x ∈ (G : Set V), p (cavityReflection x) = -p x) ∧
      ∀ x ∈ (G : Set V), x 0 = 0 → p x = 0 := by
  let R : V →L[ℝ] V := cavityReflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hmaps : MapsTo cavityReflection (G : Set V) (G : Set V) :=
    fun x hx => (cavityReflection_mem_square x).2 hx
  have hclosure := hmaps.closure cavityReflection.continuous
  have hw : EqOn (cavityReflectedVelocity u) (example_3_1_3 lid).wallVelocity
      (frontier (G : Set V)) := by
    intro x hx
    rw [cavityReflectedVelocity, hwall (cavityReflection_maps_frontier hx)]
    exact cavityLidVelocity_reflect lid x
  have hanti := huniq (cavityReflectedVelocity u) (cavityReflectedPressure p)
    ((-R).continuous.comp_continuousOn (huc.comp R.continuous.continuousOn hclosure))
    ((hpc.comp R.continuous.continuousOn hclosure).neg)
    ((-R).contDiff.comp_contDiffOn (hu.comp R.contDiff.contDiffOn hmaps))
    ((hp.comp R.contDiff.contDiffOn hmaps).neg)
    hw (cavityReflection_stokesEquations hu hp hs)
    (by rw [cavityReflectedPressure_integral, hn, neg_zero])
  have he (x : V) (hx : x ∈ (G : Set V)) : p (cavityReflection x) = -p x := by
    have h := hanti hx
    change -p (cavityReflection x) = p x at h
    linarith only [h]
  refine ⟨he, fun x hx h₀ => ?_⟩
  have hfix : cavityReflection x = x := by
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, (cavityReflection_coordinates x).2⟩
    simp [(cavityReflection_coordinates x).1, h₀]
  have h := he x hx
  rw [hfix] at h
  linarith only [h]


section SobolevReflection

open SobolevMultiIndex

set_option maxHeartbeats 1200000 in
-- The affine pullback transports both the Sobolev space and its weak differential.
/-- The centerline reflection acts on physical scalar $H^1$ functions and
reverses the horizontal weak partial while preserving the vertical one. -/
theorem cavityReflection_exists_sobolevPullback (u : SobolevEuclidean 2 1 2 G) :
    ∃ v : SobolevEuclidean 2 1 2 G,
      (fn v =ᵐ[volume.restrict (G : Set V)] fun x => fn u (cavityReflection x)) ∧
      ((weakDeriv v (MultiIndexLE.single 0) : V → ℝ)
        =ᵐ[volume.restrict (G : Set V)] fun x =>
          -weakDeriv u (MultiIndexLE.single 0) (cavityReflection x)) ∧
      (weakDeriv v (MultiIndexLE.single 1) : V → ℝ)
        =ᵐ[volume.restrict (G : Set V)] fun x =>
          weakDeriv u (MultiIndexLE.single 1) (cavityReflection x) := by
  let R := cavityReflection.toContinuousLinearEquiv
  have hpre : affinePreimage R (0 : V) G = G := by
    ext x
    change R x + 0 ∈ (G : Set V) ↔ x ∈ (G : Set V)
    rw [add_zero]
    exact cavityReflection_mem_square x
  have hR : MeasurePreserving cavityReflection (volume.restrict (G : Set V))
      (volume.restrict (G : Set V)) := by
    have h := cavityReflection.measurePreserving.restrict_preimage
      squareStokesDomain.isOpen.measurableSet
    rwa [cavityReflection_preimage_square] at h
  have hmem0 := memSobolev_comp_affine R (0 : V) (SobolevMultiIndex.memSobolev_fn u)
  rw [hpre] at hmem0
  have hmem : MemSobolev (fun x => fn u (cavityReflection x)) 1 2 G volume := by
    have hf : (fun x => fn u (R x + 0)) = fun x => fn u (cavityReflection x) := by
      funext x
      rw [add_zero]
      rfl
    rw [hf] at hmem0
    exact hmem0
  obtain ⟨v, hv⟩ := (hmem.memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  obtain ⟨D, hD, _, hDcoord, _⟩ := SobolevMultiIndex.exists_hasWeakFDerivOn_fn u
  let C := continuousMultilinearCurryFin1 ℝ V ℝ
  have hM : HasWeakIteratedFDerivOn 1 (fn u) (fun x => C.symm (D x)) G volume := hD
  have hQ := hM.comp_affineEquiv R (0 : V)
  change HasWeakIteratedFDerivOn 1 _ _ (affinePreimage R 0 G) volume at hQ
  rw [hpre] at hQ
  have hder (j : Fin 2) :
      (weakDeriv v (MultiIndexLE.single j) : V → ℝ)
        =ᵐ[volume.restrict (G : Set V)]
          fun x => D (cavityReflection x) (cavityReflection (EuclideanSpace.single j 1)) := by
    apply SobolevEuclidean.weakDeriv_single_ae_eq v hv
    have h := hQ.lineDeriv ![EuclideanSpace.single j (1 : ℝ)]
    simpa [R, C, ContinuousMultilinearMap.compContinuousLinearMap_apply] using h
  have hcoord (j : Fin 2) :
      (fun x => D (cavityReflection x) (EuclideanSpace.single j 1))
        =ᵐ[volume.restrict (G : Set V)]
          fun x => weakDeriv u (MultiIndexLE.single j) (cavityReflection x) := by
    have hd0 : (fun y => D y (EuclideanSpace.single j 1)) =ᵐ[volume.restrict (G : Set V)]
        (weakDeriv u (MultiIndexLE.single j) : V → ℝ) := by
      simpa only [EuclideanSpace.basisFun_toBasis_apply] using hDcoord j
    exact hR.quasiMeasurePreserving.ae_eq_comp hd0
  refine ⟨v, hv, ?_, ?_⟩
  · apply (hder 0).trans
    exact (hcoord 0).mono fun x hx => by
      change D (cavityReflection x) (EuclideanSpace.single 0 1) =
        weakDeriv u (MultiIndexLE.single 0) (cavityReflection x) at hx
      change D (cavityReflection x) (cavityReflection (EuclideanSpace.single 0 1)) =
        -weakDeriv u (MultiIndexLE.single 0) (cavityReflection x)
      rw [cavityReflection_firstBasis, map_neg, hx]
  · exact (hder 1).trans (by simpa only [cavityReflection_secondBasis] using hcoord 1)


end SobolevReflection

/-- The physical arclength is invariant under centerline reflection. The
vertical faces are interchanged, and the two horizontal parametrizations
change sign in their arclength parameter. -/
theorem cavityReflection_measurePreserving_boundary :
    MeasurePreserving cavityReflection squareStokesArclength squareStokesArclength := by
  let I := Ioo (-1 : ℝ) 1
  let μ : Measure ℝ := volume.restrict I
  let N : ℝ → ℝ := fun t => -t
  have hN : MeasurePreserving N μ μ := by
    have he : N ⁻¹' I = I := by
      ext t
      change -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1
      simp only [mem_Ioo]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, by linarith⟩
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (show MeasurableSet I from measurableSet_Ioo)
    change MeasurePreserving N (volume.restrict (N ⁻¹' I)) μ at h
    rwa [he] at h
  have hR : Measurable cavityReflection := cavityReflection.continuous.measurable
  have hv (a : ℝ) : Measurable (planeVector a) := by
    apply Continuous.measurable
    unfold planeVector
    fun_prop
  have hh (a : ℝ) : Measurable (fun t => planeVector t a) := by
    apply Continuous.measurable
    unfold planeVector
    fun_prop
  have hvertical (a : ℝ) : cavityReflection ∘ planeVector a = planeVector (-a) := by
    funext t
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (cavityReflection_coordinates (planeVector a t)).1.trans (by simp)
    · exact (cavityReflection_coordinates (planeVector a t)).2.trans (by simp)
  have hhorizontal (a : ℝ) :
      cavityReflection ∘ (fun t => planeVector t a) = (fun t => planeVector t a) ∘ N := by
    funext t
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (cavityReflection_coordinates (planeVector t a)).1.trans (by simp [N])
    · exact (cavityReflection_coordinates (planeVector t a)).2.trans (by simp [N])
  have hV (a : ℝ) : (μ.map (planeVector a)).map cavityReflection = μ.map (planeVector (-a)) := by
    rw [Measure.map_map hR (hv a), hvertical]
  have hH (a : ℝ) :
      (μ.map (fun t => planeVector t a)).map cavityReflection =
        μ.map (fun t => planeVector t a) := by
    rw [Measure.map_map hR (hh a), hhorizontal, ← Measure.map_map (hh a) hN.measurable, hN.map_eq]
  refine ⟨hR, ?_⟩
  change (((μ.map (planeVector (-1)) + μ.map (planeVector 1)) +
    μ.map (fun t => planeVector t (-1))) + μ.map (fun t => planeVector t 1)).map
      cavityReflection = _
  simp only [Measure.map_add _ _ hR, hV, hH, neg_neg]
  rw [add_comm (μ.map (planeVector 1)) (μ.map (planeVector (-1)))]
  rfl


section SobolevTraceReflection

open SobolevMultiIndex

local notation "H" => SobolevEuclidean 2 1 2 G

/-- Scalar pullback by the physical centerline reflection. -/
def cavitySobolevReflection (u : H) : H :=
  Classical.choose (cavityReflection_exists_sobolevPullback u)

/-- The reflected Sobolev class has the reflected physical volume representative. -/
theorem cavitySobolevReflection_fn (u : H) :
    fn (cavitySobolevReflection u) =ᵐ[volume.restrict (G : Set V)]
      fun x => fn u (cavityReflection x) :=
  (Classical.choose_spec (cavityReflection_exists_sobolevPullback u)).1

/-- Reflection preserves the volume measure restricted to the physical cavity. -/
theorem cavityReflection_measurePreserving_volume :
    MeasurePreserving cavityReflection (volume.restrict (G : Set V))
      (volume.restrict (G : Set V)) := by
  have h := cavityReflection.measurePreserving.restrict_preimage
    squareStokesDomain.isOpen.measurableSet
  rwa [cavityReflection_preimage_square] at h

private theorem cavitySobolevReflection_sub (u v : H) :
    cavitySobolevReflection (u - v) = cavitySobolevReflection u - cavitySobolevReflection v := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  refine (cavitySobolevReflection_fn (u - v)).trans ?_
  have h := cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp (fn_sub u v)
  exact h.trans (((fn_sub _ _).trans
    ((cavitySobolevReflection_fn u).sub (cavitySobolevReflection_fn v))).symm)

private theorem cavitySobolevReflection_norm (u : H) : ‖cavitySobolevReflection u‖ = ‖u‖ := by
  let a := cavitySobolevReflection u
  let m := cavityReflection_measurePreserving_volume
  let F : (Lp ℝ 2 (volume.restrict (G : Set V))) →ₗᵢ[ℝ]
      (Lp ℝ 2 (volume.restrict (G : Set V))) :=
    Lp.compMeasurePreservingₗᵢ ℝ cavityReflection m
  have h := Classical.choose_spec (cavityReflection_exists_sobolevPullback u)
  have h0 : weakDeriv a 0 = F (weakDeriv u 0) := by
    apply Lp.ext
    exact h.1.trans (Lp.coeFn_compMeasurePreserving (weakDeriv u 0) m).symm
  have h1 : weakDeriv a (MultiIndexLE.single 0) = -F (weakDeriv u (MultiIndexLE.single 0)) := by
    apply Lp.ext
    refine h.2.1.trans ?_
    exact ((Lp.coeFn_neg (F (weakDeriv u (MultiIndexLE.single 0)))).trans
      ((Lp.coeFn_compMeasurePreserving (weakDeriv u (MultiIndexLE.single 0)) m).neg)).symm
  have h2 : weakDeriv a (MultiIndexLE.single 1) = F (weakDeriv u (MultiIndexLE.single 1)) := by
    apply Lp.ext
    exact h.2.2.trans (Lp.coeFn_compMeasurePreserving (weakDeriv u (MultiIndexLE.single 1)) m).symm
  have he : ‖a‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [Elliptic.norm_sq_eq, Fin.sum_univ_two, h0, h1, h2, norm_neg, F.norm_map]
  nlinarith only [he, norm_nonneg a, norm_nonneg u]

/-- Scalar Sobolev pullback by the cavity reflection is isometric. -/
theorem cavitySobolevReflection_isometry : Isometry cavitySobolevReflection :=
  Isometry.of_dist_eq fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← cavitySobolevReflection_sub, cavitySobolevReflection_norm]

/-- The physical Sobolev trace commutes with centerline reflection, including
for representatives without pointwise boundary values. -/
theorem cavitySobolevReflection_trace (u : H) :
    let tr := squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top
    (tr (cavitySobolevReflection u) : V → ℝ) =ᵐ[squareStokesArclength]
      fun x => tr u (cavityReflection x) := by
  let tr := squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top
  let C : (Lp ℝ 2 squareStokesArclength) →ₗᵢ[ℝ] (Lp ℝ 2 squareStokesArclength) :=
    Lp.compMeasurePreservingₗᵢ ℝ cavityReflection cavityReflection_measurePreserving_boundary
  have hG : Convex ℝ (G : Set V) :=
    ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hne : (G : Set V).Nonempty := ⟨0, by
    change (0 : ℝ) ∈ Ioo (-1) 1 ∧ (0 : ℝ) ∈ Ioo (-1) 1
    norm_num [mem_Ioo]⟩
  have hden := Convex.hasSmoothDensity squareStokesBoundaryData.isBounded hG hne
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨F, hF, _, w, hw, hwlim⟩ := hden.exists_seq_contDiff_one u
  have hclosure : MapsTo cavityReflection (closure (G : Set V)) (closure (G : Set V)) :=
    (show MapsTo cavityReflection (G : Set V) (G : Set V) from
      fun x hx => (cavityReflection_mem_square x).2 hx).closure cavityReflection.continuous
  have hrep (k : ℕ) :
      fn (cavitySobolevReflection (w k)) =ᵐ[volume.restrict (G : Set V)] F k ∘ cavityReflection :=
    (cavitySobolevReflection_fn (w k)).trans
      (cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp (hw k))
  have htr (k : ℕ) : tr (cavitySobolevReflection (w k)) = C (tr (w k)) := by
    have hleft : (tr (cavitySobolevReflection (w k)) : V → ℝ) =ᵐ[squareStokesArclength]
        F k ∘ cavityReflection :=
      squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (hrep k)
        ((hF k).continuous.continuousOn.comp cavityReflection.continuous.continuousOn hclosure)
    have hright : (C (tr (w k)) : V → ℝ) =ᵐ[squareStokesArclength] F k ∘ cavityReflection :=
      (Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_boundary).trans
        (cavityReflection_measurePreserving_boundary.quasiMeasurePreserving.ae_eq_comp
          (squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (hw k)
            (hF k).continuous.continuousOn))
    exact Lp.ext (hleft.trans hright.symm)
  have hl := (tr.continuous.comp cavitySobolevReflection_isometry.continuous
    ).continuousAt.tendsto.comp hwlim
  have hr := (C.continuous.comp tr.continuous).continuousAt.tendsto.comp hwlim
  have he : tr (cavitySobolevReflection u) = C (tr u) :=
    tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun k => (htr k).symm))
  change (tr (cavitySobolevReflection u) : V → ℝ) =ᵐ[squareStokesArclength]
    fun x => tr u (cavityReflection x)
  rw [he]
  exact Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_boundary

end SobolevTraceReflection


end
end ElmanSilvesterWathen.Chapter03
