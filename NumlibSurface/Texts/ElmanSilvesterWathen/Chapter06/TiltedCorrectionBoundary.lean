/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.Regularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ReferenceSquarePoissonRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedInteriorLayer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedJumpDistribution

/-!
# Elman, Silvester and Wathen, Chapter 6: Boundary continuity of the correction in Example 6.1.3

Each smooth cutoff supported away from the two jumps gives a homogeneous Poisson problem on the
physical square with an $L^2$ datum. The continuous representatives of these cutoffs agree with the
interior correction wherever the cutoff is one. This material accompanies Chapter 6 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 Filter MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian NNReal Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "Z" => SobolevEuclideanZero 2 1 2 S
local notation "μS" => volume.restrict (S : Set V)
local notation "β" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "e" => fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)
local notation "J" => tiltedLayerExceptionalPoints
local notation "K" => closure (S : Set V) \ J

private theorem squareTrace_mem_zero (u : H) (hu : poissonBoundaryTrace T univ u = 0) :
    u ∈ Z := by
  have ht := (poissonBoundaryTrace_ae_eq T (Set.univ : Set V) u).symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp hu)
  have ht' : (T).traceL 2 ENNReal.ofNat_ne_top u = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    simpa only [Measure.restrict_univ] using ht
  have hc : Convex ℝ (S : Set V) :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hn : (S : Set V).Nonempty := ⟨0, by change (0 : ℝ) ∈ Ioo (-1) 1 ∧ _; norm_num⟩
  exact (hc.hasSegmentProperty (S).isOpen hn).mem_zero_of_indicator_memSobolev (B).isBounded
    ENNReal.ofNat_ne_top
    ((T).indicator_memSobolevMultiIndex_of_traceL_eq_zero 2 ENNReal.ofNat_ne_top ht')

private theorem memLp_sq_mul {a f : V → ℝ} (ha : Continuous a) (hf : MemLp f 2 μS) :
    MemLp (fun x ↦ a x * f x) 2 μS := by
  have h₁ : MemLp a ⊤ μS := ha.memLp_restrict_of_isBounded (B).isBounded ⊤
  exact h₁.mul hf

set_option maxHeartbeats 1500000 in
-- Elaborate the Sobolev product map and both weak formulations on the square.
private theorem cutoffPoisson_regular (u : H) (h₀ : u ∈ Z) {F θ : V → ℝ}
    (hF : LocallyIntegrableOn F S volume)
    (heq : ∀ φ : 𝓓(S, ℝ), (∫ x, ∑ i, weakDeriv u (MultiIndexLE.single i) x *
      fderiv ℝ φ x (e i) ∂μS) = ∫ x, F x * φ x ∂μS)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθF : MemLp (fun x ↦ θ x * F x) 2 μS) :
    MemSobolevMultiIndex β (fun x ↦ θ x * fn u x) 2 2 S volume ∧
      ∃ v : V → ℝ, Continuous v ∧
        (fun x ↦ θ x * fn u x) =ᵐ[μS] v ∧ EqOn v 0 (frontier (S : Set V)) := by
  let θtop := IsSobolevCutoff.of_hasCompactSupport (Ω := (⊤ : Opens V))
    hθ hθc (subset_univ _)
  let P : Z →L[ℝ] H := (restrictL ℝ β 1 2 volume (le_top (a := S))) ∘L
    (extendZeroMulL ℝ β 2 volume θtop) ∘L (SobolevEuclideanZero.extendZeroL 2 2 S)
  let z : Z := ⟨u, h₀⟩
  have hPfn := Elliptic.fn_boundaryPiece_of_ops (le_refl S) θtop (P := P) (fun _ ↦ rfl)
  have hPd := Elliptic.weakDeriv_boundaryPiece_of_ops (le_refl S) θtop (P := P) (fun _ ↦ rfl)
  have hP₀ : P z ∈ Z :=
    Elliptic.mem_zero_of_fn_ae_eq_contDiff_mul (le_refl S) hθ inter_subset_right hPfn z
  let G (x : V) := θ x * F x
    - 2 * ∑ i, fderiv ℝ θ x (e i) * weakDeriv u (MultiIndexLE.single i) x
    - (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ θ y (e i)) x (e i)) * fn u x
  have hD (i : Fin 2) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ θ x (e i)) :=
    (hθ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hDD (i : Fin 2) :
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ θ y (e i)) x (e i)) :=
    ((hD i).fderiv_right (m := ∞) le_rfl).continuous.clm_apply continuous_const
  have hG : MemLp G 2 μS :=
    (hθF.sub ((memLp_finsetSum Finset.univ fun i _ ↦ memLp_sq_mul (hD i).continuous
      (Lp.memLp (weakDeriv u (MultiIndexLE.single i)))).const_mul 2)).sub
      (memLp_sq_mul (continuous_finsetSum _ fun i _ ↦ hDD i) (memLp u))
  have hweak (v : H) (hv : v ∈ Z) :
      Elliptic.dirichletForm S (P z) v = Elliptic.load S (hG.toLp G) v := by
    refine Elliptic.dirichletForm_eq_load_of_forall_testFunctions (fun ψ hψ ↦ ?_) hv
    obtain ⟨φ, hφ⟩ := hψ
    rw [Elliptic.dirichletForm_apply_eq_of_ae_eq (hPd z) hφ,
      Elliptic.load_apply_eq_of_ae_eq hG.coeFn_toLp hφ]
    exact Elliptic.sum_integral_cutoff_eq e ((memLp u).locallyIntegrableOn one_le_two) hF
      (Elliptic.weakDeriv_hasWeakIteratedLineDerivOn_single u) heq hθ φ
  obtain ⟨h₂, v, hv, hvae, hv₀⟩ := squareStokes_poissonH2_of_weak (P z) hP₀ (hG.toLp G) hweak
  exact ⟨h₂.congr_ae (hPfn z), v, hv, (hPfn z).symm.trans hvae, hv₀⟩

private theorem liftSource_continuousOn (ε : ℝ) :
    ContinuousOn (example613LiftCorrectionSource ε) K := by
  intro x hx
  have hn : x ≠ referenceSquareFacePoint .bottom 0 ∧ x ≠ referenceSquareFacePoint .top 1 := by
    simpa only [tiltedLayerExceptionalPoints, mem_insert_iff, mem_singleton_iff, not_or] using hx.2
  have h := example613BoundaryLift_contDiffAt hx.1 hn.1 hn.2
  have hD := h.fderiv_right (m := 1) le_rfl
  have h₂ := (hD.fderiv_right (m := 0) le_rfl).continuousAt
  have hlap : ContinuousAt (Δ example613BoundaryLift) x := by
    rw [show Δ example613BoundaryLift = fun y ↦ ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ example613BoundaryLift) y (e i) (e i) from
      funext (EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single _)]
    simp only [Fin.sum_univ_two]
    exact ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const)
  exact ((continuousAt_const.mul hlap).sub
    (hD.continuousAt.clm_apply continuousAt_const)).continuousWithinAt

private theorem cutoffLiftSource_memLp (ε : ℝ) {θ : V → ℝ} (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) (hJ : tsupport θ ⊆ Jᶜ) :
    MemLp (fun x ↦ θ x * example613LiftCorrectionSource ε x) 2 μS := by
  let C := tsupport θ ∩ closure (S : Set V)
  have hC : IsCompact C := hθc.inter_right isClosed_closure
  have hCK : C ⊆ K := fun _ hx ↦ ⟨hx.2, hJ hx.1⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
    (hθ.continuousOn.mul ((liftSource_continuousOn ε).mono hCK))
  let : IsFiniteMeasure μS := (B).isFiniteMeasure_volume_restrict
  refine MemLp.of_bound (hθ.aestronglyMeasurable.mul
    (example613LiftCorrectionSource_memLp ε).aestronglyMeasurable) (max M 0) ?_
  filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx
  by_cases hs : x ∈ tsupport θ
  · exact (hM x ⟨hs, subset_closure hx⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, norm_zero]
    exact le_max_right _ _

private def correctionDrift (u : H) (x : V) : ℝ :=
  ∑ i : Fin 2, example_6_1_3.wind (0 : V) i * weakDeriv u (MultiIndexLE.single i) x

private theorem correctionDrift_memLp (u : H) : MemLp (correctionDrift u) 2 μS :=
  memLp_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (weakDeriv u (MultiIndexLE.single i))).const_mul _

/-- A smooth, compactly supported cutoff away from the two jumps turns the
homogeneous finite-energy correction of Example 6.1.3 into an $H^2$ field on
the square with a continuous representative that vanishes on its boundary. -/
theorem example613Correction_cutoffH2 {ε : ℝ} (hε : 0 < ε) (u : H)
    (h₀ : poissonBoundaryTrace T univ u = 0)
    (heq : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS)
    {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hJ : tsupport θ ⊆ Jᶜ) :
    MemSobolevMultiIndex β (fun x ↦ θ x * fn u x) 2 2 S volume ∧
      ∃ v : V → ℝ, Continuous v ∧
        (fun x ↦ θ x * fn u x) =ᵐ[μS] v ∧ EqOn v 0 (frontier (S : Set V)) := by
  let F (x : V) := ε⁻¹ * (example613LiftCorrectionSource ε x - correctionDrift u x)
  have hsource := example613LiftCorrectionSource_memLp ε
  have hdrift := correctionDrift_memLp u
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    have h : (1 : ℝ≥0) ≤ 4 / 3 := (le_div_iff₀ (by norm_num)).2 (by norm_num)
    simpa only [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
      ENNReal.coe_one] using ENNReal.coe_le_coe.mpr h
  have hFl := hsource.locallyIntegrableOn hp
  have hCl := hdrift.locallyIntegrableOn one_le_two
  have hF : LocallyIntegrableOn F S volume := (hFl.sub hCl).smul ε⁻¹
  have hθF : MemLp (fun x ↦ θ x * F x) 2 μS := by
    refine (((cutoffLiftSource_memLp ε hθ.continuous hθc hJ).sub
      (memLp_sq_mul hθ.continuous hdrift)).const_mul ε⁻¹).ae_eq ?_
    exact Eventually.of_forall fun x ↦ by simp only [F, Pi.sub_apply]; ring
  refine cutoffPoisson_regular u (squareTrace_mem_zero u h₀) hF (fun φ ↦ ?_) hθ hθc hθF
  have hl := example613Correction_test_equation ε u φ heq
  change ε * (∫ x, ∑ i, weakDeriv u (MultiIndexLE.single i) x * fderiv ℝ φ x (e i) ∂μS) +
    (∫ x, correctionDrift u x * φ x ∂μS) =
      ∫ x, example613LiftCorrectionSource ε x * φ x ∂μS at hl
  have hI (f : V → ℝ) (hf : LocallyIntegrableOn f S volume) :
      Integrable (fun x ↦ f x * φ x) μS := by
    have h := hf.integrable_smul_left_of_tsupport_subset φ.contDiff.continuous φ.hasCompactSupport
      φ.tsupport_subset
    exact h.integrableOn.congr_fun (fun x _ ↦ by simp [smul_eq_mul, mul_comm])
      (S).isOpen.measurableSet
  have hFφ : (∫ x, F x * φ x ∂μS) =
      ε⁻¹ * ((∫ x, example613LiftCorrectionSource ε x * φ x ∂μS) -
        ∫ x, correctionDrift u x * φ x ∂μS) := by
    simp only [F, mul_assoc, sub_mul]
    rw [integral_const_mul, integral_sub (hI _ hFl) (hI _ hCl)]
  rw [hFφ, ← hl, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

private theorem tiltedJumps_closed : IsClosed J := by
  unfold tiltedLayerExceptionalPoints
  exact (Set.finite_singleton _ |>.insert _).isClosed

/-- The finite-energy correction has an almost everywhere equal representative
continuous on the closed square away from the two jumps. It vanishes at every
boundary point and agrees with the difference between the classical total field
and the lift in the interior. -/
theorem example613Correction_exists_continuousOn {ε : ℝ} (hε : 0 < ε) (u : H)
    (h₀ : poissonBoundaryTrace T univ u = 0)
    (heq : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS) :
    ∃ correction total : V → ℝ, fn u =ᵐ[μS] correction ∧
      ContinuousOn correction K ∧ EqOn correction 0 (frontier (S : Set V)) ∧
      ContDiffOn ℝ ∞ total (S : Set V) ∧
      (∀ x ∈ (S : Set V), convectionDiffusionOperator ε example_6_1_3.wind total x = 0) ∧
      EqOn (fun x ↦ example613BoundaryLift x + correction x) total S := by
  obtain ⟨total, htotal, htae, hpde⟩ := example613TotalField_exists_classical hε u heq
  let core (y : V) := total y - example613BoundaryLift y
  let correction := (S : Set V).indicator core
  have hcore : fn u =ᵐ[μS] core := by
    filter_upwards [htae] with y hy
    change example613BoundaryLift y + fn u y = total y at hy
    dsimp only [core]
    linarith only [hy]
  have hcorec : ContinuousOn core (S : Set V) :=
    htotal.continuousOn.sub example613BoundaryLift_contDiffOn.continuousOn
  have hc₀ : EqOn correction 0 (frontier (S : Set V)) := by
    intro y hy
    rw [(S).isOpen.frontier_eq] at hy
    exact indicator_of_notMem hy.2 _
  refine ⟨correction, total, ?_, ?_, hc₀, htotal, hpde, ?_⟩
  · filter_upwards [hcore, ae_restrict_mem (S).isOpen.measurableSet] with y hy hyS
    dsimp only [correction]
    rw [indicator_of_mem hyS, hy]
  · intro x hx
    obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.mp tiltedJumps_closed.isOpen_compl x hx.2
    let bump : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hbJ : tsupport (bump : V → ℝ) ⊆ Jᶜ := by
      rw [bump.tsupport_eq]
      exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrJ
    obtain ⟨-, g, hgc, hgae, hg₀⟩ :=
      example613Correction_cutoffH2 hε u h₀ heq bump.contDiff bump.hasCompactSupport hbJ
    let O := (S : Set V) ∩ ball x (r / 4)
    have hO : IsOpen O := (S).isOpen.inter isOpen_ball
    have hμ : volume.restrict O ≤ μS := Measure.restrict_mono inter_subset_left le_rfl
    have hgEq : EqOn core g O := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO
        (hcorec.mono inter_subset_left) hgc.continuousOn
      filter_upwards [ae_mono hμ hcore, ae_mono hμ hgae, ae_restrict_mem hO.measurableSet]
        with y hyc hyg hyO
      have hh : bump y = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hyO.2)
      rw [hh, one_mul, hyc] at hyg
      exact hyg
    refine hgc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity : 0 < r / 4))]
      with y hy hyb
    by_cases hyS : y ∈ (S : Set V)
    · dsimp only [correction]
      rw [indicator_of_mem hyS]
      exact hgEq ⟨hyS, hyb⟩
    · dsimp only [correction]
      rw [indicator_of_notMem hyS]
      exact (hg₀ (by rw [(S).isOpen.frontier_eq]; exact ⟨hy.1, hyS⟩)).symm
  · intro x hx
    dsimp only [correction]
    rw [indicator_of_mem hx]
    dsimp only [core]
    ring

private theorem referenceFace_mem_frontier (face : ReferenceSquareFace) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : referenceSquareFacePoint face t ∈ frontier (S : Set V) := by
  rw [(S).isOpen.frontier_eq]
  refine ⟨(mem_closure_squareDomain_iff _).2 ?_, ?_⟩
  · cases face <;> norm_num [referenceSquareFacePoint, mem_Icc, ht.1.le, ht.2.le]
  · change referenceSquareFacePoint face t ∉ squareDomain
    cases face <;> norm_num [referenceSquareFacePoint, squareDomain, mem_Ioo]

/-- The total weak field in Example 6.1.3 has a smooth interior representative
continuous up to the matching part of the closed square and attaining the
prescribed data on every open face away from the two jumps. -/
theorem example613TotalField_exists_classical_boundary {ε : ℝ} (hε : 0 < ε) (u : H)
    (h₀ : poissonBoundaryTrace T univ u = 0)
    (heq : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS) :
    ∃ v : V → ℝ, example613TotalField u =ᵐ[μS] v ∧
      ContDiffOn ℝ ∞ v tiltedLayerSquare ∧
      ContinuousOn v (tiltedLayerClosedSquare \ J) ∧ HasExample613DirichletData v ∧
      ∀ x ∈ tiltedLayerSquare, convectionDiffusionOperator ε example_6_1_3.wind v x = 0 := by
  obtain ⟨c, total, hcae, hcc, hc₀, htd, htpde, hct⟩ :=
    example613Correction_exists_continuousOn hε u h₀ heq
  let v (x : V) := example613BoundaryLift x + c x
  have hClosed : closure (S : Set V) = tiltedLayerClosedSquare :=
    Set.ext mem_closure_squareDomain_iff
  refine ⟨v, ?_, htd.congr hct, ?_, ?_, ?_⟩
  · exact hcae.mono fun x hx ↦ congrArg (example613BoundaryLift x + ·) hx
  · rw [← hClosed]
    refine ContinuousOn.add (fun x hx ↦ ?_) hcc
    have hn : x ≠ referenceSquareFacePoint .bottom 0 ∧
        x ≠ referenceSquareFacePoint .top 1 := by
      simpa only [tiltedLayerExceptionalPoints, mem_insert_iff, mem_singleton_iff, not_or]
        using hx.2
    exact (example613BoundaryLift_continuousAt hx.1 hn.1 hn.2).continuousWithinAt
  · intro face t ht hnot g hg
    have hfront := referenceFace_mem_frontier face ht
    have hface := example613BoundaryLift_face_values ht.2
    change example613BoundaryLift (referenceSquareFacePoint face t) +
      c (referenceSquareFacePoint face t) = g t
    rw [hc₀ hfront, Pi.zero_apply, add_zero]
    cases face with
    | bottom =>
      have hn : t ≠ 0 := fun hz ↦ hnot (by simp [hz, tiltedLayerExceptionalPoints])
      simp only [example_6_1_3, ReferenceSquareDatum.dirichlet.injEq] at hg
      rw [← hg]
      exact hface.2.2.2 hn
    | top =>
      simp only [example_6_1_3, ReferenceSquareDatum.dirichlet.injEq] at hg
      rw [← hg]
      exact hface.2.2.1
    | left =>
      simp only [example_6_1_3, ReferenceSquareDatum.dirichlet.injEq] at hg
      rw [← hg]
      exact hface.1
    | right =>
      simp only [example_6_1_3, ReferenceSquareDatum.dirichlet.injEq] at hg
      rw [← hg]
      exact hface.2.1
  · intro x hx
    have hn : v =ᶠ[𝓝 x] total := eventually_of_mem ((S).isOpen.mem_nhds hx) fun _ hy ↦ hct hy
    rw [convectionDiffusionOperator, (InnerProductSpace.laplacian_congr_nhds hn).eq_of_nhds,
      classicalConvection, gradient, hn.fderiv_eq]
    exact htpde x hx

end

end ElmanSilvesterWathen.Chapter06
