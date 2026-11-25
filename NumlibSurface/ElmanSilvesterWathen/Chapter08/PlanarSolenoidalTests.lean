/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.PolygonTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02
import Mathlib.Topology.Separation.Hausdorff

/-! # Smooth solenoidal tests on a triangulated planar domain -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Function EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "e[" i "]" => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

private theorem exists_compactStreamFunction {x : V} {G : Set V}
    (hG : IsOpen G) (hx : x ∈ G) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ G ∧
      fderiv ℝ ψ x e[1] = 1 := by
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.mp hG x hx
  have hsmall : Metric.closedBall x (r / 2) ⊆ G :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrG
  obtain ⟨χ, hχ, hχone, hχc, hχG⟩ :=
    (isCompact_closedBall x (r / 2)).exists_contDiff_eqOn_one_hasCompactSupport hG hsmall
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let ψ : V → ℝ := fun y => χ y * L (y - x)
  have hsupp : tsupport ψ ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨ψ, hχ.mul (L.contDiff.comp (contDiff_id.sub contDiff_const)),
    hχc.of_isClosed_subset (isClosed_tsupport ψ) hsupp, hsupp.trans hχG, ?_⟩
  have hnear : ψ =ᶠ[𝓝 x] fun y => L (y - x) := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
    simp [ψ, hχone (Metric.ball_subset_closedBall hy)]
  have hd : HasFDerivAt (fun y : V => L (y - x)) L x := by
    change HasFDerivAt (L ∘ fun y => y - x) L x
    simpa using L.hasFDerivAt.comp x (hasFDerivAt_id x |>.sub_const x)
  rw [hnear.fderiv_eq, hd.fderiv]
  simp [L, EuclideanSpace.single]

private theorem compactStreamFunction_velocity {D : Opens V} (T : Triangulation D)
    (hT : T.InteriorEdgesSubset) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψD : tsupport ψ ⊆ (D : Set V)) :
    ∃ u : StokesVelocity D,
      stokesBoundaryTrace D (T.traceFamily hT) univ u = 0 ∧ stokesDivergence D u = 0 ∧
      fn (u 0) =ᵐ[volume.restrict (D : Set V)] (fun x => fderiv ℝ ψ x e[1]) ∧
      fn (u 1) =ᵐ[volume.restrict (D : Set V)] (fun x => -fderiv ℝ ψ x e[0]) := by
  let u₀ : V → ℝ := fun x => fderiv ℝ ψ x e[1]
  let u₁ : V → ℝ := fun x => -fderiv ℝ ψ x e[0]
  have hF : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hc₀ : ContDiff ℝ ∞ u₀ := hF.clm_apply contDiff_const
  have hc₁ : ContDiff ℝ ∞ u₁ := (hF.clm_apply contDiff_const).neg
  obtain ⟨a, ha⟩ : ∃ a : H[D], fn a =ᵐ[volume.restrict (D : Set V)] u₀ :=
    hc₀.exists_sobolevMultiIndex_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hψc e[1])
  obtain ⟨b, hb⟩ : ∃ b : H[D], fn b =ᵐ[volume.restrict (D : Set V)] u₁ :=
    hc₁.exists_sobolevMultiIndex_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hψc e[0]).neg
  let u : StokesVelocity D := WithLp.toLp 2 ![a, b]
  have h0 : u 0 = a := rfl
  have h1 : u 1 = b := rfl
  refine ⟨u, ?_, ?_, by rw [h0]; exact ha, by rw [h1]; exact hb⟩
  · apply (stokesFullTrace_eq_zero_iff D (T.traceFamily hT) u).2
    intro i
    rw [T.traceFamily_traceL hT]
    apply Lp.eq_zero_iff_ae_eq_zero.2
    have hz : ∀ x ∈ frontier (D : Set V), fderiv ℝ ψ x = 0 := by
      intro x hx
      exact fderiv_of_notMem_tsupport ℝ fun hs => (D.isOpen.frontier_eq ▸ hx).2 (hψD hs)
    have trace_zero (v : H[D]) {g : V → ℝ} (hv : fn v =ᵐ[volume.restrict (D : Set V)] g)
        (hg : Continuous g) (hzero : ∀ x ∈ frontier (D : Set V), g x = 0) :
        T.traceL 2 ENNReal.ofNat_ne_top v = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.2
      refine (T.traceL_ae_eq_of_continuousOn ENNReal.ofNat_ne_top v hv hg.continuousOn).trans ?_
      filter_upwards [T.boundaryData.ae_mem_frontier] with x hx
      exact hzero x hx
    change (T.traceL 2 ENNReal.ofNat_ne_top (u i) : V → ℝ) =ᵐ[T.boundaryMeasure] 0
    refine Lp.eq_zero_iff_ae_eq_zero.mp ?_
    have ha0 := trace_zero a ha hc₀.continuous (fun x hx => by simp [u₀, hz x hx])
    have hb0 := trace_zero b hb hc₁.continuous (fun x hx => by simp [u₁, hz x hx])
    fin_cases i
    · exact ha0
    · exact hb0
  · rw [stokesDivergence_apply, Fin.sum_univ_two, h0, h1]
    apply Lp.eq_zero_iff_ae_eq_zero.2
    filter_upwards [Lp.coeFn_add (weakDeriv a (MultiIndexLE.single 0))
      (weakDeriv b (MultiIndexLE.single 1)),
      SobolevEuclidean.weakDeriv_single_ae_eq_fderiv a (hc₀.of_le (by simp)) ha 0,
      SobolevEuclidean.weakDeriv_single_ae_eq_fderiv b (hc₁.of_le (by simp)) hb 1]
      with x hadd ha' hb'
    have hdiff := (hF.differentiable (by simp)).differentiableAt (x := x)
    have hA : fderiv ℝ u₀ x e[0] = fderiv ℝ (fderiv ℝ ψ) x e[0] e[1] := by
      unfold u₀
      rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
      simp
    have hB : fderiv ℝ u₁ x e[1] = -fderiv ℝ (fderiv ℝ ψ) x e[1] e[0] := by
      change (fderiv ℝ (-(fun y => fderiv ℝ ψ y e[0])) x) e[1] = _
      rw [fderiv_neg, fderiv_clm_apply hdiff (differentiableAt_const _)]
      simp
    rw [hadd, Pi.add_apply, ha', hb', hA, hB,
      (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq e[0] e[1], add_neg_cancel]
    rfl

local notation "T₀[" T "," hT "]" => stokesBoundaryTrace _ (Triangulation.traceFamily T hT) univ
local notation "S[" T "," hT "]" => solenoidalVelocitySpace _ T₀[T,hT]

/-- The divergence-free Sobolev velocity space on a nonempty enclosed polygon
contains linearly independent families of every finite size. -/
theorem exists_linearIndependent_solenoidalVelocity {D : Opens V} (T : Triangulation D)
    (hT : T.InteriorEdgesSubset) (hD : (D : Set V).Nonempty) (n : ℕ) :
    ∃ z : Fin n → S[T,hT], LinearIndependent ℝ z := by
  obtain ⟨x₀, hx₀⟩ := hD
  let hInf : Set.Infinite (D : Set V) := infinite_of_mem_nhds x₀ (D.isOpen.mem_nhds hx₀)
  let pts : Fin n ↪ D := Fin.valEmbedding.trans (Set.Infinite.natEmbedding (D : Set V) hInf)
  let x (i : Fin n) : V := pts i
  have hx (i : Fin n) : x i ∈ (D : Set V) := (pts i).property
  have hinj : Injective x := Subtype.val_injective.comp pts.injective
  obtain ⟨G, hG, hdis⟩ := (finite_range x).t2_separation
  have hex (i : Fin n) : ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ G (x i) ∩ D ∧ fderiv ℝ ψ (x i) e[1] = 1 :=
    exists_compactStreamFunction ((hG (x i)).2.inter D.isOpen) ⟨(hG (x i)).1, hx i⟩
  choose ψ hψ hψc hψs hψx using hex
  have hvel (i : Fin n) := compactStreamFunction_velocity T hT (hψ i) (hψc i)
    ((hψs i).trans inter_subset_right)
  choose u hut hud hu₀ _hu₁ using hvel
  let z (i : Fin n) : S[T,hT] := ⟨u i, hut i, hud i⟩
  let L : S[T,hT] →ₗ[ℝ] StokesPressure D :=
    ((SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      1 2 D volume).comp (PiLp.proj 2 (fun _ : Fin 2 => H[D]) 0)).toLinearMap.comp
        (S[T,hT] : Submodule ℝ (StokesVelocity D)).subtype
  let a (i : Fin n) := L (z i)
  have hae (i : Fin n) : (a i : V → ℝ) =ᵐ[volume.restrict (D : Set V)]
      fun y => fderiv ℝ (ψ i) y e[1] := hu₀ i
  have hne (i : Fin n) : a i ≠ 0 := by
    intro h
    have hh : (fun y => fderiv ℝ (ψ i) y e[1]) =ᵐ[volume.restrict (D : Set V)] 0 :=
      (hae i).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)
    have hc : Continuous (fun y => fderiv ℝ (ψ i) y e[1]) :=
      ((hψ i).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
    have hval := Measure.eqOn_open_of_ae_eq hh D.isOpen hc.continuousOn continuousOn_const (hx i)
    simp only [hψx i, Pi.zero_apply, one_ne_zero] at hval
  have horth (i j : Fin n) (hij : i ≠ j) : ⟪a i, a j⟫_ℝ = 0 := by
    rw [L2.inner_eq_integral_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [hae i, hae j] with y hyi hyj
    have hd : Disjoint (G (x i)) (G (x j)) :=
      hdis (mem_range_self i) (mem_range_self j) (hinj.ne hij)
    have hv : y ∉ tsupport (ψ i) ∨ y ∉ tsupport (ψ j) := by
      by_contra! hh
      exact disjoint_left.mp hd (hψs i hh.1).1 (hψs j hh.2).1
    change (a i) y * (a j) y = 0
    rw [hyi, hyj]
    rcases hv with h | h
    · rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, zero_mul]
    · rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero]
  refine ⟨z, Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  have hcs : ∑ j, c j • a j = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg L hc
  have hz : ⟪a i, ∑ j, c j • a j⟫_ℝ = 0 := by rw [hcs, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single i] at hz
  · rw [real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_right (inner_self_ne_zero.mpr (hne i))
  · intro j _ hji
    rw [real_inner_smul_right, horth i j hji.symm, mul_zero]
  · simp

/-- A nonempty triangulated enclosure has nonzero solenoidal velocities
of arbitrarily small norm that satisfy any prescribed finite-dimensional
homogeneous linear conditions. -/
theorem exists_small_solenoidalVelocity_mem_ker {D : Opens V} (T : Triangulation D)
    (hT : T.InteriorEdgesSubset) (hD : (D : Set V).Nonempty)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : S[T,hT] →ₗ[ℝ] W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : S[T,hT], u ≠ 0 ∧ ‖u‖ < δ ∧ L u = 0 := by
  have hn : ¬ Injective L := by
    intro hi
    let : Module.Finite ℝ S[T,hT] := Module.Finite.of_injective L hi
    obtain ⟨z, hz⟩ := exists_linearIndependent_solenoidalVelocity T hT hD
      (Module.finrank ℝ S[T,hT] + 1)
    have hc := hz.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  have hex : ∃ a : S[T,hT], a ≠ 0 ∧ L a = 0 := by
    by_contra! hh
    exact hn (LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun a ha => by
      by_contra hne
      exact (hh a hne) ha))
  obtain ⟨a, ha, hL⟩ := hex
  have hc : 0 < δ / (2 * ‖a‖) := div_pos hδ (by positivity)
  refine ⟨(δ / (2 * ‖a‖)) • a, smul_ne_zero hc.ne' ha, ?_, by rw [map_smul, hL, smul_zero]⟩
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  linarith

end
end ElmanSilvesterWathen.Chapter08
