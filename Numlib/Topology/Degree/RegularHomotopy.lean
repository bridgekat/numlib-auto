/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Topology.Degree.RegularApproximation
import Numlib.Topology.Maps.ParametricFiber

/-!
# Continuation of the signed count at regular fibers

The signed count uses finite regular fibers and determinant signs. Local
continuation and its consequence for homotopies through regular slices
use the implicit function theorem and compactness.
-/

open Bornology Filter Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The signed count of the target fiber in a state set. At a regular
finite fiber each root contributes the sign of its Fréchet determinant. -/
noncomputable def regularSignedCount (g : E → E) (K : Set E) (p : E) : ℤ :=
  ∑ᶠ x ∈ {x ∈ K | g x = p}, if 0 < (fderiv ℝ g x).det then 1 else -1

omit [Fintype ι] in
/-- On a finite fiber the signed count is the ordinary finite sum of
the determinant signs. -/
theorem regularSignedCount_eq_sum {g : E → E} {K : Set E} {p : E}
    (h : {x ∈ K | g x = p}.Finite) :
    regularSignedCount g K p =
      ∑ x ∈ h.toFinset, (if 0 < (fderiv ℝ g x).det then 1 else -1 : ℤ) :=
  finsum_mem_eq_finite_toFinset_sum _ h

/-- Every Brouwer degree agrees with the intrinsic signed count at an
admissible regular target. -/
theorem value_eq_regularSignedCount (d : BrouwerDegree E) {g : E → E} {U : Set E} {p : E}
    (hg : Admissible g U p) (hgc : ContDiff ℝ 1 g)
    (hreg : ∀ x ∈ U, g x = p → (fderiv ℝ g x).det ≠ 0) :
    d.value g U p = regularSignedCount g U p := by
  rw [d.value_eq_sum_det_sign_of_regular hg hgc hreg,
    regularSignedCount_eq_sum (hg.finite_preimage_of_regular hgc hreg)]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : P × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {q : P → EuclideanSpace ℝ ι} {K : Set (EuclideanSpace ℝ ι)} {a : P}

private theorem fderiv_section_eq (hH : ContDiff ℝ 1 H) (z : P × E) :
    fderiv ℝ (fun x ↦ H (z.1, x)) z.2 =
      (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P E) :=
  (((hH.differentiable one_ne_zero z).hasFDerivAt).comp z.2
    (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

private theorem continuous_sectionDet (hH : ContDiff ℝ 1 H) :
    Continuous (fun z : P × E ↦ (fderiv ℝ (fun x ↦ H (z.1, x)) z.2).det) := by
  simp only [fderiv_section_eq hH]
  exact ContinuousLinearMap.continuous_det.comp
    ((hH.continuous_fderiv (by simp)).clm_comp continuous_const)

/-- Regularity of all roots in a compact state set persists for nearby
parameters, including continuously moving targets. -/
theorem eventually_regularSlice_of_isCompact (hK : IsCompact K) (hH : ContDiff ℝ 1 H)
    (hq : ContinuousAt q a)
    (hreg : ∀ x ∈ K, H (a, x) = q a → (fderiv ℝ (fun y ↦ H (a, y)) x).det ≠ 0) :
    ∀ᶠ t in 𝓝 a, ∀ x ∈ K, H (t, x) = q t → (fderiv ℝ (fun y ↦ H (t, y)) x).det ≠ 0 := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  by_cases he : H (a, x) = q a
  · have hd := hreg x hx he
    have hnear : ∀ᶠ z : P × E in 𝓝 (a, x),
        (fderiv ℝ (fun y ↦ H (z.1, y)) z.2).det ≠ 0 :=
      ((continuous_sectionDet hH).continuousAt.ne_iff_eventually_ne continuousAt_const).mp hd
    exact hnear.mono fun _ hz _ ↦ hz
  · have hqc : ContinuousAt (fun z : P × E ↦ q z.1) (a, x) :=
      hq.comp continuous_fst.continuousAt
    exact ((hH.continuous.continuousAt.ne_iff_eventually_ne hqc).mp he).mono
      fun _ hz hr ↦ (hz hr).elim

private theorem exists_regularBranch [CompleteSpace P] {x : E}
    (hH : ContDiff ℝ 1 H) (hq : ContinuousAt q a)
    (hxK : x ∈ interior K) (he : H (a, x) = q a)
    (hreg : (fderiv ℝ (fun y ↦ H (a, y)) x).det ≠ 0) :
    ∃ b : P → E, Tendsto b (𝓝 a) (𝓝 x) ∧
      (∀ᶠ t in 𝓝 a, b t ∈ ParametricFiber.fiber K H q t) ∧
      ∀ᶠ z : P × E in 𝓝 (a, x), H z = q z.1 → b z.1 = z.2 := by
  let F (z : (P × E) × E) := H (z.1.1, z.2) - z.1.2
  let u : (P × E) × E := ((a, q a), x)
  have hFc : ContDiff ℝ 1 F :=
    (hH.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
  have hFt : ContDiffAt ℝ 1 F u := hFc.contDiffAt
  have hFu : F u = 0 := sub_eq_zero.mpr he
  let I := ContinuousLinearMap.inr ℝ (P × E) E
  have hraw : HasFDerivAt (fun y ↦ F ((a, q a), y))
      ((fderiv ℝ F u).comp I) x :=
    (hFc.differentiable one_ne_zero u).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (a, q a) x)
  have hs : ContDiff ℝ 1 (fun y ↦ H (a, y)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hslice : HasFDerivAt (fun y ↦ F ((a, q a), y))
      (fderiv ℝ (fun y ↦ H (a, y)) x) x :=
    (hs.differentiable one_ne_zero x).hasFDerivAt.sub_const (q a)
  have hi : ((fderiv ℝ F u).comp I).IsInvertible := by
    rw [hraw.unique hslice]
    have hInj : Function.Injective (fderiv ℝ (fun y ↦ H (a, y)) x) :=
      LinearMap.ker_eq_bot.mp (by
        by_contra hn
        exact hreg (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
    exact ⟨(LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (fun y ↦ H (a, y)) x).toLinearMap hInj).toContinuousLinearEquiv, rfl⟩
  let ψ := hFt.implicitFunction one_ne_zero hi
  let b (t : P) := ψ (t, q t)
  have hpa : Tendsto (fun t ↦ (t, q t)) (𝓝 a) (𝓝 (a, q a)) :=
    tendsto_id.prodMk_nhds hq.tendsto
  have hψ : Tendsto ψ (𝓝 (a, q a)) (𝓝 x) := by
    have h := (hFt.contDiffAt_implicitFunction one_ne_zero hi).continuousAt.tendsto
    simpa only [hFt.implicitFunction_apply_self one_ne_zero hi] using h
  have hb := hψ.comp hpa
  refine ⟨b, hb, ?_, ?_⟩
  · have hK : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
    have hsolve := hpa.eventually (hFt.eventually_apply_implicitFunction one_ne_zero hi)
    filter_upwards [hb.eventually hK, hsolve] with t htK htEq
    exact ⟨htK, sub_eq_zero.mp (htEq.trans hFu)⟩
  · have hpar : ContinuousAt (fun z : P × E ↦ (z.1, q z.1)) (a, x) :=
      continuous_fst.continuousAt.prodMk (hq.comp continuous_fst.continuousAt)
    have hSnd : ContinuousAt (Prod.snd : P × E → E) (a, x) :=
      continuous_snd.continuousAt
    have hpar' := hpar.prodMk hSnd
    have heq := hpar'.tendsto.eventually
      (hFt.eventually_apply_eq_iff_implicitFunction one_ne_zero hi)
    exact heq.mono fun z hz he' ↦ hz.mp ((sub_eq_zero.mpr he').trans hFu.symm)

/-- At a regular fiber in the interior of a compact state set, the
determinant-sign count is locally constant in the parameter. -/
theorem eventually_regularSignedCount_eq_of_isCompact [CompleteSpace P]
    (hK : IsCompact K) (hH : ContDiff ℝ 1 H) (hq : ContinuousAt q a)
    (hint : ∀ x ∈ K, H (a, x) = q a → x ∈ interior K)
    (hreg : ∀ x ∈ K, H (a, x) = q a → (fderiv ℝ (fun y ↦ H (a, y)) x).det ≠ 0) :
    ∀ᶠ t in 𝓝 a, regularSignedCount (fun x ↦ H (t, x)) K (q t) =
      regularSignedCount (fun x ↦ H (a, x)) K (q a) := by
  let g (x : E) := H (a, x)
  have hg : ContDiff ℝ 1 g := hH.comp (contDiff_const.prodMk contDiff_id)
  have hfin : (ParametricFiber.fiber K H q a).Finite :=
    finite_regular_fiber_inter_compact hK hg hreg
  let w (z : P × E) : ℤ := if 0 < (fderiv ℝ (fun y ↦ H (z.1, y)) z.2).det then 1 else -1
  have hw (x : E) (hx : x ∈ ParametricFiber.fiber K H q a) :
      ∀ᶠ z : P × E in 𝓝 (a, x), w z = w (a, x) := by
    let D (z : P × E) := (fderiv ℝ (fun y ↦ H (z.1, y)) z.2).det
    have hD : Continuous D := continuous_sectionDet hH
    have hd := hreg x hx.1 hx.2
    by_cases hpos : 0 < D (a, x)
    · filter_upwards [hD.continuousAt.eventually_mem (Ioi_mem_nhds hpos)] with z hz
      exact (ite_eq_left hz).trans (ite_eq_left hpos).symm
    · have hneg : D (a, x) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hd
      filter_upwards [hD.continuousAt.eventually_mem (Iio_mem_nhds hneg)] with z hz
      exact (ite_eq_right (not_lt_of_gt hz)).trans (ite_eq_right hpos).symm
  exact ParametricFiber.eventually_finsum_eq w hK (fun _ _ ↦ hH.continuous.continuousAt) hq hfin
    (fun x hx ↦ exists_regularBranch hH hq (hint x hx.1 hx.2) hx.2 (hreg x hx.1 hx.2)) hw

/-- The signed count is constant along a preconnected set of regular
parameters if no solution meets the boundary of the compact state set. -/
theorem regularSignedCount_eq_on_preconnected [CompleteSpace P] {S : Set P}
    (hS : IsPreconnected S) (hK : IsCompact K) (hH : ContDiff ℝ 1 H) (hq : Continuous q)
    (hint : ∀ t ∈ S, ∀ x ∈ K, H (t, x) = q t → x ∈ interior K)
    (hreg : ∀ t ∈ S, ∀ x ∈ K, H (t, x) = q t → (fderiv ℝ (fun y ↦ H (t, y)) x).det ≠ 0)
    {s t : P} (hs : s ∈ S) (ht : t ∈ S) :
    regularSignedCount (fun x ↦ H (s, x)) K (q s) =
      regularSignedCount (fun x ↦ H (t, x)) K (q t) := by
  let c (v : S) := regularSignedCount (fun x ↦ H ((v : P), x)) K (q v)
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).mpr fun v ↦
    continuous_subtype_val.continuousAt.tendsto.eventually
      (eventually_regularSignedCount_eq_of_isCompact hK hH hq.continuousAt
        (hint v v.2) (hreg v v.2))
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨s, hs⟩ : S)) (mem_univ (⟨t, ht⟩ : S))

/-- The signed count in a bounded open domain is invariant along a smooth
homotopy whose every slice is regular and whose moving target avoids
the side boundary. -/
theorem regularSignedCount_eq_of_regular_homotopy {U : Set E} {H : ℝ × E → E} {q : ℝ → E}
    (ho : IsOpen U) (hb : IsBounded U) (hH : ContDiff ℝ 1 H) (hq : Continuous q)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ q t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, H (t, x) = q t →
      (fderiv ℝ (fun y ↦ H (t, y)) x).det ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    regularSignedCount (fun x ↦ H (s, x)) U (q s) =
      regularSignedCount (fun x ↦ H (t, x)) U (q t) := by
  have hroot (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ closure U)
      (he : H (v, x) = q v) : x ∈ U := by
    by_contra hn
    exact havoid v hv x (by rw [frontier, ho.interior_eq]; exact ⟨hx, hn⟩) he
  have hcount (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      regularSignedCount (fun x ↦ H (v, x)) U (q v) =
        regularSignedCount (fun x ↦ H (v, x)) (closure U) (q v) := by
    unfold regularSignedCount
    have he : {x ∈ U | H (v, x) = q v} = {x ∈ closure U | H (v, x) = q v} := by
      ext x
      exact ⟨fun hx ↦ ⟨subset_closure hx.1, hx.2⟩, fun hx ↦ ⟨hroot v hv x hx.1 hx.2, hx.2⟩⟩
    rw [he]
  rw [hcount s hs, hcount t ht]
  exact regularSignedCount_eq_on_preconnected isPreconnected_Icc hb.isCompact_closure hH hq
    (fun v hv x hx he ↦ (ho.subset_interior_iff.mpr subset_closure) (hroot v hv x hx he))
    (fun v hv x hx he ↦ hreg v hv x (hroot v hv x hx he) he) hs ht

end BrouwerDegree
