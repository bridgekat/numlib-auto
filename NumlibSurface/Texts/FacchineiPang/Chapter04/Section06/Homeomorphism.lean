/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LowerBound
import Numlib.Analysis.Calculus.PiecewiseAffine.Homeomorphism
import Numlib.Topology.Degree.IndexApproximation
import Numlib.Topology.Degree.Translation
import Numlib.Topology.LocalHomeomorphism
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section06.PiecewiseSmooth

/-!
# Lower estimates and index transfer for piecewise smooth equations

The implications in Theorem 4.6.5 of [facchinei2003finite] use local inverse
Lipschitz bounds and the equality of the index of a map with the index of
its nonsingular Bouligand model.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- In **Theorem 4.6.5** of [facchinei2003finite], a locally Lipschitz inverse implies
that the Bouligand derivative is injective and that each limiting Jacobian is nonsingular. -/
theorem theorem_4_6_5_a_injective_and_nonsingular
    {G : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U)
    (hInv : IsLocallyLipschitzHomeomorphAtOn U G a) :
    Function.Injective (bouligandDerivative G a) ∧
      ∀ A ∈ definition_4_6_2 U G a, IsUnit A := by
  obtain ⟨W, _, hW, haW, _, K, hLip, hAnti⟩ := hInv
  have hB := (lemma_4_6_1 hG hU ha).1 a ha
  refine ⟨(hB.antilipschitzWith (hW.mem_nhds haW) hAnti).injective, fun A hA ↦ ?_⟩
  have hinj : Function.Injective A :=
    (limitingJacobianWithin_antilipschitzWith hW haW hLip hAnti hA).injective
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, A.toLinearMap.injective_iff_surjective.mp hinj⟩

/-- Parts (c) and (d) of **Theorem 4.6.5** of [facchinei2003finite] are equivalent.
A bijective Bouligand model is a globally Lipschitz homeomorphism. -/
theorem theorem_4_6_5_c_iff_d
    {G : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U) :
    IsGloballyLipschitzHomeomorphism (bouligandDerivative G a) ↔
      Function.Bijective (bouligandDerivative G a) :=
  (lemma_4_6_1 hG hU ha).2.1.isGloballyLipschitzHomeomorphism_iff_bijective

/-- Parts (d) and (e) of **Theorem 4.6.5** of [facchinei2003finite] are equivalent
given openness of the image of the injective Bouligand model. -/
theorem theorem_4_6_5_d_iff_e_of_open_image
    {G : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U)
    (hOpen : Function.Injective (bouligandDerivative G a) →
      IsOpen (range (bouligandDerivative G a))) :
    Function.Bijective (bouligandDerivative G a) ↔
      Function.Injective (bouligandDerivative G a) := by
  refine ⟨fun h ↦ h.1, fun hinj ↦ ?_⟩
  let D := bouligandDerivative G a
  have hProper := (lemma_4_6_1 hG hU ha).2.1.isProperMap_of_injective hinj
  have hClosed : IsClosed (range D) := by
    simpa only [image_univ] using hProper.isClosedMap univ isClosed_univ
  have hRange : range D = univ := IsClopen.eq_univ
    ⟨hClosed, hOpen hinj⟩ ⟨D 0, mem_range_self 0⟩
  exact ⟨hinj, range_eq_univ.mp hRange⟩

private theorem index_translate_model {D : E → E} {V : Set E} {a c : E}
    (d : BrouwerDegree E) (hDc : Continuous D) (hD0 : D 0 = 0)
    (hDn : ∀ y, D y = 0 → y = 0)
    (hiso : BrouwerDegree.IsIsolatingNeighborhood (fun y ↦ c + D (y - a)) a V) :
    d.index (fun y ↦ c + D (y - a)) a = d.index D 0 := by
  let g (y : E) := c + D (y - a)
  let W := (fun y : E ↦ y + a) ⁻¹' V
  have hga : g a = c := by simp [g, hD0]
  have hshift (y : E) : g (y + a) = c + D y := by simp [g]
  have hsub : (fun y ↦ g (y + a) - g a) = D := by
    funext y
    rw [hshift, hga]
    abel
  have hAdm := hiso.1.translate_domain a
  have hDadm : BrouwerDegree.Admissible D W (D 0) := by
    refine ⟨hAdm.1, hAdm.2.1, hDc.continuousOn, ?_⟩
    rintro ⟨y, hy, hy0⟩
    have hgy : g (y + a) = g a := by rw [hshift, hga, hy0, hD0, add_zero]
    exact hAdm.2.2.2 ⟨y, hy, hgy⟩
  have hIsoD : BrouwerDegree.IsIsolatingNeighborhood D 0 W := by
    refine ⟨hDadm, ?_, fun y _ hy ↦ hDn y (hy.trans hD0)⟩
    simpa only [W, mem_preimage, zero_add] using hiso.2.1
  calc
    d.index g a = d.value g V (g a) := d.index_eq_value hiso
    _ = d.value (fun y ↦ g (y + a)) W (g a) := (d.value_translate_domain hiso.1 a).symm
    _ = d.value D W 0 := by rw [d.value_sub_target hAdm, hsub]
    _ = d.index D 0 := by rw [d.index_eq_value hIsoD, hD0]

/-- The index transfer in **Theorem 4.6.5** of [facchinei2003finite]. If all
limiting Jacobians are nonsingular, the map has the same local index as its
Bouligand derivative. -/
theorem theorem_4_6_5_index_eq (d : BrouwerDegree E)
    {G : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U)
    (hUnit : ∀ A ∈ definition_4_6_2 U G a, IsUnit A) :
    d.index G a = d.index (bouligandDerivative G a) 0 := by
  let D := bouligandDerivative G a
  obtain ⟨V, _, hV, haV, hEff⟩ := hG.exists_effective_selection hU ha
  have hDeriv (i : locallyEffectivePieces G P U a) :
      HasFDerivAt (P i) (fderiv ℝ (P i) a) a :=
    ((hG.2 i a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  obtain ⟨hB, hSel⟩ := hEff.hasBouligandDerivativeAt hV haV hDeriv
  have hD0 : D 0 = 0 := by
    obtain ⟨i, _, hi⟩ := hSel (0 : E)
    exact hi.trans (map_zero _)
  have hDn (z : E) (hz : D z = 0) : z = 0 := by
    obtain ⟨i, _, hi⟩ := hSel z
    have hA : fderiv ℝ (P i) a ∈ definition_4_6_2 U G a := by
      change fderiv ℝ (P i) a ∈ limitingJacobianWithin G U a
      rw [hG.limitingJacobianWithin_eq hU ha]
      exact mem_image_of_mem _ i.2
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp (hUnit _ hA)).1
    exact hinj ((hi.symm.trans hz).trans (map_zero _).symm)
  obtain ⟨c, hc, hlower⟩ := hB.exists_lower_growth hDn
  obtain ⟨K, W, hW, hK⟩ := hB.1
  have hDc : Continuous D := (hB.lipschitzWith hW hK).continuous
  let g (y : E) := G a + D (y - a)
  have hgc : Continuous g := continuous_const.add (hDc.comp (continuous_id.sub continuous_const))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  have hclosure : closure (ball a (r / 2)) ⊆ U :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrU)
  have hzero : g a = G a := by simp [g, hD0]
  have hlarge : ∀ᶠ y in 𝓝 a, c * ‖y - a‖ ≤ ‖g y - g a‖ := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [hzero, show g y - G a = D (y - a) by dsimp [g]; abel]
    exact hlower _
  have hsmall : (fun y ↦ G y - g y) =o[𝓝 a] (fun y ↦ y - a) := by
    have he : (fun y ↦ G y - g y) = (fun y ↦ G y - G a - D (y - a)) := by
      funext y
      dsimp [g]
      abel
    rw [he]
    exact hB.isLittleO_error
  obtain ⟨_, ⟨T, _, hT⟩, hind⟩ := d.index_eq_of_firstOrderApproximation
    isOpen_ball (mem_ball_self (half_pos hr)) (hG.1.1.mono hclosure) hgc.continuousOn
      hsmall hc hlarge
  exact hind.trans (index_translate_model d hDc hD0 hDn hT)

end FacchineiPang.Chapter04
