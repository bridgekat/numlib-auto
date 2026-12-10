/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangleCellDivergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical macroelement interface fluxes

This module accompanies Chapter 3 of [elman2014finite]. The oriented flux of smooth component
functions on a rectangular incidence.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2
local notation "E[" I "]" => I × Fin 4
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

variable {Ω : Opens V} {I J : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

omit [Fintype I] in
/-- The oriented flux of smooth component functions on a rectangular incidence. -/
def stokesRectangleSideFlux (f : Fin 2 → V → ℝ) (e : E[I]) : ℝ :=
  poissonRectangleSideNormalSign e.2 *
    ∫ x, f (normalCoord e.2) x ∂poissonRectangleSideMeasure M e

omit [Fintype I] in
/-- The matching incidence of a physical side has the opposite flux. -/
theorem stokesRectangleSideFlux_partner (f : Fin 2 → V → ℝ) (e : E[I])
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    stokesRectangleSideFlux M f (poissonRectanglePartner M R e he) =
      -stokesRectangleSideFlux M f e := by
  let q := poissonRectanglePartner M R e he
  have hidx : q.2 = e.2 + 2 := poissonRectangle_partner_side_eq_opposite M R e he
  have hn (i : Fin 4) : normalCoord (i + 2) = normalCoord i := by decide +revert
  have hs (i : Fin 4) : poissonRectangleSideNormalSign (i + 2) =
      -poissonRectangleSideNormalSign i := by
    fin_cases i <;> norm_num [poissonRectangleSideNormalSign]
  have hmes : poissonRectangleSideMeasure M q = poissonRectangleSideMeasure M e := by
    have h := (poissonRectanglePartner_endpoints M R e he).1
    change poissonRectangleSideEndpoints M q = poissonRectangleSideEndpoints M e at h
    change edgeMeasure (poissonRectangleSideEndpoints M q).1 (poissonRectangleSideEndpoints M q).2 =
      edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
    rw [h]
  change poissonRectangleSideNormalSign q.2 *
    (∫ x, f (normalCoord q.2) x ∂poissonRectangleSideMeasure M q) = _
  rw [hmes, hidx, hn, hs, neg_mul]
  rfl

variable {M R}

/-- The oriented fine side incidences from a macroelement to a different
macroelement. Exterior sides and internal sides of the macroelement are omitted. -/
def stokesRectangleMacroelementInterfaceSides
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) : Finset E[I] := by
  classical
  exact ((stokesRectangleMacroelementCells A j).product Finset.univ).filter fun e =>
    ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      A.owner (poissonRectanglePartner M R e he).1 ≠ j

/-- The outward fine-side incidences of a macroelement, including any
physical exterior sides of the domain. -/
def stokesRectangleMacroelementBoundarySides
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) : Finset E[I] := by
  classical
  exact ((stokesRectangleMacroelementCells A j).product Finset.univ).filter fun e =>
    poissonRectangleIsBoundarySide M R e ∨
      ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        A.owner (poissonRectanglePartner M R e he).1 ≠ j

private theorem stokesRectangleMacroelement_sum_cellFlux_eq_boundaryFlux
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) (f : Fin 2 → V → ℝ) :
    (∑ i ∈ stokesRectangleMacroelementCells A j, ∑ a : Fin 4, stokesRectangleSideFlux M f (i, a)) =
      ∑ e ∈ stokesRectangleMacroelementBoundarySides A j, stokesRectangleSideFlux M f e := by
  classical
  let all := (stokesRectangleMacroelementCells A j).product (Finset.univ : Finset (Fin 4))
  let isBoundary (e : E[I]) := poissonRectangleIsBoundarySide M R e ∨
    ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      A.owner (poissonRectanglePartner M R e he).1 ≠ j
  let remaining := all.filter fun e => ¬ isBoundary e
  let opposite (e : E[I]) := if he : ¬ poissonRectangleIsBoundarySide M R e then
    poissonRectanglePartner M R e he else e
  have hnb (e : E[I]) (he : e ∈ remaining) : ¬ poissonRectangleIsBoundarySide M R e :=
    fun hb => (Finset.mem_filter.mp he).2 (Or.inl hb)
  have hmem (e : E[I]) (he : e ∈ remaining) : opposite e ∈ remaining := by
    have he' := Finset.mem_filter.mp he
    have hj : A.owner e.1 = j :=
      (Finset.mem_filter.mp (Finset.mem_product.mp he'.1).1).2
    let q := poissonRectanglePartner M R e (hnb e he)
    have hq : ¬ poissonRectangleIsBoundarySide M R q :=
      poissonRectanglePartner_not_boundary M R e (hnb e he)
    have hj' : A.owner q.1 = j := by
      by_contra hn
      exact he'.2 (Or.inr ⟨hnb e he, hn⟩)
    rw [show opposite e = q from dite_eq_left (hnb e he)]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, Finset.mem_univ _⟩, ?_⟩
    rintro (hb | ⟨hq', hc⟩)
    · exact hq hb
    · have hh : poissonRectanglePartner M R q hq' = e :=
        poissonRectanglePartner_partner M R e (hnb e he)
      exact hc ((congrArg (fun g : E[I] => A.owner g.1) hh).trans hj)
  have hzero : (∑ e ∈ remaining, stokesRectangleSideFlux M f e) = 0 := by
    refine Finset.sum_involution (fun e _ => opposite e) ?_ ?_ hmem ?_
    · intro e he
      rw [show opposite e = poissonRectanglePartner M R e (hnb e he) from dite_eq_left (hnb e he),
        stokesRectangleSideFlux_partner M R f e (hnb e he), add_neg_cancel]
    · intro e he _ hn
      have heq : poissonRectanglePartner M R e (hnb e he) = e := by
        simpa only [opposite, dite_eq_left (hnb e he)] using hn
      exact (poissonRectanglePartner_endpoints M R e (hnb e he)).2 (congrArg Prod.fst heq)
    · intro e he
      have hq := poissonRectanglePartner_not_boundary M R e (hnb e he)
      simpa only [opposite, dite_eq_left (hnb e he), dite_eq_left hq] using
        (poissonRectanglePartner_partner M R e (hnb e he))
  have hs := Finset.sum_filter_add_sum_filter_not all isBoundary (stokesRectangleSideFlux M f)
  change (∑ e ∈ stokesRectangleMacroelementBoundarySides A j, stokesRectangleSideFlux M f e) +
    (∑ e ∈ remaining, stokesRectangleSideFlux M f e) = _ at hs
  rw [hzero, add_zero] at hs
  rw [← Finset.sum_product]
  exact hs.symm

private theorem stokesRectangleMacroelement_sum_cellFlux_eq_interfaceFlux
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) (f : Fin 2 → V → ℝ)
    (hb : ∀ e, poissonRectangleIsBoundarySide M R e → stokesRectangleSideFlux M f e = 0) :
    (∑ i ∈ stokesRectangleMacroelementCells A j, ∑ a : Fin 4, stokesRectangleSideFlux M f (i, a)) =
      ∑ e ∈ stokesRectangleMacroelementInterfaceSides A j, stokesRectangleSideFlux M f e := by
  classical
  rw [stokesRectangleMacroelement_sum_cellFlux_eq_boundaryFlux A j f]
  symm
  apply Finset.sum_subset
  · intro e he
    obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hmem, Or.inr hcross⟩
  · intro e he hn
    obtain ⟨hmem, hb' | hc⟩ := Finset.mem_filter.mp he
    · exact hb e hb'
    · exact False.elim (hn (Finset.mem_filter.mpr ⟨hmem, hc⟩))

/-- A smooth velocity with zero exterior flux has macroelement divergence
equal to its total flux to the neighboring macroelements. -/
theorem stokesRectangleMacroelement_integral_divergence_eq_interfaceFlux
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J)
    (u : StokesVelocity Ω) (f : Fin 2 → V → ℝ) (hf : ∀ k, ContDiff ℝ 1 (f k))
    (hu : ∀ i k, fn (u k) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] f k)
    (hb : ∀ e, poissonRectangleIsBoundarySide M R e → stokesRectangleSideFlux M f e = 0) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) =
      ∑ e ∈ stokesRectangleMacroelementInterfaceSides A j, stokesRectangleSideFlux M f e := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (stokesRectangleMacroelement_sum_cellFlux_eq_interfaceFlux A j f hb)
  exact stokesRectangle_integral_divergence_eq_side_flux M i u f hf (hu i)

omit [Fintype I] in
/-- The signed flux of the fitted nodal velocity depends only on its
normal component at the two physical endpoints of the side. -/
theorem stokesRectangleSideFlux_glued [Finite I] (R : PoissonRectangleSideRefinement M)
    (v : Fin 2 → V → ℝ) (e : E[I]) :
    stokesRectangleSideFlux M (fun k => M.glued (v k)) e =
      let P := (poissonRectangleSideEndpoints M e).1
      let Q := (poissonRectangleSideEndpoints M e).2
      let k := normalCoord e.2
      poissonRectangleSideNormalSign e.2 * (‖Q - P‖ * ((v k P + v k Q) / 2)) := by
  let g := v (normalCoord e.2)
  have ht := poissonRectangleSideTrace_of_representative M R e (M.q1Interp g)
    (M.continuousOn_glued g) (M.fn_q1Interp g)
  unfold stokesRectangleSideFlux
  exact congrArg (poissonRectangleSideNormalSign e.2 * ·)
    ((integral_congr_ae ht).symm.trans (poissonRectangle_q1Interp_side_integral M R g e))

/-- The integrated divergence of a fitted nodal velocity equals the
outward flux over all physical sides of the macroelement. -/
theorem stokesRectangleMacroelement_Q1_integral_divergence_eq_boundaryFlux
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J)
    (v : Fin 2 → V → ℝ) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V),
        stokesDivergence Ω (WithLp.toLp 2 fun k => M.q1Interp (v k)) x) =
      ∑ e ∈ stokesRectangleMacroelementBoundarySides A j,
        stokesRectangleSideFlux M (fun k => M.glued (v k)) e := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (stokesRectangleMacroelement_sum_cellFlux_eq_boundaryFlux A j _)
  rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R]
  exact Finset.sum_congr rfl fun a _ => (stokesRectangleSideFlux_glued R v (i, a)).symm

/-- The macroelement divergence of a fitted nodal velocity equals
the interface flux assembled from its physical endpoint data. -/
theorem stokesRectangleMacroelement_Q1_integral_divergence_eq_interfaceFlux
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J)
    (v : Fin 2 → V → ℝ)
    (hb : ∀ e, poissonRectangleIsBoundarySide M R e →
      v (normalCoord e.2) (poissonRectangleSideEndpoints M e).1 = 0 ∧
      v (normalCoord e.2) (poissonRectangleSideEndpoints M e).2 = 0) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V),
        stokesDivergence Ω (WithLp.toLp 2 fun k => M.q1Interp (v k)) x) =
      ∑ e ∈ stokesRectangleMacroelementInterfaceSides A j,
        stokesRectangleSideFlux M (fun k => M.glued (v k)) e := by
  have hz (e : E[I]) (he : poissonRectangleIsBoundarySide M R e) :
      stokesRectangleSideFlux M (fun k => M.glued (v k)) e = 0 := by
    obtain ⟨h₁,h₂⟩ := hb e he
    rw [stokesRectangleSideFlux_glued R]
    simp only [h₁, h₂, zero_add, zero_div, mul_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (stokesRectangleMacroelement_sum_cellFlux_eq_interfaceFlux A j _ hz)
  rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R]
  exact Finset.sum_congr rfl fun a _ => (stokesRectangleSideFlux_glued R v (i, a)).symm

/-- Fine side incidences oriented from one macroelement to the other. -/
def stokesRectangleMacroelementPairSides
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j k : J) : Finset E[I] := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      A.owner e.1 = j ∧ A.owner (poissonRectanglePartner M R e he).1 = k

open Classical in
/-- Flux across the macroelement boundary is the sum over neighboring
macroelements of the fluxes across their common fine sides. -/
theorem stokesRectangleMacroelement_sum_interfaceFlux_eq_sum_pairFlux [Fintype J]
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j : J) (d : E[I] → ℝ) :
    (∑ e ∈ stokesRectangleMacroelementInterfaceSides A j, d e) =
      ∑ k ∈ Finset.univ.erase j, ∑ e ∈ stokesRectangleMacroelementPairSides A j k, d e := by
  classical
  let S := stokesRectangleMacroelementInterfaceSides A j
  let next (e : E[I]) := if h : ¬ poissonRectangleIsBoundarySide M R e then
    A.owner (poissonRectanglePartner M R e h).1 else j
  have hmaps (e : E[I]) (he : e ∈ S) : next e ∈ Finset.univ.erase j := by
    obtain ⟨h, hne⟩ := (Finset.mem_filter.mp he).2
    have hn : next e = A.owner (poissonRectanglePartner M R e h).1 := dite_eq_left h
    rw [hn]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  refine (Finset.sum_fiberwise_of_maps_to hmaps d).symm.trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have hS : S.filter (fun e => next e = k) = stokesRectangleMacroelementPairSides A j k := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hk'⟩ := Finset.mem_filter.mp he
      obtain ⟨hm, h, hne⟩ := Finset.mem_filter.mp he
      have hj := (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).2
      change next e = k at hk'
      rw [show next e = _ from dite_eq_left h] at hk'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hj, hk'⟩
    · intro he
      obtain ⟨_, h, hj, hk'⟩ := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Finset.mem_univ _⟩, h,
          hk'.trans_ne (Finset.mem_erase.mp hk).1⟩
      · exact (show next e = _ from dite_eq_left h).trans hk'
  rw [hS]

/-- Reversing the two macroelements reverses their common flux. -/
theorem stokesRectangleMacroelement_pairFlux_swap
    (A : StokesRectangleMacroelementPartition (J := J) M R) (j k : J)
    (f : Fin 2 → V → ℝ) :
    (∑ e ∈ stokesRectangleMacroelementPairSides A j k, stokesRectangleSideFlux M f e) =
      -(∑ e ∈ stokesRectangleMacroelementPairSides A k j, stokesRectangleSideFlux M f e) := by
  classical
  let S := stokesRectangleMacroelementPairSides A j k
  let T := stokesRectangleMacroelementPairSides A k j
  let opp (e : E[I]) := if h : ¬ poissonRectangleIsBoundarySide M R e then
    poissonRectanglePartner M R e h else e
  have swap {a b : J} {e : E[I]} (he : e ∈ stokesRectangleMacroelementPairSides A a b) :
      opp e ∈ stokesRectangleMacroelementPairSides A b a := by
    obtain ⟨_, h, ha, hb⟩ := Finset.mem_filter.mp he
    have hq := poissonRectanglePartner_not_boundary M R e h
    rw [show opp e = _ from dite_eq_left h]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hq, hb, ?_⟩
    rwa [poissonRectanglePartner_partner M R e h]
  have opp_opp {a b : J} {e : E[I]} (he : e ∈ stokesRectangleMacroelementPairSides A a b) :
      opp (opp e) = e := by
    obtain ⟨_, h, _, _⟩ := Finset.mem_filter.mp he
    have hq := poissonRectanglePartner_not_boundary M R e h
    simp only [opp, dite_eq_left h, dite_eq_left hq, poissonRectanglePartner_partner M R e h]
  rw [← Finset.sum_neg_distrib]
  change (∑ e ∈ S, stokesRectangleSideFlux M f e) = ∑ e ∈ T, -stokesRectangleSideFlux M f e
  refine Finset.sum_bij' (fun e _ => opp e) (fun e _ => opp e) (fun _ h => swap h)
    (fun _ h => swap h) (fun _ h => opp_opp h) (fun _ h => opp_opp h) ?_
  intro e he
  obtain ⟨_, h, _, _⟩ := Finset.mem_filter.mp he
  rw [show opp e = _ from dite_eq_left h, stokesRectangleSideFlux_partner M R f e h, neg_neg]


end
end ElmanSilvesterWathen.Chapter03
