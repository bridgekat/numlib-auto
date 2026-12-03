/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.IsolatingHomotopy
import Numlib.Topology.Degree.Index

/-!
# Local indices from critical-cone positivity

The translated-identity endpoint of the isolating homotopy has a simple zero of local
index one. The natural and normal maps keep their respective isolated zeros along the
homotopy, so their local indices are both one for any Brouwer degree assignment.
-/

open Bornology ConvexAnalysis Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F D : E → E} {K : Set E} {x : E}

private theorem isolatingNeighborhood_and_index_eq_one_of_homotopy
    (d : BrouwerDegree E) {U : Set E} {a : E} (ho : IsOpen U) (hb : IsBounded U) (ha : a ∈ U)
    {H : ℝ × E → E} (hH : ContinuousOn H (Icc 0 1 ×ˢ closure U))
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closure U, H (t, y) = 0 ↔ y = a)
    (h₀ : ∀ y, H (0, y) = y - a) :
    BrouwerDegree.IsIsolatingNeighborhood (fun y ↦ H (1, y)) a U ∧
      d.index (fun y ↦ H (1, y)) a = 1 := by
  have haZero := (hiso 1 (by simp) a (subset_closure ha)).2 rfl
  have haFrontier : a ∉ frontier U := by
    intro hh
    exact hh.2 (ho.interior_eq.symm ▸ ha)
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : E) (hy : y ∈ frontier U) :
      H (t, y) ≠ (fun _ : ℝ ↦ (0 : E)) t := by
    intro hz
    exact haFrontier ((hiso t ht y (frontier_subset_closure hy)).1 hz ▸ hy)
  have hOne : ContinuousOn (fun y ↦ H (1, y)) (closure U) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨by simp, hy⟩
  have hOneIso : BrouwerDegree.IsIsolatingNeighborhood (fun y ↦ H (1, y)) a U := by
    refine ⟨⟨ho, hb, hOne, ?_⟩, ha, fun y hy hz ↦ ?_⟩
    · rintro ⟨y, hy, hz⟩
      exact havoid 1 (by simp) y hy (hz.trans haZero)
    · exact (hiso 1 (by simp) y (subset_closure hy)).1 (hz.trans haZero)
  have hid : BrouwerDegree.Admissible (id : E → E) U a := by
    refine ⟨ho, hb, continuousOn_id, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact haFrontier hy
  have hstart : (fun y ↦ H (0, y)) = fun y ↦ y - a := funext h₀
  have he := d.homotopy_invariance ho hb hH continuousOn_const havoid 0 (by simp) 1 (by simp)
  refine ⟨hOneIso, ?_⟩
  rw [d.index_eq_value hOneIso, haZero]
  calc
    d.value (fun y ↦ H (1, y)) U 0 = d.value (fun y ↦ H (0, y)) U 0 := he.symm
    _ = d.value id U a := by rw [hstart]; exact (d.value_sub_target hid).symm
    _ = 1 := d.normalization ho hb ha

/-- Under strict positivity on the critical cone, both base residuals have isolating balls
and local index one. The local continuity of the field comes from Bouligand differentiability. -/
theorem isIsolatingNeighborhood_and_index_eq_one_of_criticalPos [FiniteDimensional ℝ E]
    (d : BrouwerDegree E) (hK : IsClosed K) (hconv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ v ∈ criticalConeAt K x (-F x), v ≠ 0 → 0 < inner ℝ (D v) v) :
    (∃ r > 0, BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNaturalMap K F) x
      (ball x r) ∧ BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNormalMap K F)
        (x - F x) (ball (x - F x) r)) ∧
    d.index (variationalInequalityNaturalMap K F) x = 1 ∧
      d.index (variationalInequalityNormalMap K F) (x - F x) = 1 := by
  let := FiniteDimensional.complete ℝ E
  let z₀ := x - F x
  let P := bestApprox K
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hPx : x = P z₀ := sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hx)
  have hPLip := lipschitzWith_bestApprox hne hK hconv
  obtain ⟨r, hr, hloc⟩ := exists_pos_ball_unique_isolatingHomotopy_zeros hK hconv hx hF hpos
  obtain ⟨L, S, hS, hLip⟩ := hF.1
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hS
  let R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRr : R < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hRs : R < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hclosure (a : E) : closure (ball a R) ⊆ closedBall a R := closure_ball_subset_closedBall
  have hfs {V : Set (ℝ × E)} {w : ℝ × E → E} (hc : ContinuousOn w V) (hw : MapsTo w V S) :
      ContinuousOn (fun q : ℝ × E ↦ variationalInequalityIsolatingHomotopy F x q.1 (w q)) V := by
    unfold variationalInequalityIsolatingHomotopy
    exact (continuousOn_fst.smul (hLip.continuousOn.comp hc hw)).add
      ((continuousOn_const.sub continuousOn_fst).smul (hc.sub continuousOn_const))
  let Hnat (q : ℝ × E) :=
    variationalInequalityNaturalMap K (variationalInequalityIsolatingHomotopy F x q.1) q.2
  have hHnat : ContinuousOn Hnat (Icc 0 1 ×ˢ closure (ball x R)) := by
    unfold Hnat variationalInequalityNaturalMap
    exact continuousOn_snd.sub (hPLip.continuous.comp_continuousOn (continuousOn_snd.sub
      (hfs continuousOn_snd fun _ hq ↦ hball (closedBall_subset_ball hRs (hclosure x hq.2)))))
  let Hnor (q : ℝ × E) :=
    variationalInequalityNormalMap K (variationalInequalityIsolatingHomotopy F x q.1) q.2
  have hHnor : ContinuousOn Hnor (Icc 0 1 ×ˢ closure (ball z₀ R)) := by
    have hPcont : ContinuousOn (fun q : ℝ × E ↦ P q.2) (Icc 0 1 ×ˢ closure (ball z₀ R)) :=
      (hPLip.continuous.comp continuous_snd).continuousOn
    have hPmap : MapsTo (fun q : ℝ × E ↦ P q.2) (Icc 0 1 ×ˢ closure (ball z₀ R)) S := by
      intro q hq
      have he : dist (P q.2) (P z₀) ≤ dist q.2 z₀ := by
        simpa only [NNReal.coe_one, one_mul] using hPLip.dist_le_mul q.2 z₀
      rw [← hPx] at he
      exact hball (mem_ball.mpr ((he.trans (mem_closedBall.mp (hclosure z₀ hq.2))).trans_lt hRs))
    unfold Hnor variationalInequalityNormalMap
    exact ((hfs hPcont hPmap).add continuousOn_snd).sub hPcont
  have hstart (y : E) : variationalInequalityIsolatingHomotopy F x 0 y = y - z₀ := by
    simp only [variationalInequalityIsolatingHomotopy, zero_smul, sub_zero, one_smul, zero_add, z₀]
  have hfinish (y : E) : variationalInequalityIsolatingHomotopy F x 1 y = F y := by
    simp only [variationalInequalityIsolatingHomotopy, one_smul, sub_self, zero_smul, add_zero]
  have hnat₀ (y : E) : Hnat (0, y) = y - x := by
    change y - P (y - variationalInequalityIsolatingHomotopy F x 0 y) = y - x
    rw [hstart, sub_sub_cancel, ← hPx]
  have hnor₀ (z : E) : Hnor (0, z) = z - z₀ := by
    change variationalInequalityIsolatingHomotopy F x 0 (P z) + z - P z = z - z₀
    rw [hstart]
    abel
  have hnatLoc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closure (ball x R), Hnat (t, y) = 0 ↔ y = x :=
    fun t ht y hy ↦ (hloc t ht).1 y (closedBall_subset_ball hRr (hclosure x hy))
  have hnorLoc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure (ball z₀ R), Hnor (t, z) = 0 ↔ z = z₀ :=
    fun t ht z hz ↦ (hloc t ht).2 z (closedBall_subset_ball hRr (hclosure z₀ hz))
  have hNat := isolatingNeighborhood_and_index_eq_one_of_homotopy d isOpen_ball isBounded_ball
    (mem_ball_self hR) hHnat hnatLoc hnat₀
  have hNor := isolatingNeighborhood_and_index_eq_one_of_homotopy d isOpen_ball isBounded_ball
    (mem_ball_self hR) hHnor hnorLoc hnor₀
  have hNatOne : (fun y ↦ Hnat (1, y)) = variationalInequalityNaturalMap K F := by
    ext y
    simp only [Hnat, variationalInequalityNaturalMap, hfinish]
  have hNorOne : (fun y ↦ Hnor (1, y)) = variationalInequalityNormalMap K F := by
    ext y
    simp only [Hnor, variationalInequalityNormalMap, hfinish]
  rw [hNatOne] at hNat
  rw [hNorOne] at hNor
  exact ⟨⟨R, hR, hNat.1, hNor.1⟩, hNat.2, hNor.2⟩
