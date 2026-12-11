/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.Index
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section01.Sensitivity

/-!
# The index and local solvability of a variational inequality

Section 5.1 of [facchinei2003finite] uses the degree of natural and normal residuals to
show local solvability. The statements take a Brouwer degree assignment as in Definition
2.1.1. Strict critical-cone positivity gives both local indices equal to one.
-/

open Bornology ConvexAnalysis Filter Metric Set
open scoped ENNReal Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The distance to the natural-map boundary image in the max norm. It is infinite
when the boundary image is empty. -/
noncomputable def naturalMapMaxNormBoundaryClearance (K N : Set E) (F : E → E) : ℝ≥0∞ :=
  infEDist (0 : Fin n → ℝ)
    ((fun z ↦ WithLp.ofLp (variationalInequalityNaturalMap K F z)) '' frontier N)

/-- **Proposition 5.1.3** of [facchinei2003finite]. A nonzero natural-map index gives a
solution in the localization when the Euclidean field error is strictly smaller than
the max-norm clearance of the boundary image. The localization is bounded so that its
degree is defined. The Euclidean residual change is bounded by the Euclidean field
change, and the max-norm clearance bounds each Euclidean boundary residual from below. -/
theorem proposition_5_1_3 (d : BrouwerDegree E) {K Ω N : Set E} {F G : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hN : IsOpen N) (hb : IsBounded N) (hxN : x ∈ N) (hloc : equation_5_1_1 K Ω N F x)
    (hind : d.index (variationalInequalityNaturalMap K F) x ≠ 0)
    (hclose : ∀ z ∈ closure N,
      ENNReal.ofReal ‖G z - F z‖ < naturalMapMaxNormBoundaryClearance K N F) :
    ∃ y ∈ N, IsVariationalInequalitySolution G 0 0 K y := by
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hiff (y : E) :=
    isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv (F := F) (x := y)
  have hx₀ : variationalInequalityNaturalMap K F x = 0 := (hiff x).mp hx
  have hsolo (y : E) (hy : y ∈ closure N) (hy₀ : variationalInequalityNaturalMap K F y = 0) :
      y = x := by
    have hmem : y ∈ {z | IsVariationalInequalitySolution F 0 0 K z} ∩ closure N :=
      ⟨(hiff y).mpr hy₀, hy⟩
    rw [hloc.2] at hmem
    exact mem_singleton_iff.mp hmem
  have hiso : BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNaturalMap K F) x N := by
    refine ⟨⟨hN, hb,
      continuousOn_variationalInequalityNaturalMap hne hK hconv (hF.mono hloc.1), ?_⟩,
      hxN, fun y hy he ↦ hsolo y (subset_closure hy) (he.trans hx₀)⟩
    rintro ⟨y, hy, hy₀⟩
    exact hy.2 (hN.interior_eq.symm ▸ (hsolo y hy.1 (hy₀.trans hx₀)).symm ▸ hxN)
  refine exists_variationalInequalitySolution_of_naturalMap_boundary_close hne hK hconv d hx hiso
    hind (hG.mono hloc.1) fun z hz ↦ ?_
  have hLp := PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)
  have hdist : edist (0 : Fin n → ℝ) (WithLp.ofLp (variationalInequalityNaturalMap K F z)) ≤
      edist (variationalInequalityNaturalMap K F z) 0 := by
    rw [edist_comm (variationalInequalityNaturalMap K F z) 0]
    simpa only [ENNReal.coe_one, one_mul, WithLp.ofLp_zero] using
      hLp.edist_le_mul (0 : E) (variationalInequalityNaturalMap K F z)
  rw [← edist_lt_ofReal, ← edist_dist, edist_dist (G z), dist_eq_norm]
  have hmem := mem_image_of_mem (fun v ↦ WithLp.ofLp (variationalInequalityNaturalMap K F v)) hz
  exact (hclose z hz.1).trans_le ((infEDist_le_edist_of_mem hmem).trans hdist)

/-- **Proposition 5.1.4** of [facchinei2003finite]. With nonzero normal-map index,
sufficiently small perturbations on $K\cap\overline N$ give a solution in $N$. The
perturbation neighborhood is centered at $F$, as in the proof on printed page 423. -/
theorem proposition_5_1_4 (d : BrouwerDegree E) {K Ω N : Set E} {F : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hKΩ : K ⊆ Ω)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hN : IsOpen N) (hxN : x ∈ N)
    (hind : d.index (variationalInequalityNormalMap K F) (x - F x) ≠ 0) :
    ∃ ε > 0, ∀ G : E → E, ContinuousOn G Ω →
      (∀ y ∈ K ∩ closure N, ‖G y - F y‖ < ε) →
        ∃ y ∈ N, IsVariationalInequalitySolution G 0 0 K y := by
  obtain ⟨ε, hε, hsol⟩ :=
    exists_pos_forall_exists_variationalInequalitySolution_of_normalMap_index_ne_zero
      d hK hconv hx (hN.mem_nhds hxN) hind
  exact ⟨ε, hε, fun G hG hclose ↦ hsol G (hG.mono (inter_subset_left.trans hKΩ))
    (fun y hy ↦ hclose y ⟨hy.1, subset_closure hy.2⟩)⟩

/-- **Proposition 5.1.6** of [facchinei2003finite]. Strict positivity of the Bouligand
derivative on nonzero critical directions gives the natural and normal residuals
isolating neighborhoods and local indices equal to one. -/
theorem proposition_5_1_6 (d : BrouwerDegree E) {K : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x) (hpos : equation_5_1_4 K F D x) :
    (∃ r > 0, BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNaturalMap K F) x
      (ball x r) ∧ BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNormalMap K F)
        (x - F x) (ball (x - F x) r)) ∧
    d.index (variationalInequalityNaturalMap K F) x = 1 ∧
      d.index (variationalInequalityNormalMap K F) (x - F x) = 1 :=
  isIsolatingNeighborhood_and_index_eq_one_of_criticalPos d hK hconv hx hF hpos

/-- **Equation (5.1.5)** of [facchinei2003finite]. The supremum of distances from the base
solution over the perturbed solutions in the localization is at most $c\gamma$. -/
noncomputable def equation_5_1_5 (K N : Set E) (G : E → E) (x : E) (c γ : ℝ) : Prop :=
  sSup ((fun y ↦ ‖y - x‖) '' ({y | IsVariationalInequalitySolution G 0 0 K y} ∩ closure N)) ≤ c * γ

/-- **Corollary 5.1.8** of [facchinei2003finite]. Small continuous field perturbations
have solutions in the bounded localization. The displacement of every perturbed solution
in its closure is bounded by a constant times the supremum of the field error over the
localized feasible set. -/
theorem corollary_5_1_8 (d : BrouwerDegree E) {K Ω N : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hKΩ : K ⊆ Ω) (hFc : ContinuousOn F Ω)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : equation_5_1_4 K F D x) (hN : IsOpen N) (hxN : x ∈ N) (hb : IsBounded N)
    (hloc : equation_5_1_1 K Ω N F x) :
    ∃ c > 0, ∃ ε > 0, ∀ G : E → E, ContinuousOn G Ω →
      let γ := sSup ((fun y ↦ ‖G y - F y‖) '' (K ∩ closure N))
      γ < ε →
        (∃ y ∈ N, IsVariationalInequalitySolution G 0 0 K y) ∧
        equation_5_1_5 K N G x c γ := by
  have hidx := (proposition_5_1_6 d hK hconv hx hF hpos).2.2
  obtain ⟨ε, hε, hsol⟩ := proposition_5_1_4 d hK hconv hKΩ hx hN hxN (by simp [hidx])
  obtain ⟨c, hc, hbound⟩ := corollary_5_1_8_error_bound hK hFc hx hF hpos hb hloc
  refine ⟨c, hc, ε, hε, fun G hG hγ ↦ ?_⟩
  let S := K ∩ closure N
  have hS : IsCompact S := hb.isCompact_closure.inter_left hK
  have hC : ContinuousOn (fun y ↦ ‖G y - F y‖) S := ((hG.sub hFc).mono
    (inter_subset_left.trans hKΩ)).norm
  have hB := (hS.image_of_continuousOn hC).bddAbove
  have hle (y : E) (hy : y ∈ S) : ‖G y - F y‖ ≤ sSup ((fun y ↦ ‖G y - F y‖) '' S) :=
    le_csSup hB (mem_image_of_mem _ hy)
  have hsolG := hsol G hG (fun y hy ↦ (hle y hy).trans_lt hγ)
  obtain ⟨z, hz, hzVI⟩ := hsolG
  refine ⟨⟨z, hz, hzVI⟩, csSup_le ⟨‖z - x‖, ?_⟩ ?_⟩
  · exact mem_image_of_mem (fun y ↦ ‖y - x‖) ⟨hzVI, subset_closure hz⟩
  · rintro _ ⟨y, ⟨hyVI, hy⟩, rfl⟩
    exact hbound G _ hle y hy hyVI


/-- Corollary 5.1.8 of [facchinei2003finite] applied to the constant shift $F+q$.
The field error equals $‖q‖$ at each point of the localized feasible set. -/
theorem corollary_5_1_8_constant_shift (d : BrouwerDegree E)
    {K Ω N : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hKΩ : K ⊆ Ω) (hFc : ContinuousOn F Ω)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : equation_5_1_4 K F D x) (hN : IsOpen N) (hxN : x ∈ N) (hb : IsBounded N)
    (hloc : equation_5_1_1 K Ω N F x) :
    ∃ c > 0, ∃ ε > 0, ∀ q : E, ‖q‖ < ε →
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w ↦ q + F w) 0 0 K y) ∧
      equation_5_1_5 K N (fun w ↦ q + F w) x c ‖q‖ := by
  obtain ⟨c, hc, ε, hε, h⟩ := corollary_5_1_8 d hK hconv hKΩ hFc hx hF hpos hN hxN hb hloc
  have hne : (K ∩ closure N).Nonempty :=
    ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1, subset_closure hxN⟩
  refine ⟨c, hc, ε, hε, fun q hq ↦ ?_⟩
  have hh := h (fun w ↦ q + F w) (continuousOn_const.add hFc)
  simp only [add_sub_cancel_right, hne.image_const, csSup_singleton] at hh
  exact hh hq

end FacchineiPang.Chapter05
