/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.AffineRecession
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation
import Numlib.Topology.Degree.BoundedPerturbation

/-!
# Existence for affine complementarity from degree

The natural and normal maps of an $R_0$ pair have linear norm lower bounds.
A constant field shift perturbs either residual by a uniformly bounded amount,
so a nonzero index implies solvability for every shift.
-/

open Bornology ConvexAnalysis Metric Set
open scoped Topology

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (d : BrouwerDegree E) (C : PointedCone ℝ E) (hcl : IsClosed (C : Set E))
  {A : E →ₗ[ℝ] E}

include hcl in
/-- A nonzero natural or normal index of a conic $R_0$ pair guarantees a nonempty
bounded complementarity solution set for every affine shift. -/
theorem exists_bounded_cp_solutions_of_index_ne_zero (hR : IsRZero (C : Set E) A)
    (hi : d.index (variationalInequalityNaturalMap (C : Set E) A) 0 ≠ 0 ∨
      d.index (variationalInequalityNormalMap (C : Set E) A) 0 ≠ 0) (q : E) :
    {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x}.Nonempty ∧
      IsBounded {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x} := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hK : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  have hvi {x : E} : IsVariationalInequalitySolution (fun y => q + A y) 0 0 (C : Set E) x ↔
      Complementarity.IsSolution (C : Set E) (fun y => q + A y) x :=
    Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone C) C.zero_mem
  have hcont := A.continuous_of_finiteDimensional
  have hncont {F : E → E} (hf : Continuous F) :
      Continuous (variationalInequalityNaturalMap (C : Set E) F) :=
    continuousOn_univ.mp (continuousOn_variationalInequalityNaturalMap hne hcl hK hf.continuousOn)
  have hmcont {F : E → E} (hf : Continuous F) :
      Continuous (variationalInequalityNormalMap (C : Set E) F) :=
    continuousOn_univ.mp (continuousOn_variationalInequalityNormalMap hne hcl hK
      hf.continuousOn (mapsTo_univ _ _))
  have hFq : Continuous (fun y => q + A y) := continuous_const.add hcont
  have hb := isBounded_solutions_of_isRZero (q := q) hK hcl hR
  refine ⟨?_, hb.subset fun _ hx => hvi.mpr hx⟩
  rcases hi with hn | hm
  · obtain ⟨c, hc, hlower⟩ := exists_pos_naturalMap_lower_bound_of_isRZero C hcl hR
    have hz : variationalInequalityNaturalMap (C : Set E) A 0 = 0 :=
      (naturalMap_eq_zero_iff_mem_kernel C hcl).mpr (show (0 : E) ∈ kernel (C : Set E) A by
        rw [show kernel (C : Set E) A = {0} from hR]; exact mem_singleton (0 : E))
    obtain ⟨x, hx⟩ := d.exists_zero_of_index_ne_zero_of_bounded_dist (hncont hcont) (hncont hFq)
      hz hc hlower (fun x => by simpa only [dist_eq_norm] using
        norm_naturalMap_add_const_sub_le (q := q) (F := A) (x := x) hK hcl hne) hn
    exact ⟨x, hvi.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr hx)⟩
  · obtain ⟨c, hc, hlower⟩ := exists_pos_normalMap_lower_bound_of_isRZero C hcl hR
    have hz := (normalMap_eq_zero_iff_of_isRZero (x := (0 : E)) C hcl hR).mpr rfl
    obtain ⟨z, hz⟩ := d.exists_zero_of_index_ne_zero_of_bounded_dist (hmcont hcont) (hmcont hFq)
      hz hc hlower (fun z => by
        rw [variationalInequalityNormalMap_add_const, dist_eq_norm, add_sub_cancel_right]) hm
    exact ⟨bestApprox (C : Set E) z,
      hvi.mp ((variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hz).1⟩

include hcl in
/-- A copositive conic $R_0$ pair has both indices equal to one. The homotopy to
the identity field has no nonzero complementary point. -/
theorem natural_and_normal_index_eq_one_of_isCopositiveOn (hR : IsRZero (C : Set E) A)
    (hcop : A.IsCopositiveOn (C : Set E)) :
    d.index (variationalInequalityNaturalMap (C : Set E) A) 0 = 1 ∧
      d.index (variationalInequalityNormalMap (C : Set E) A) 0 = 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let F (t : ℝ) (y : E) := t • A y + (1 - t) • y
  have hK : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  have hP := (lipschitzWith_bestApprox hne hcl hK).continuous
  have hP0 : bestApprox (C : Set E) (0 : E) = 0 := bestApprox_eq_self_of_mem hK C.zero_mem
  have hzero (t : ℝ) : F t 0 = 0 := by simp [F]
  have hone : F 1 = A := by funext x; simp [F]
  have hsol (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) :
      IsVariationalInequalitySolution (F t) 0 0 (C : Set E) x ↔ x = 0 := by
    constructor
    · intro hx
      rcases ht.2.lt_or_eq with hlt | rfl
      · obtain ⟨hxC, htest⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
        have hnonpos := htest 0 C.zero_mem
        simp only [zero_sub, inner_neg_right, neg_nonneg, F, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq] at hnonpos
        by_contra hn
        have hp : 0 < (1 - t) * ‖x‖ ^ 2 :=
          mul_pos (sub_pos.mpr hlt) (sq_pos_of_pos (norm_pos_iff.mpr hn))
        linarith only [hnonpos, hp, mul_nonneg ht.1 (hcop x hxC)]
      · rw [hone] at hx
        have hxker := (naturalMap_eq_zero_iff_mem_kernel C hcl).mp
          ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hx)
        change kernel (C : Set E) A = {0} at hR
        exact mem_singleton_iff.mp (hR ▸ hxker)
    · rintro rfl
      exact isVariationalInequalitySolution_zero_zero_iff.mpr
        ⟨C.zero_mem, by simp only [hzero, inner_zero_left, le_refl, implies_true]⟩
  let Hnat (p : ℝ × E) := variationalInequalityNaturalMap (C : Set E) (F p.1) p.2
  let Hnor (p : ℝ × E) := variationalInequalityNormalMap (C : Set E) (F p.1) p.2
  have hFc {g : ℝ × E → E} (hg : Continuous g) : Continuous (fun p => F p.1 (g p)) :=
    (continuous_fst.smul (A.continuous_of_finiteDimensional.comp hg)).add
      ((continuous_const.sub continuous_fst).smul hg)
  have hHnat : Continuous Hnat :=
    continuous_snd.sub (hP.comp (continuous_snd.sub (hFc continuous_snd)))
  have hHnor : Continuous Hnor :=
    ((hFc (hP.comp continuous_snd)).add continuous_snd).sub (hP.comp continuous_snd)
  have hNzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) :
      Hnat (t, x) = 0 ↔ x = 0 :=
    (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).symm.trans (hsol t ht x)
  have hMzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : E) :
      Hnor (t, z) = 0 ↔ z = 0 := by
    change variationalInequalityNormalMap (C : Set E) (F t) z = 0 ↔ z = 0
    rw [variationalInequalityNormalMap_eq_zero_iff hne hcl hK, hsol t ht]
    constructor
    · rintro ⟨he, hz⟩
      rwa [he, hzero, sub_zero] at hz
    · rintro rfl
      rw [hP0, hzero, sub_zero]
      exact ⟨rfl, rfl⟩
  have hNstart (x : E) : Hnat (0, x) = x - 0 := by
    simp only [Hnat, F, zero_smul, sub_zero, one_smul, zero_add,
      variationalInequalityNaturalMap, sub_self, hP0]
  have hMstart (x : E) : Hnor (0, x) = x - 0 := by
    simp only [Hnor, F, zero_smul, sub_zero, one_smul, zero_add,
      variationalInequalityNormalMap, add_sub_cancel_left]
  have hN := d.isolatingNeighborhood_and_index_eq_one_of_homotopy (U := ball 0 1)
    isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hHnat.continuousOn
    (fun t ht y _ => hNzero t ht y) hNstart
  have hM := d.isolatingNeighborhood_and_index_eq_one_of_homotopy (U := ball 0 1)
    isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hHnor.continuousOn
    (fun t ht y _ => hMzero t ht y) hMstart
  exact ⟨by simpa only [Hnat, hone] using hN.2, by simpa only [Hnor, hone] using hM.2⟩

omit [FiniteDimensional ℝ E] in
include hcl in
private theorem bestApprox_coe_eq_zero_of_neg_mem_dual [CompleteSpace E]
    {z : E} (hz : -z ∈ PointedCone.dual (innerₗ E) (C : Set E)) :
    bestApprox (C : Set E) z = 0 := by
  have hK : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  refine (bestApprox_eq_iff ⟨0, C.zero_mem⟩ hcl hK).mpr ⟨C.zero_mem, fun y hy => ?_⟩
  have h := PointedCone.mem_dual.mp hz hy
  rw [innerₗ_apply_apply, inner_neg_right, neg_nonneg] at h
  simpa only [sub_zero, real_inner_comm z y] using h

omit [FiniteDimensional ℝ E] in
private theorem index_eq_one_of_shift_locally_translation {P Q : E → E} {a : E} {B c : ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hP0 : P 0 = 0) (hc : 0 < c)
    (hlower : ∀ y, c * ‖y‖ ≤ ‖P y‖) (hbound : ∀ y, dist (Q y) (P y) ≤ B)
    (hunique : ∀ y, Q y = 0 → y = a) (hloc : ∀ᶠ y in 𝓝 a, Q y = y - a) :
    d.index P 0 = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  let U := ball a (r / 2)
  have haU : a ∈ U := mem_ball_self (half_pos hr)
  have ho : IsOpen U := isOpen_ball
  have hb : IsBounded U := isBounded_ball
  have han : a ∉ frontier U := fun h => h.2 (ho.interior_eq.symm ▸ haU)
  have hcover (y : E) (hy : Q y = 0) : y ∈ U := (hunique y hy).symm ▸ haU
  obtain ⟨hAd, he⟩ := d.admissible_and_value_eq_index_of_bounded_dist hP hQ hP0 hc hlower
    hbound ho hb hcover
  have hId : BrouwerDegree.Admissible id U a := by
    refine ⟨ho, hb, continuousOn_id, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact han hx
  have htr : BrouwerDegree.Admissible (fun y => y - a) U 0 := by
    refine ⟨ho, hb, continuousOn_id.sub continuousOn_const, ?_⟩
    rintro ⟨y, hy, hzero⟩
    exact han ((sub_eq_zero.mp hzero) ▸ hy)
  have heq : EqOn Q (fun y => y - a) (closure U) := fun y hy =>
    hball y (closedBall_subset_ball (half_lt_self hr) (closure_ball_subset_closedBall hy))
  calc
    d.index P 0 = d.value Q U 0 := he.symm
    _ = d.value (fun y => y - a) U 0 := d.congr hAd htr heq
    _ = d.value id U a := (d.value_sub_target hId).symm
    _ = 1 := d.normalization ho hb haU

include hcl in
/-- If a strictly dual-feasible shift has only the zero complementary solution,
the natural and normal indices of the homogeneous $R_0$ pair are both one. -/
theorem natural_and_normal_index_eq_one_of_strict_shift (hR : IsRZero (C : Set E) A)
    {q : E} (hq : q ∈ interior (PointedCone.dual (innerₗ E) (C : Set E) : Set E))
    (huniq : {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x} = {0}) :
    d.index (variationalInequalityNaturalMap (C : Set E) A) 0 = 1 ∧
      d.index (variationalInequalityNormalMap (C : Set E) A) 0 = 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hK : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  let F (y : E) := q + A y
  let N := variationalInequalityNaturalMap (C : Set E)
  let M := variationalInequalityNormalMap (C : Set E)
  let D := (PointedCone.dual (innerₗ E) (C : Set E) : Set E)
  have hA := A.continuous_of_finiteDimensional
  have hFc : Continuous F := continuous_const.add hA
  have hncont {G : E → E} (hg : Continuous G) : Continuous (N G) :=
    continuousOn_univ.mp (continuousOn_variationalInequalityNaturalMap hne hcl hK hg.continuousOn)
  have hmcont {G : E → E} (hg : Continuous G) : Continuous (M G) :=
    continuousOn_univ.mp (continuousOn_variationalInequalityNormalMap hne hcl hK
      hg.continuousOn (mapsTo_univ _ _))
  have hp0 : bestApprox (C : Set E) (0 : E) = 0 := bestApprox_eq_self_of_mem hK C.zero_mem
  have hn0 : N A 0 = 0 := by simp only [N, variationalInequalityNaturalMap, map_zero, sub_zero, hp0]
  have hm0 : M A 0 = 0 := (normalMap_eq_zero_iff_of_isRZero C hcl hR).mpr rfl
  have hs (x : E) (hx : IsVariationalInequalitySolution F 0 0 (C : Set E) x) : x = 0 := by
    have hxcp := (Complementarity.isVariationalInequalitySolution_iff
      (isCone_coe_pointedCone C) C.zero_mem).mp hx
    have hm : x ∈ {x | Complementarity.IsSolution (C : Set E) F x} := hxcp
    exact mem_singleton_iff.mp (huniq ▸ hm)
  have hNuniq (x : E) (he : N F x = 0) : x = 0 :=
    hs x ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr he)
  have hMuniq (z : E) (he : M F z = 0) : z = -q := by
    obtain ⟨hzP, heq⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp he
    rw [heq, hs _ hzP]
    change (0 : E) - (q + A 0) = -q
    rw [map_zero, add_zero, zero_sub]
  have hNloc : ∀ᶠ x in 𝓝 (0 : E), N F x = x - 0 := by
    have h : Continuous (fun x => F x - x) := hFc.sub continuous_id
    have hq0 : F 0 - 0 ∈ interior D := by simpa only [F, map_zero, add_zero, sub_zero] using hq
    filter_upwards [h.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hq0)] with x hx
    change x - bestApprox (C : Set E) (x - F x) = x - 0
    rw [bestApprox_coe_eq_zero_of_neg_mem_dual C hcl (by
      rw [neg_sub]; exact interior_subset hx)]
  have hMloc : ∀ᶠ z in 𝓝 (-q), M F z = z - (-q) := by
    have hq0 : -(-q) ∈ interior D := by simpa only [neg_neg] using hq
    filter_upwards [continuous_neg.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hq0)]
      with z hz
    change F (bestApprox (C : Set E) z) + z - bestApprox (C : Set E) z = z - (-q)
    rw [bestApprox_coe_eq_zero_of_neg_mem_dual C hcl (interior_subset hz)]
    simp only [F, map_zero, add_zero, sub_zero, sub_neg_eq_add, add_comm]
  obtain ⟨cn, hcn, hnlower⟩ := exists_pos_naturalMap_lower_bound_of_isRZero C hcl hR
  obtain ⟨cm, hcm, hmlower⟩ := exists_pos_normalMap_lower_bound_of_isRZero C hcl hR
  have hNbound (x : E) : dist (N F x) (N A x) ≤ ‖q‖ := by
    simpa only [N, F, dist_eq_norm] using
      norm_naturalMap_add_const_sub_le (q := q) (F := A) (x := x) hK hcl hne
  have hMbound (x : E) : dist (M F x) (M A x) ≤ ‖q‖ := by
    change dist (variationalInequalityNormalMap (C : Set E) (fun y => q + A y) x)
      (variationalInequalityNormalMap (C : Set E) A x) ≤ _
    rw [variationalInequalityNormalMap_add_const, dist_eq_norm, add_sub_cancel_right]
  exact ⟨index_eq_one_of_shift_locally_translation d (hncont hA) (hncont hFc) hn0 hcn
    hnlower hNbound hNuniq hNloc, index_eq_one_of_shift_locally_translation d (hmcont hA)
    (hmcont hFc) hm0 hcm hmlower hMbound hMuniq hMloc⟩

include hcl in
/-- Copositivity or a strictly dual-feasible shift with a unique solution gives degree
one for every shift, both homogeneous indices one, and nonempty bounded solution sets. -/
theorem cp_solutions_and_degree_of_isCopositiveOn_or_strict_shift
    (hR : IsRZero (C : Set E) A)
    (h : A.IsCopositiveOn (C : Set E) ∨
      ∃ q ∈ interior (PointedCone.dual (innerₗ E) (C : Set E) : Set E),
        {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x} = {0}) :
    (∀ q : E, {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x}.Nonempty ∧
      IsBounded {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x}) ∧
    (∀ (q : E) (U : Set E), IsOpen U → IsBounded U →
      {x | Complementarity.IsSolution (C : Set E) (fun y => q + A y) x} ⊆ U →
      let N := variationalInequalityNaturalMap (C : Set E) (fun y => q + A y)
      BrouwerDegree.Admissible N U 0 ∧ d.value N U 0 = 1) ∧
    d.index (variationalInequalityNaturalMap (C : Set E) A) 0 = 1 ∧
      d.index (variationalInequalityNormalMap (C : Set E) A) 0 = 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hind : d.index (variationalInequalityNaturalMap (C : Set E) A) 0 = 1 ∧
      d.index (variationalInequalityNormalMap (C : Set E) A) 0 = 1 := by
    rcases h with hcop | ⟨q, hq, hq'⟩
    · exact natural_and_normal_index_eq_one_of_isCopositiveOn d C hcl hR hcop
    · exact natural_and_normal_index_eq_one_of_strict_shift d C hcl hR hq hq'
  refine ⟨exists_bounded_cp_solutions_of_index_ne_zero d C hcl hR
    (Or.inl (hind.1.symm ▸ one_ne_zero)), ?_, hind⟩
  intro q U ho hb hcover
  have hK : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  have hvar {G : E → E} (hc : Continuous G) :
      Continuous (variationalInequalityNaturalMap (C : Set E) G) :=
    continuousOn_univ.mp (continuousOn_variationalInequalityNaturalMap hne hcl hK hc.continuousOn)
  have hA := A.continuous_of_finiteDimensional
  have hQ : Continuous (fun y => q + A y) := continuous_const.add hA
  have hz : variationalInequalityNaturalMap (C : Set E) A 0 = 0 :=
    (naturalMap_eq_zero_iff_mem_kernel C hcl).mpr (show (0 : E) ∈ kernel (C : Set E) A by
      rw [show kernel (C : Set E) A = {0} from hR]; exact mem_singleton (0 : E))
  obtain ⟨c, hc, hlower⟩ := exists_pos_naturalMap_lower_bound_of_isRZero C hcl hR
  have hclose (x : E) : dist (variationalInequalityNaturalMap (C : Set E) (fun y => q + A y) x)
      (variationalInequalityNaturalMap (C : Set E) A x) ≤ ‖q‖ := by
    simpa only [dist_eq_norm] using
      norm_naturalMap_add_const_sub_le (q := q) (F := A) (x := x) hK hcl hne
  have hzero (x : E) (hx : variationalInequalityNaturalMap (C : Set E) (fun y => q + A y) x = 0) :
      x ∈ U :=
    hcover ((Complementarity.isVariationalInequalitySolution_iff
      (isCone_coe_pointedCone C) C.zero_mem).mp
        ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr hx))
  obtain ⟨ha, he⟩ := d.admissible_and_value_eq_index_of_bounded_dist
    (hvar hA) (hvar hQ) hz hc hlower hclose ho hb hzero
  exact ⟨ha, he.trans hind.1⟩

end AffineVI
