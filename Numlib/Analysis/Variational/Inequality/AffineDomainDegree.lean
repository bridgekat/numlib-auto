/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineDomain
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import Numlib.Analysis.Variational.Inequality.AffineRecession
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Topology.Degree.Brouwer

/-!
# Natural-map degree and affine VI range equality

In a polyhedral problem with recession-cone copositivity plus, an interior
domain point has a bounded fiber. Over a segment of shifts with bounded
fibers, finite polyhedral decomposition gives a uniform bound on solutions.
A nonzero degree then propagates solvability to the interior of the domain.
-/

open Set ConvexAnalysis Filter Bornology Metric
open scoped Pointwise Topology

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V}
private abbrev solutionFiber (K : Set V) (A : V →ₗ[ℝ] V) (q : V) : Set V :=
  {x : V | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}

local notation:max "Sol" q:max => solutionFiber K A q
local notation "D" => (PointedCone.dual (innerₗ V) (kernel K A) : Set V)

/-- Recession-cone copositivity plus bounds the solution fiber for an interior
domain point of a polyhedral affine VI. -/
theorem isBounded_solutions_of_mem_interior_domain_of_isCopositivePlusOn
    (hK : Polyhedral K) (hA : A.IsCopositivePlusOn (recessionCone K))
    {q : V} (hq : q ∈ interior (domain K A)) : IsBounded (Sol q) := by
  have := FiniteDimensional.completeSpace ℝ V
  apply (isBounded_solutions_iff_no_nonzero_ray hK q A).mpr
  intro d hd
  by_contra hne
  obtain ⟨x, hx, hdK, hz, hmin⟩ :=
    (mem_rayDirections_solutions_iff hK.convex hK.isClosed).mp hd
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hR := rayDirections_eq_recessionCone hK.convex hK.isClosed ⟨x, hxK⟩
  have hdVI : IsVariationalInequalitySolution A 0 0 (recessionCone K) d := by
    simpa only [kernel, mem_ofPred_eq, hR] using hdK
  let C := recessionPointedCone K
  obtain ⟨hdC, -, hdquad⟩ := Complementarity.isSolution_iff.mp
    ((Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone C) C.zero_mem).mp
      hdVI)
  have hadd : A d + A.adjoint d = 0 := hA.2 d hdC (by rwa [real_inner_comm])
  have hadj : A.adjoint d = -A d := eq_neg_of_add_eq_zero_right hadd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let ε := r / (‖d‖ + 1)
  have hden : 0 < ‖d‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hr hden
  have hlt : ε * ‖d‖ < r := by
    calc
      ε * ‖d‖ < ε * (‖d‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
      _ = r := div_mul_cancel₀ _ hden.ne'
  have he : q - ε • d ∈ domain K A := by
    apply hball
    have hdiff : q - ε • d - q = -(ε • d) := by abel
    rwa [mem_ball, dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  rw [domain_eq_dual_kernel_sub_image_of_isCopositivePlusOn hK hA] at he
  obtain ⟨p, hp, _, ⟨y, hy, rfl⟩, hpq⟩ := he
  have hqEq : q = (p - A y) + ε • d := (sub_eq_iff_eq_add).mp hpq.symm
  have hyx : 0 ≤ inner ℝ (A (x - y)) d := by
    rw [← A.adjoint_inner_right, hadj, inner_neg_right, inner_sub_left,
      real_inner_comm (A d) x, real_inner_comm (A d) y]
    linarith only [hmin y hy]
  have hpd : 0 ≤ inner ℝ p d := by
    rw [real_inner_comm]
    exact PointedCone.mem_dual.mp hp hdK
  have hpos := mul_pos hε (real_inner_self_pos.mpr hne)
  have hsum : q + A x = p + ε • d + A (x - y) := by
    rw [hqEq, map_sub]
    abel
  rw [hsum, inner_add_left, inner_add_left, real_inner_smul_left] at hz
  linarith only [hyx, hpd, hpos, hz]

/-- For a polyhedral affine VI, bounded solution fibers over a compact convex
set of shifts have bounded union. -/
theorem isBounded_union_solutions_of_bounded_fibers_on (hK : Polyhedral K) {Q : Set V}
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) (hsol : ∀ q ∈ Q, IsBounded (Sol q)) :
    IsBounded {x : V | ∃ q ∈ Q, x ∈ Sol q} := by
  have := FiniteDimensional.completeSpace ℝ V
  let G := {p : V × V | p.1 ∈ Q ∧ p.2 ∈ Sol p.1}
  obtain ⟨n, P, hP, hGP⟩ := piecewisePolyhedral_graph hK A
  let S (i : Fin n) := P i ∩ (Q ×ˢ (univ : Set V))
  have hGS : G = ⋃ i, S i := by
    ext p
    have hiff : p.2 ∈ Sol p.1 ↔ ∃ i, p ∈ P i := by
      change p ∈ {p : V × V | IsVariationalInequalitySolution (fun y => p.1 + A y) 0 0 K p.2} ↔ _
      rw [hGP, mem_iUnion]
    simp only [G, S, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, and_true]
    tauto
  have hBounded (i : Fin n) : IsBounded (S i) := by
    rcases (S i).eq_empty_or_nonempty with h | hne
    · rw [h]
      exact isBounded_empty
    · have hconv := (hP i).convex.inter (hQc.prod convex_univ)
      have hclosed := (hP i).isClosed.inter (hQ.isClosed.prod isClosed_univ)
      apply (isBounded_iff_recessionCone_eq_zero hconv hclosed hne).mpr
      apply subset_antisymm _ (singleton_subset_iff.mpr (zero_mem_recessionCone (S i)))
      intro d hd
      obtain ⟨p, hp⟩ := hne
      have hG (t : ℝ) (ht : 0 ≤ t) : p + t • d ∈ G := by
        rw [hGS]
        exact mem_iUnion.mpr ⟨i, hd p hp t ht⟩
      have hQd : d.1 ∈ recessionCone Q :=
        mem_recessionCone_of_exists_ray hQc hQ.isClosed ⟨p.1, fun t ht => (hG t ht).1⟩
      have hpQ : p.1 ∈ Q := hp.2.1
      have hd₁ : d.1 = 0 := by
        rwa [recessionCone_eq_zero_of_isBounded ⟨p.1, hpQ⟩ hQ.isBounded,
          mem_singleton_iff] at hQd
      have hd₂ : d.2 ∈ rayDirections (Sol p.1) := by
        refine ⟨p.2, fun t ht => ?_⟩
        simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hd₁, smul_zero,
          add_zero] using (hG t ht).2
      have hd₂zero := (isBounded_solutions_iff_no_nonzero_ray hK p.1 A).mp (hsol p.1 hpQ) d.2 hd₂
      exact mem_singleton_iff.mpr (Prod.ext hd₁ hd₂zero)
  have hGbounded : IsBounded G := by rw [hGS]; exact isBounded_iUnion.mpr hBounded
  apply hGbounded.image_snd.subset
  rintro x ⟨q, hq, hx⟩
  exact ⟨(q, x), ⟨hq, hx⟩, rfl⟩

/-- There is a solvable shift with a bounded solution set and nonzero
natural-map degree on a bounded open set containing every solution. -/
def HasNonzeroNaturalDegree (degree : BrouwerDegree V) (K : Set V) (A : V →ₗ[ℝ] V) : Prop :=
  ∃ q ∈ range K A,
    let S := {x : V | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    let F := variationalInequalityNaturalMap K (fun y => q + A y)
    IsBounded S ∧ ∃ U : Set V, S ⊆ U ∧ BrouwerDegree.Admissible F U 0 ∧ degree.value F U 0 ≠ 0

/-- A nonzero degree at one bounded solution fiber propagates to the interior
of the domain and gives equality of the range and domain. -/
theorem range_eq_domain_of_nonzero_natural_degree (degree : BrouwerDegree V) (hK : Polyhedral K)
    (hA : A.IsCopositivePlusOn (recessionCone K)) (hD : (interior D).Nonempty)
    (hDegree : HasNonzeroNaturalDegree degree K A) : range K A = domain K A := by
  have := FiniteDimensional.completeSpace ℝ V
  have hRD := range_subset_domain (A := A) hK.convex hK.isClosed
  have hdom := convex_domain (A := A) hK.convex
  have hRcl := (piecewisePolyhedral_range hK A).isClosed
  obtain ⟨q₀, hq₀, hq₀b, U, hU, hUa, hUdeg⟩ := hDegree
  obtain ⟨x₀, hx₀⟩ := hq₀
  have hx₀K := (isVariationalInequalitySolution_zero_zero_iff.mp hx₀).1
  have hKne : K.Nonempty := ⟨x₀, hx₀K⟩
  have hcP := (lipschitzWith_bestApprox hKne hK.isClosed hK.convex).continuous
  have hDne : (interior (domain K A)).Nonempty := by
    obtain ⟨v, hv⟩ := hD
    refine ⟨v - A x₀, mem_interior_iff_mem_nhds.mpr ?_⟩
    have ht : Tendsto (fun y => y + A x₀) (𝓝 (v - A x₀)) (𝓝 v) := by
      have hc : Continuous (fun y => y + A x₀) := continuous_id.add continuous_const
      simpa only [sub_add_cancel] using hc.tendsto (v - A x₀)
    refine (ht.eventually (mem_interior_iff_mem_nhds.mp hv)).mono fun p hp => ?_
    change p ∈ domain K A
    rw [domain_eq_dual_kernel_sub_image_of_isCopositivePlusOn hK hA]
    exact ⟨p + A x₀, hp, A x₀, mem_image_of_mem _ hx₀K, add_sub_cancel_right _ _⟩
  have hInterior : interior (domain K A) ⊆ range K A := by
    intro q hq
    let Q := segment ℝ q₀ q
    let shift (t : ℝ) := (1 - t) • q₀ + t • q
    have hShift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : shift t ∈ Q :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
    have hQ : IsCompact Q := by
      dsimp only [Q]
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hb : IsBounded {x : V | ∃ p ∈ Q, x ∈ Sol p} := by
      apply isBounded_union_solutions_of_bounded_fibers_on hK hQ
        (convex_segment q₀ q)
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      rcases hb.eq_or_lt with hzero | hpos
      · have ha₁ : a = 1 := by linarith only [hzero, hab]
        simpa only [ha₁, ← hzero, one_smul, zero_smul, add_zero] using hq₀b
      · exact isBounded_solutions_of_mem_interior_domain_of_isCopositivePlusOn hK hA
          (hdom.combo_self_interior_mem_interior (hRD ⟨x₀, hx₀⟩) hq ha hpos hab)
    obtain ⟨r, _, hball⟩ := hb.subset_ball_lt 0 (0 : V)
    let W := ball (0 : V) r
    let H (p : ℝ × V) := variationalInequalityNaturalMap K (fun y => shift p.1 + A y) p.2
    have hH : Continuous H := by
      have hAcont := A.continuous_of_finiteDimensional
      unfold H variationalInequalityNaturalMap shift
      fun_prop
    have hav (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) (hx : x ∈ frontier W) : H (t, x) ≠ 0 := by
      intro hx0
      apply disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr isOpen_ball) hx (hball ?_)
      exact ⟨shift t, hShift t ht,
        (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hK.isClosed hK.convex).mpr hx0⟩
    have hWadmin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        BrouwerDegree.Admissible (fun x => H (t, x)) W 0 := by
      refine ⟨isOpen_ball, isBounded_ball,
        (hH.comp (continuous_const.prodMk continuous_id)).continuousOn, ?_⟩
      rintro ⟨x, hx, he⟩
      exact hav t ht x hx he
    have hDegEq := degree.homotopy_invariance isOpen_ball (isBounded_ball (x := (0 : V)) (r := r))
      hH.continuousOn continuousOn_const hav 0 (by simp) 1 (by simp)
    have hW₀ : BrouwerDegree.Admissible (variationalInequalityNaturalMap K (fun y => q₀ + A y))
        W 0 := by
      simpa only [H, shift, sub_zero, one_smul, zero_smul, add_zero] using hWadmin 0 (by simp)
    have hUWeq : degree.value (variationalInequalityNaturalMap K (fun y => q₀ + A y)) U 0 =
        degree.value (variationalInequalityNaturalMap K (fun y => q₀ + A y)) W 0 := by
      have hZero (x : V)
          (hx : variationalInequalityNaturalMap K (fun y => q₀ + A y) x = 0) : x ∈ U ∩ W := by
        have hs := (isVariationalInequalitySolution_iff_naturalMap_eq_zero
          hKne hK.isClosed hK.convex).mpr hx
        exact ⟨hU hs, hball ⟨q₀, left_mem_segment ℝ q₀ q, hs⟩⟩
      have hzo : IsOpen (U ∩ W) := hUa.1.inter isOpen_ball
      exact (degree.excision hUa inter_subset_left hzo (fun x _ hx => hZero x hx)).trans
        (degree.excision hW₀ inter_subset_right hzo (fun x _ hx => hZero x hx)).symm
    have hF₀ : (fun x => H (0, x)) = variationalInequalityNaturalMap K (fun y => q₀ + A y) := by
      funext x
      simp only [H, shift, sub_zero, one_smul, zero_smul, add_zero]
    have h1 : degree.value (fun x => H (1, x)) W 0 ≠ 0 := by
      rw [← hDegEq, hF₀]
      change degree.value (variationalInequalityNaturalMap K (fun y => q₀ + A y)) W 0 ≠ 0
      rwa [← hUWeq]
    obtain ⟨x, _, hx⟩ := degree.exists_preimage_of_value_ne_zero (hWadmin 1 (by simp)) h1
    refine ⟨x, (isVariationalInequalitySolution_iff_naturalMap_eq_zero
      hKne hK.isClosed hK.convex).mpr ?_⟩
    simpa only [H, shift, sub_self, zero_smul, one_smul, zero_add] using hx
  refine subset_antisymm hRD ?_
  have hclosure := closure_minimal hInterior hRcl
  rw [hdom.closure_interior_eq_closure_of_nonempty_interior hDne] at hclosure
  exact subset_closure.trans hclosure

end AffineVI
