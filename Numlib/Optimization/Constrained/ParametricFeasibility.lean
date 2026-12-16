/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ConstraintQualification
import Numlib.Topology.Semicontinuity.SequentialLift
import Numlib.Topology.Semicontinuity.SetLimits

/-!
# Parametric mixed constraints and MFCQ

At an MFCQ point, strict inequality points can be found arbitrarily close
while preserving the equalities. Local openness of the map pairing the
equality residual with the parameter makes these nearby points stable under
parameter variation.
-/

open Filter Metric Set
open scoped Topology ContDiff

/-- A point of the reference fiber belonging to the inner limit has a
convergent lift along every convergent parameter sequence. The lifted
sequence belongs to the corresponding fibers eventually. -/
theorem Multifunction.exists_seq_tendsto_of_mem_innerLimit {T Y : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace Y] {Φ : T → Set Y} {p : T} {x : Y} (hx : x ∈ Φ p)
    (hi : x ∈ Multifunction.innerLimit Φ p) {pk : ℕ → T} (hpk : Tendsto pk atTop (𝓝 p)) :
    ∃ xk : ℕ → Y, (∀ᶠ i in atTop, xk i ∈ Φ (pk i)) ∧ Tendsto xk atTop (𝓝 x) := by
  classical
  let Ψ (q : T) : Set Y := if q = p then {x} else Φ q
  have hΨx : Ψ p = {x} := ite_eq_left rfl
  have hsub (q : T) : Ψ q ⊆ Φ q := by
    by_cases hq : q = p
    · subst q
      rw [hΨx, singleton_subset_iff]
      exact hx
    · change (if q = p then {x} else Φ q) ⊆ Φ q
      rw [ite_eq_right hq]
  have hh : LowerHemicontinuousAt Ψ p := by
    apply Multifunction.lowerHemicontinuousAt_iff_subset_innerLimit.mpr
    rw [hΨx, singleton_subset_iff]
    intro ε hε
    filter_upwards [hi ε hε] with q hq
    by_cases hqp : q = p
    · subst q
      exact ⟨x, by rw [hΨx]; exact mem_singleton _, mem_ball_self hε⟩
    · simpa only [Ψ, ite_eq_right hqp] using hq
  obtain ⟨xk, hxk, hlim⟩ := hh.exists_seq_tendsto (y₀ := x) hpk
    (by simp only [hΨx, mem_singleton_iff])
  exact ⟨xk, hxk.mono fun i hi' => hsub (pk i) hi', hlim⟩

namespace Constrained

variable {V X ι κ : Type*}

/-- The feasible set of a mixed constraint system at a fixed parameter. -/
def parametricFeasible (h : ι → V × X → ℝ) (g : κ → V × X → ℝ) (p : X) : Set V :=
  feasible (fun i y => h i (y, p)) (fun j y => g j (y, p))

/-- The graph of the parametric feasible set is closed for jointly continuous
constraints. -/
theorem isClosed_graph_parametricFeasible [TopologicalSpace V] [TopologicalSpace X]
    {h : ι → V × X → ℝ} {g : κ → V × X → ℝ}
    (hh : ∀ i, Continuous (h i)) (hg : ∀ j, Continuous (g j)) :
    IsClosed {p : X × V | p.2 ∈ parametricFeasible h g p.1} := by
  have he : {p : X × V | p.2 ∈ parametricFeasible h g p.1} =
      (⋂ i, {p | h i p.swap = 0}) ∩ ⋂ j, {p | g j p.swap ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq, parametricFeasible, feasible, mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (isClosed_iInter fun i => isClosed_eq ((hh i).comp continuous_swap) continuous_const).inter
    (isClosed_iInter fun j => isClosed_le ((hg j).comp continuous_swap) continuous_const)

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Finite ι] [Finite κ]

private theorem map_nhds_eq_equalities_and_parameter {h : ι → V × X → ℝ} {u : V} {p : X}
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) (u, p))
    (hi : LinearIndependent ℝ (fun i => fderiv ℝ (fun y => h i (y, p)) u)) :
    map (fun z : V × X => ((fun i => h i z), z.2)) (𝓝 (u, p)) =
      𝓝 ((fun i => h i (u, p)), p) := by
  let := Fintype.ofFinite ι
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ X
  let L : V × X →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i => fderiv ℝ (h i) (u, p))
  let I : V →L[ℝ] V × X := ContinuousLinearMap.inl ℝ V X
  let J := L.prod (ContinuousLinearMap.snd ℝ V X)
  have hc : ∀ i, (fderiv ℝ (h i) (u, p)).comp I = fderiv ℝ (fun y => h i (y, p)) u := by
    intro i
    have hh₁ := (hh i).hasStrictFDerivAt_fderiv (by decide)
    have hI : HasFDerivAt (fun y : V => (y, p)) I u := by
      have h := (I.hasFDerivAt (x := u)).add_const ((0 : V), p)
      simpa only [I, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h
    exact (hh₁.hasFDerivAt.comp u hI).fderiv.symm
  have hcomp : L.comp I = ContinuousLinearMap.pi (fun i => fderiv ℝ (fun y => h i (y, p)) u) := by
    ext v i
    exact congrArg (fun a : V →L[ℝ] ℝ => a v) (hc i)
  have hsurj : Function.Surjective (L.comp I) :=
    LinearMap.range_eq_top.mp (by rw [hcomp]; exact hi.range_pi_eq_top)
  have hJ : J.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨b, w⟩
    obtain ⟨v, hv⟩ := hsurj (b - L (0, w))
    refine ⟨(v, w), Prod.ext ?_ rfl⟩
    change L (v, w) = b
    change L (v, 0) = b - L (0, w) at hv
    rw [show (v, w) = (v, 0) + (0, w) by simp, map_add, hv, sub_add_cancel]
  have hder : HasStrictFDerivAt (fun z : V × X => ((fun i => h i z), z.2)) J (u, p) :=
    (hasStrictFDerivAt_pi.mpr fun i => (hh i).hasStrictFDerivAt_fderiv (by decide)).prodMk
      hasStrictFDerivAt_snd
  let D := hder.implicitFunctionDataOfComplemented _ _ hJ
    J.ker_closedComplemented_of_finiteDimensional_range
  exact D.map_nhds_eq

/-- At an MFCQ point of a parametric system with locally $C^1$ constraints,
every neighborhood of the point meets all sufficiently nearby feasible sets. -/
theorem mem_innerLimit_of_isMFCQPoint {h : ι → V × X → ℝ} {g : κ → V × X → ℝ}
    {x : V} {p : X} (hh : ∀ i, ContDiffAt ℝ 1 (h i) (x, p))
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (x, p))
    (hx : IsMFCQPoint (fun i y => h i (y, p)) (fun j y => g j (y, p)) x) :
    x ∈ Multifunction.innerLimit (parametricFeasible h g) p := by
  have hh₀ (i : ι) : ContDiffAt ℝ 1 (fun y => h i (y, p)) x :=
    (hh i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hg₀ (j : κ) : ContDiffAt ℝ 1 (fun y => g j (y, p)) x :=
    (hg j).comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hxK, hlin, d, hde, hdg⟩ := isMFCQPoint_iff_direction.mp hx
  obtain ⟨γ, hγ₀, hγ, hγfeas⟩ :=
    exists_strict_feasible_arc hxK (fun i => (hh₀ i).hasStrictFDerivAt_fderiv (by decide))
      (fun j => (hg₀ j).differentiableAt (by decide)) hlin hde hdg
  have hγlim : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ₀ ▸ hγ.continuousAt.tendsto
  have hγlim' := hγlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdercont : ContinuousAt (fun y => fun i => fderiv ℝ (fun z => h i (z, p)) y) x :=
    continuousAt_pi.mpr fun i => (hh₀ i).continuousAt_fderiv (by decide)
  have hγlin := (hdercont.tendsto.comp hγlim').eventually hlin.eventually
  have hγpair : Tendsto (fun t => (γ t, p)) (𝓝[>] (0 : ℝ)) (𝓝 (x, p)) :=
    hγlim'.prodMk_nhds tendsto_const_nhds
  have hγh := hγpair.eventually (eventually_all.mpr fun i => (hh i).eventually (by decide))
  have hγg := hγpair.eventually (eventually_all.mpr fun j => (hg j).eventually (by decide))
  intro ε hε
  have hγB := hγlim'.eventually (ball_mem_nhds x hε)
  obtain ⟨t, hB, hi, hh', hg', he, hs⟩ :=
    (hγB.and (hγlin.and (hγh.and (hγg.and hγfeas)))).exists
  let J (w : V × X) := ((fun i => h i w), w.2)
  let N : Set (V × X) := {w | w.1 ∈ ball x ε ∧ ∀ j, g j w < 0}
  have hfst : Tendsto (fun w : V × X => w.1) (𝓝 (γ t, p)) (𝓝 (γ t)) :=
    continuous_fst.continuousAt.tendsto
  have hB' : ball x ε ∈ 𝓝 (γ t) := isOpen_ball.mem_nhds (show γ t ∈ ball x ε from hB)
  have hN : N ∈ 𝓝 (γ t, p) :=
    (hfst.eventually hB').and
      (eventually_all.mpr fun j => (hg' j).continuousAt.tendsto.eventually_lt_const (hs j))
  have hmap : map J (𝓝 (γ t, p)) = 𝓝 ((0 : ι → ℝ), p) := by
    rw [show map J (𝓝 (γ t, p)) = 𝓝 ((fun i => h i (γ t, p)), p) from
      map_nhds_eq_equalities_and_parameter hh' hi]
    rw [show (fun i => h i (γ t, p)) = (0 : ι → ℝ) from funext he]
  have himage : J '' N ∈ 𝓝 ((0 : ι → ℝ), p) := hmap ▸ image_mem_map hN
  have hparam : Tendsto (fun q : X => ((0 : ι → ℝ), q)) (𝓝 p) (𝓝 ((0 : ι → ℝ), p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hparam.eventually himage] with q hq
  obtain ⟨⟨y, q'⟩, hN', hEq⟩ := hq
  have hq' : q' = q := congrArg Prod.snd hEq
  subst q'
  have he' (i : ι) : h i (y, q) = 0 := congrFun (congrArg Prod.fst hEq) i
  exact ⟨y, ⟨he', fun j => (hN'.2 j).le⟩, hN'.1⟩

/-- On an open parameter domain, joint smoothness gives outer convergence
and MFCQ throughout the reference fiber gives inner convergence. -/
theorem setLimits_parametricFeasible_of_mfcq {P : Set X} (hP : IsOpen P)
    {h : ι → V × X → ℝ} {g : κ → V × X → ℝ}
    (hh : ∀ i, ContDiffOn ℝ 1 (h i) (univ ×ˢ P))
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) (univ ×ˢ P)) (p : P)
    (hM : ∀ x ∈ parametricFeasible h g p,
      IsMFCQPoint (fun i y => h i (y, p)) (fun j y => g j (y, p)) x) :
    let K (q : P) := parametricFeasible h g q
    Multifunction.innerLimit K p = K p ∧ Multifunction.outerLimit K p = K p := by
  let K (q : P) := parametricFeasible h g q
  have hcom : Continuous (fun z : V × P => (z.1, (z.2 : X))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hcH (i : ι) : Continuous (fun z : V × P => h i (z.1, z.2)) :=
    (hh i).continuousOn.comp_continuous hcom (fun z => ⟨mem_univ _, z.2.2⟩)
  have hcG (j : κ) : Continuous (fun z : V × P => g j (z.1, z.2)) :=
    (hg j).continuousOn.comp_continuous hcom (fun z => ⟨mem_univ _, z.2.2⟩)
  have hgraph : IsClosed {z : P × V | z.2 ∈ K z.1} :=
    isClosed_graph_parametricFeasible hcH hcG
  have hcl : IsClosed (K p) := hgraph.preimage (continuous_const.prodMk continuous_id)
  constructor
  · refine subset_antisymm (Multifunction.innerLimit_subset hcl) ?_
    intro x hx ε hε
    have hm : (univ ×ˢ P : Set (V × X)) ∈ 𝓝 (x, (p : X)) :=
      (isOpen_univ.prod hP).mem_nhds ⟨mem_univ _, p.2⟩
    have hi := mem_innerLimit_of_isMFCQPoint
      (fun i => (hh i).contDiffAt hm) (fun j => (hg j).contDiffAt hm) (hM x hx)
    exact (continuous_subtypeVal.continuousAt.tendsto).eventually (hi ε hε)
  · change {y : V | (p, y) ∈ closure {z : P × V | z.2 ∈ K z.1}} = K p
    rw [hgraph.closure_eq]
    rfl

end Constrained
