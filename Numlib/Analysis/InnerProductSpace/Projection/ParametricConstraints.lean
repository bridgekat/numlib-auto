/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Parameter
import Numlib.Optimization.Constrained.ParametricFeasibility

/-!
# Projection onto parametric convex inequalities

A strict feasible point persists under parameter changes. Convex
combinations with that point approximate every feasible point by strict
ones, giving inner set convergence. Joint continuity gives outer
convergence, so the moving-set projection theorem applies.
-/

open Filter Set Metric Constrained
open scoped Topology ContDiff

section ConvexInequalities

variable {V X κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoMetricSpace X] [Finite κ]

/-- For jointly continuous convex inequalities, a strict feasible point at a
parameter gives joint continuity of the projection at every input there. -/
theorem continuousAt_bestApprox_parametricFeasible_of_strict
    {g : κ → V × X → ℝ} (hg : ∀ j, Continuous (g j))
    (hc : ∀ (p : X) (j : κ), ConvexOn ℝ univ (fun y => g j (y, p)))
    {p : X} {y : V} (hs : ∀ j, g j (y, p) < 0) :
    ∀ z : V,
      ContinuousAt (fun q : X × V => bestApprox {v | ∀ j, g j (v, q.1) ≤ 0} q.2) (p, z) := by
  let K (q : X) : Set V := {v | ∀ j, g j (v, q) ≤ 0}
  have hgraph : IsClosed {q : X × V | q.2 ∈ K q.1} := by
    have he : {q : X × V | q.2 ∈ K q.1} = ⋂ j, {q | g j q.swap ≤ 0} := by
      ext q
      simp only [mem_ofPred_eq, K, mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun j => isClosed_le ((hg j).comp continuous_swap) continuous_const
  have hcl (q : X) : IsClosed (K q) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  have hconv (q : X) : Convex ℝ (K q) := by
    intro u hu v hv a b ha hb hab j
    refine ((hc q j).2 (mem_univ u) (mem_univ v) ha hb hab).trans ?_
    simpa only [smul_eq_mul] using
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu j))
        (mul_nonpos_of_nonneg_of_nonpos hb (hv j))
  have hout : Multifunction.outerLimit K p = K p := by
    change {u | (p, u) ∈ closure {q : X × V | q.2 ∈ K q.1}} = K p
    rw [hgraph.closure_eq]
    rfl
  have hin : Multifunction.innerLimit K p = K p := by
    refine subset_antisymm (Multifunction.innerLimit_subset (hcl p)) ?_
    intro x hx ε hε
    have hxc : x ∈ closure (openSegment ℝ x y) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ x y)
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.mp hxc ε hε
    have hvstrict (j : κ) : g j (v, p) < 0 := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
      apply ((hc p j).2 (mem_univ x) (mem_univ y) ha.le hb.le hab).trans_lt
      simpa only [smul_eq_mul] using add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (hx j)) (mul_neg_of_pos_of_neg hb (hs j))
    have hvc (j : κ) : Continuous (fun q => g j (v, q)) :=
      (hg j).comp (continuous_const.prodMk continuous_id)
    have he : ∀ᶠ q in 𝓝 p, ∀ j, g j (v, q) < 0 :=
      eventually_all.mpr fun j => ((hvc j).tendsto p).eventually_lt_const (hvstrict j)
    exact he.mono fun _ hq => ⟨v, fun j => (hq j).le, by rwa [mem_ball, dist_comm]⟩
  exact ((eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hconv
    ⟨y, fun j => (hs j).le⟩).mpr ⟨hin, hout⟩).2

end ConvexInequalities

section MFCQ

variable {V X κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite κ]

/-- MFCQ at one feasible point gives a neighborhood of reference parameters
at which the projector is jointly continuous for every input, provided the
convex inequalities are jointly continuous on the parameter domain. -/
theorem exists_open_continuousAt_bestApprox_parametricFeasible_of_isMFCQPoint
    {P : Set X} {p : P} {x : V} {g : κ → V × X → ℝ}
    (hgc : ∀ j, ContinuousOn (g j) (univ ×ˢ P))
    (hcv : ∀ (q : P) (j : κ), ConvexOn ℝ univ (fun y => g j (y, q)))
    (hgd : ∀ j, ContDiffAt ℝ 1 (g j) (x, (p : X)))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, p)) x) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ∀ z : V,
      ContinuousAt (fun r : P × V => bestApprox {v | ∀ j, g j (v, r.1) ≤ 0} r.2) (q, z) := by
  have hgdiff (j : κ) : DifferentiableAt ℝ (fun y => g j (y, p)) x :=
    ((hgd j).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
  obtain ⟨hfeas, hlin, d, hde, hdg⟩ := isMFCQPoint_iff_direction.mp hM
  obtain ⟨γ, -, -, hγ⟩ :=
    exists_strict_feasible_arc hfeas (fun i => i.elim0) hgdiff hlin hde hdg
  obtain ⟨t, -, ht⟩ := hγ.exists
  let y := γ t
  let W : Set P := {q | ∀ j, g j (y, q) < 0}
  have hmap : Continuous (fun z : V × P => (z.1, (z.2 : X))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcont (j : κ) : Continuous (fun z : V × P => g j (z.1, z.2)) :=
    (hgc j).comp_continuous hmap (fun z => ⟨mem_univ _, z.2.2⟩)
  have hW : IsOpen W := by
    have he : W = ⋂ j, {q : P | g j (y, (q : X)) < 0} := by
      ext q
      simp only [W, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      ((hcont j).comp (continuous_const.prodMk continuous_id)) continuous_const
  exact ⟨W, hW, ht, fun q hq =>
    continuousAt_bestApprox_parametricFeasible_of_strict hcont hcv hq⟩

end MFCQ
