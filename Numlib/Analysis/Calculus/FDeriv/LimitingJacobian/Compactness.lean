/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Maps.Proper.Basic
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence

/-!
# Closed graph and compactness of limiting Jacobians
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U W : Set E}
  {a : E} {A : E →L[ℝ] F} {K : ℝ≥0}

private def differentiabilityGraph (f : E → F) (U : Set E) : Set (E × (E →L[ℝ] F)) :=
  {z | z.1 ∈ U ∧ DifferentiableAt ℝ f z.1 ∧ z.2 = fderiv ℝ f z.1}

/-- The graph of the limiting Jacobian is the closure of the graph at
classical differentiability points. -/
theorem isClosed_graph_limitingJacobianWithin :
    IsClosed {z : E × (E →L[ℝ] F) | z.2 ∈ limitingJacobianWithin f U z.1} := by
  have he : {z : E × (E →L[ℝ] F) | z.2 ∈ limitingJacobianWithin f U z.1} =
      closure (differentiabilityGraph f U) := by
    ext z
    constructor
    · rintro ⟨x, hx, hxa, hA⟩
      exact mem_closure_iff_seq_limit.mpr
        ⟨fun i ↦ (x i, fderiv ℝ f (x i)), fun i ↦ ⟨(hx i).1, (hx i).2, rfl⟩,
          by simpa only [← nhds_prod_eq, Prod.eta] using hxa.prodMk hA⟩
    · intro hz
      obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hz
      have hdiff (i : ℕ) : (x i).1 ∈ U ∧ DifferentiableAt ℝ f (x i).1 ∧
          (x i).2 = fderiv ℝ f (x i).1 := hx i
      exact ⟨fun i ↦ (x i).1, fun i ↦ ⟨(hdiff i).1, (hdiff i).2.1⟩, hlim.fst_nhds,
        hlim.snd_nhds.congr fun i ↦ (hdiff i).2.2⟩
  rw [he]
  exact isClosed_closure

/-- A local Lipschitz bound also bounds all limiting Jacobians at the base point. -/
theorem limitingJacobianWithin_subset_closedBall (hW : IsOpen W) (haW : a ∈ W)
    (hLip : LipschitzOnWith K f W) :
    limitingJacobianWithin f U a ⊆ closedBall 0 (K : ℝ) := by
  rintro A ⟨x, _, hlim, hA⟩
  have hx := hlim.eventually (hW.mem_nhds haW)
  refine isClosed_closedBall.mem_of_tendsto hA ?_
  filter_upwards [hx] with n hn
  exact mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitzOn ℝ (hW.mem_nhds hn) hLip)

/-- The limiting Jacobian of a locally Lipschitz function is compact in finite dimensions. -/
theorem isCompact_limitingJacobianWithin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hW : IsOpen W) (haW : a ∈ W) (hLip : LipschitzOnWith K f W) :
    IsCompact (limitingJacobianWithin f U a) := by
  have hclosed : IsClosed (limitingJacobianWithin f U a) :=
    isClosed_graph_limitingJacobianWithin.preimage (continuous_const.prodMk continuous_id)
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed
    (limitingJacobianWithin_subset_closedBall hW haW hLip)

/-- Upper semicontinuity of the limiting Jacobian at a locally Lipschitz point.
Every open superset of the value contains all neighboring values. -/
theorem limitingJacobianWithin_eventually_subset_of_isOpen
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {V : Set (E →L[ℝ] F)}
    (hW : IsOpen W) (haW : a ∈ W) (hLip : LipschitzOnWith K f W) (hV : IsOpen V)
    (hsubset : limitingJacobianWithin f U a ⊆ V) :
    ∀ᶠ y in 𝓝 a, limitingJacobianWithin f U y ⊆ V := by
  let C : Set (E →L[ℝ] F) := closedBall 0 (K : ℝ)
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S : Set (E × C) := {p | (p.2 : E →L[ℝ] F) ∈ limitingJacobianWithin f U p.1 ∧
    (p.2 : E →L[ℝ] F) ∉ V}
  have hS : IsClosed S :=
    (isClosed_graph_limitingJacobianWithin.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
      (hV.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  have hp : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S hS
  have ha : a ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨y, B⟩, hyB, hya⟩
    change y = a at hya
    subst y
    exact hyB.2 (hsubset hyB.1)
  filter_upwards [hW.mem_nhds haW, hp.isOpen_compl.mem_nhds ha] with y hy hy'
  intro B hB
  by_contra hn
  have hBC : B ∈ C := limitingJacobianWithin_subset_closedBall hW hy hLip hB
  exact hy' ⟨(y, ⟨B, hBC⟩), ⟨hB, hn⟩, rfl⟩
