/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Baire.Lemmas
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection

/-!
# Limiting Jacobians of piecewise smooth maps

The limiting Jacobian is the set of limits of nearby classical
Jacobians at differentiability points. For piecewise smooth maps it
is the finite set of Jacobians of locally effective pieces.
-/

open Set Filter Metric Topology
open scoped NNReal

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {P : ι → E → F} {U : Set E} {a : E}

/-- The B-subdifferential consists of limits of classical Jacobians of points in the domain. -/
def limitingJacobianWithin (f : E → F) (U : Set E) (a : E) : Set (E →L[ℝ] F) :=
  {A | ∃ x : ℕ → E, (∀ k, x k ∈ U ∧ DifferentiableAt ℝ f (x k)) ∧
    Tendsto x atTop (𝓝 a) ∧ Tendsto (fun k ↦ fderiv ℝ f (x k)) atTop (𝓝 A)}

/-- A locally effective piece is active on open sets arbitrarily near the point. -/
def locallyEffectivePieces (f : E → F) (P : ι → E → F) (U : Set E) (a : E) : Set ι :=
  {i | a ∈ closure (interior {x | x ∈ U ∧ i ∈ activePieces f P x})}

section LinearSelection

variable [Finite ι]

/-- A continuous linear map that selects from finitely many continuous linear maps
is one of the maps. -/
theorem ContinuousLinearMap.exists_eq_of_finiteSelection
    {A : E →L[ℝ] F} {B : ι → E →L[ℝ] F}
    (h : ∀ x : E, ∃ i, A x = B i x) : ∃ i, A = B i := by
  classical
  let := Fintype.ofFinite ι
  let S := Finset.univ.image (fun i ↦ (B i).toContinuousAffineMap)
  have hmem : A.toContinuousAffineMap ∈ S :=
    A.toContinuousAffineMap.mem_finset_of_eqOn_open isOpen_univ ⟨0, mem_univ _⟩
      (fun x _ ↦ by
        obtain ⟨i, hi⟩ := h x
        exact ⟨(B i).toContinuousAffineMap, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, ContinuousLinearMap.ext fun x ↦
    congrArg (fun M : E →ᴬ[ℝ] F ↦ M x) hi.symm⟩

/-- At a Fréchet differentiability point, the derivative of a piecewise smooth map
is the derivative of one of its specified pieces. -/
theorem IsPiecewiseC1WithOn.exists_eq_fderiv (hf : IsPiecewiseC1WithOn f P U)
    (hU : IsOpen U) (ha : a ∈ U) (hfa : DifferentiableAt ℝ f a) :
    ∃ i, fderiv ℝ f a = fderiv ℝ (P i) a := by
  have hPi (i : ι) : HasFDerivAt (P i) (fderiv ℝ (P i) a) a :=
    ((hf.2 i a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  refine ContinuousLinearMap.exists_eq_of_finiteSelection fun d ↦ ?_
  obtain ⟨i, _, hi⟩ := hf.1.exists_hasRightLineDerivAt hU ha (fun i ↦ (hf.2 i).continuousOn) hPi d
  have he := HasDerivWithinAt.derivWithin hi (uniqueDiffWithinAt_Ici 0)
  have hF := hfa.hasFDerivAt.hasRightLineDerivAt d
  exact ⟨i, (HasDerivWithinAt.derivWithin hF (uniqueDiffWithinAt_Ici 0)).symm.trans he⟩

end LinearSelection

section Effective

variable [Finite ι]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Finite ι] in
private theorem active_eqSet_closed {i : ι} (hf : ContinuousOn f U) (hp : ContinuousOn (P i) U) :
    IsClosed ({x : U | f x = P i x}) := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hp
  exact isClosed_eq hf hp

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Finite ι] in
/-- Locally effective pieces agree with the value of the selection at the base point. -/
theorem IsFiniteSelectionOn.locallyEffectivePieces_subset_activePieces
    (hf : IsFiniteSelectionOn f P U) (hp : ∀ i, ContinuousOn (P i) U) (ha : a ∈ U) :
    locallyEffectivePieces f P U a ⊆ activePieces f P a := by
  intro i hi
  let A := {x : U | f x = P i x}
  have hA : IsClosed A := active_eqSet_closed hf.1 (hp i)
  have hsub : interior {x | x ∈ U ∧ i ∈ activePieces f P x} ⊆ Subtype.val '' A := by
    intro x hx
    obtain ⟨hxU, hxi⟩ := interior_subset hx
    exact ⟨⟨x, hxU⟩, hxi, rfl⟩
  have hcl : (⟨a, ha⟩ : U) ∈ closure A :=
    closure_subtype.mpr (closure_mono hsub hi)
  rw [hA.closure_eq] at hcl
  exact hcl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The closures of the open active sets still cover the domain. -/
theorem IsFiniteSelectionOn.locallyEffectivePieces_nonempty [BaireSpace E]
    (hf : IsFiniteSelectionOn f P U) (hU : IsOpen U)
    (hp : ∀ i, ContinuousOn (P i) U) (ha : a ∈ U) :
    (locallyEffectivePieces f P U a).Nonempty := by
  let := hU.baireSpace
  let A (i : ι) := {x : U | f x = P i x}
  have hA (i : ι) : IsClosed (A i) := active_eqSet_closed hf.1 (hp i)
  have hcover : (⋃ i, A i) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := hf.2 x x.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hDense := dense_iUnion_interior_of_closed hA hcover
  have ha' := hDense (⟨a, ha⟩ : U)
  rw [closure_iUnion_of_finite] at ha'
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha'
  have hsub : Subtype.val '' interior (A i) ⊆
      interior {x | x ∈ U ∧ i ∈ activePieces f P x} := by
    refine (hU.isOpenMap_subtypeVal _ isOpen_interior).subset_interior_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ A i := interior_subset hx
    exact ⟨x.2, hx'⟩
  exact ⟨i, closure_mono hsub (closure_subtype.mp hi)⟩

/-- Near the base point, the locally effective pieces suffice to represent the function. -/
theorem IsPiecewiseC1WithOn.exists_effective_selection [BaireSpace E]
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ a ∈ V ∧
      IsPiecewiseC1WithOn f (fun i : locallyEffectivePieces f P U a ↦ P i) V := by
  have hp (i : ι) : ContinuousOn (P i) U := (hf.2 i).continuousOn
  have hloc : ∀ᶠ x in 𝓝 a, locallyEffectivePieces f P U x ⊆ locallyEffectivePieces f P U a := by
    change ∀ᶠ x in 𝓝 a, ∀ i, x ∈ closure (interior {z | z ∈ U ∧ i ∈ activePieces f P z}) →
      a ∈ closure (interior {z | z ∈ U ∧ i ∈ activePieces f P z})
    refine Filter.eventually_all.mpr fun i ↦ ?_
    let S := closure (interior {z | z ∈ U ∧ i ∈ activePieces f P z})
    by_cases hi : a ∈ S
    · exact Eventually.of_forall fun _ _ ↦ hi
    · have hn : ∀ᶠ x in 𝓝 a, x ∈ Sᶜ := isClosed_closure.isOpen_compl.mem_nhds hi
      exact hn.mono fun _ h hx ↦ (h hx).elim
  let V := ball a 1 ∩ (U ∩ interior {x | locallyEffectivePieces f P U x ⊆
    locallyEffectivePieces f P U a})
  have hV : IsOpen V := isOpen_ball.inter (hU.inter isOpen_interior)
  have haV : a ∈ V := ⟨mem_ball_self one_pos, ha, mem_interior_iff_mem_nhds.mpr hloc⟩
  have hVU : V ⊆ U := inter_subset_right.trans inter_subset_left
  refine ⟨V, hVU, hV, haV, ⟨hf.1.1.mono hVU, ?_⟩, fun i ↦ (hf.2 i).mono hVU⟩
  intro x hx
  have hxU := hVU hx
  obtain ⟨i, hi⟩ := hf.1.locallyEffectivePieces_nonempty hU hp hxU
  have hsubset : locallyEffectivePieces f P U x ⊆ locallyEffectivePieces f P U a :=
    interior_subset hx.2.2
  exact ⟨⟨i, hsubset hi⟩, hf.1.locallyEffectivePieces_subset_activePieces hp hxU hi⟩

/-- For a piecewise smooth function the limiting Jacobian is precisely the set of
classical Jacobians of its locally effective pieces. -/
theorem IsPiecewiseC1WithOn.limitingJacobianWithin_eq [BaireSpace E]
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    limitingJacobianWithin f U a =
      (fun i ↦ fderiv ℝ (P i) a) '' locallyEffectivePieces f P U a := by
  obtain ⟨V, _, hV, haV, hfV⟩ := hf.exists_effective_selection hU ha
  have hcont (i : ι) : ContinuousAt (fderiv ℝ (P i)) a :=
    ((hf.2 i).continuousOn_fderiv_of_isOpen hU (by norm_num)).continuousAt (hU.mem_nhds ha)
  apply subset_antisymm
  · rintro A ⟨x, hd, hx, hlim⟩
    have he : ∀ᶠ k in atTop, ∃ i : locallyEffectivePieces f P U a,
        fderiv ℝ f (x k) = fderiv ℝ (P i) (x k) := by
      filter_upwards [hx.eventually (hV.mem_nhds haV)] with k hk
      exact hfV.exists_eq_fderiv hV hk (hd k).2
    obtain ⟨i, hi⟩ := Filter.frequently_exists.mp he.frequently
    refine ⟨i, i.2, ?_⟩
    exact (tendsto_nhds_unique_of_frequently_eq hlim ((hcont i).tendsto.comp hx) hi).symm
  · rintro A ⟨i, hi, rfl⟩
    let S := interior {x | x ∈ U ∧ i ∈ activePieces f P x}
    obtain ⟨x, hxS, hx⟩ := mem_closure_iff_seq_limit.mp (show a ∈ closure S from hi)
    have hEq (k : ℕ) : f =ᶠ[𝓝 (x k)] P i :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hxS k))
        (fun _ hz ↦ (interior_subset hz).2)
    have hd (k : ℕ) : DifferentiableAt ℝ f (x k) := by
      have hkU := (interior_subset (hxS k)).1
      have hp := ((hf.2 i (x k) hkU).contDiffAt (hU.mem_nhds hkU)).differentiableAt_one
      exact (hp.hasFDerivAt.congr_of_eventuallyEq (hEq k)).differentiableAt
    refine ⟨x, fun k ↦ ⟨(interior_subset (hxS k)).1, hd k⟩, hx, ?_⟩
    exact ((hcont i).tendsto.comp hx).congr fun k ↦ (hEq k).fderiv_eq.symm

/-- The limiting Jacobians of the Bouligand derivative are among the limiting
Jacobians of the original piecewise smooth map. -/
theorem IsPiecewiseC1WithOn.limitingJacobian_bouligandDerivative_subset [BaireSpace E]
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    limitingJacobianWithin (bouligandDerivative f a) univ 0 ⊆ limitingJacobianWithin f U a := by
  obtain ⟨V, _, hV, haV, hfV⟩ := hf.exists_effective_selection hU ha
  let J (i : locallyEffectivePieces f P U a) := fderiv ℝ (P i) a
  have hd (i : locallyEffectivePieces f P U a) : HasFDerivAt (P i) (J i) a :=
    ((hf.2 i a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt_one.hasFDerivAt
  obtain ⟨hB, hact⟩ := hfV.hasBouligandDerivativeAt (J := fun i _ ↦ J i) hV haV hd
  obtain ⟨K, W, hW, hKW⟩ := hB.1
  have hpiece : IsPiecewiseC1WithOn (bouligandDerivative f a)
      (fun i : locallyEffectivePieces f P U a ↦ (J i : E → F)) univ := by
    refine ⟨⟨(hB.lipschitzWith hW hKW).continuous.continuousOn, fun d _ ↦ ?_⟩,
      fun i ↦ (J i).contDiff.contDiffOn⟩
    obtain ⟨i, _, hi⟩ := hact d
    exact ⟨i, hi⟩
  rw [hf.limitingJacobianWithin_eq hU ha,
    hpiece.limitingJacobianWithin_eq isOpen_univ (mem_univ (0 : E))]
  rintro _ ⟨i, _, rfl⟩
  exact ⟨i, i.2, ((J i).hasFDerivAt (x := (0 : E))).fderiv.symm⟩

end Effective
