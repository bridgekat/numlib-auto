/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Embedding.EmbeddingDomain
import Numlib.MeasureTheory.Function.ContinuousOnClosure
/-!
# Sobolev extension at a contact between disjoint open components

The indicator of a component has zero weak derivative on the union. In the plane, an extension in
$W^{1,4}$ would yield a continuous representative up to each component closure, forcing conflicting
values at a contact point.
-/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)

local instance : Fact (1 ≤ ((4 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Disjoint bounded open pieces whose closures meet fail the planar
$W^{1,4}$ extension property. The indicator of one piece has zero weak
derivative on the union and admits no continuous representative across
the contact point. -/
theorem not_isSobolevExtensionDomain_four_of_disjoint_contact {A B : Opens V}
    (hAB : Disjoint (A : Set V) (B : Set V))
    (hb : Bornology.IsBounded ((A : Set V) ∪ (B : Set V)))
    (hcontact : (closure (A : Set V) ∩ closure (B : Set V)).Nonempty) :
    ¬ IsSobolevExtensionDomain 2 ((4 : NNReal) : ℝ≥0∞) (A ⊔ B) := by
  classical
  intro hExt
  let D := A ⊔ B
  let f : V → ℝ := (A : Set V).indicator (fun _ => 1)
  have hA : EqOn f (fun _ => 1) A := fun _ hx => indicator_of_mem hx _
  have hB : EqOn f (fun _ => 0) B := fun _ hx =>
    indicator_of_notMem (fun ha => disjoint_left.mp hAB ha hx) _
  let : IsFiniteMeasure (volume.restrict (D : Set V)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp : 1 ≤ ((4 : NNReal) : ℝ≥0∞) := by norm_num
  have hf : MemLp f ((4 : NNReal) : ℝ≥0∞) (volume.restrict (D : Set V)) :=
    (memLp_const (1 : ℝ)).indicator A.isOpen.measurableSet.nullMeasurableSet
  have hderiv : ∀ x ∈ (D : Set V), HasFDerivAt f (0 : V →L[ℝ] ℝ) x := by
    intro x hx
    change x ∈ (A : Set V) ∪ (B : Set V) at hx
    rcases hx with hx | hx
    · exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
        ((show ∀ᶠ y in nhds x, y ∈ (A : Set V) from A.isOpen.mem_nhds hx).mono fun _ hy => hA hy)
    · exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        ((show ∀ᶠ y in nhds x, y ∈ (B : Set V) from B.isOpen.mem_nhds hx).mono fun _ hy => hB hy)
  have hw : HasWeakFDerivOn f (0 : V → V →L[ℝ] ℝ) D volume :=
    hasWeakFDerivOn_of_hasFDerivAt (hf.locallyIntegrableOn hp)
      ((MemLp.zero : MemLp (0 : V → V →L[ℝ] ℝ) ((4 : NNReal) : ℝ≥0∞) _).locallyIntegrableOn hp)
      hderiv
  have hmem : MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      f 1 ((4 : NNReal) : ℝ≥0∞) D volume := by
    refine SobolevEuclidean.memSobolevMultiIndex_one_of_forall hf
      (G := fun _ _ => 0) (fun _ => MemLp.zero') (fun j => ?_)
    simpa using hw.lineDeriv ![EuclideanSpace.single j (1 : ℝ)]
  obtain ⟨u, hu⟩ := hmem.exists_sobolevMultiIndex
  obtain ⟨_, hrep⟩ := SobolevEuclidean.exists_continuousOn_closure_holderWith_ae_eq
    hExt (by norm_num : (2 : NNReal) < 4)
  obtain ⟨v, hvc, hv, _, _⟩ := hrep u
  have huv := hv.symm.trans hu
  have hAD : (A : Set V) ⊆ (D : Set V) := show A ≤ D from le_sup_left
  have hBD : (B : Set V) ⊆ (D : Set V) := show B ≤ D from le_sup_right
  have hvA : v =ᵐ[volume.restrict (A : Set V)] f :=
    ae_restrict_of_ae_restrict_of_subset hAD huv
  have hvB : v =ᵐ[volume.restrict (B : Set V)] f :=
    ae_restrict_of_ae_restrict_of_subset hBD huv
  have hevA : v =ᵐ[volume.restrict (A : Set V)] (fun _ => 1) :=
    hvA.trans ((ae_restrict_mem A.isOpen.measurableSet).mono fun _ hx => hA hx)
  have hevB : v =ᵐ[volume.restrict (B : Set V)] (fun _ => 0) :=
    hvB.trans ((ae_restrict_mem B.isOpen.measurableSet).mono fun _ hx => hB hx)
  obtain ⟨x, hxA, hxB⟩ := hcontact
  have h₁ := hvc.continuousOn.eqOn_closure_of_ae_eq A.isOpen continuousOn_const hevA hxA
  have h₀ := hvc.continuousOn.eqOn_closure_of_ae_eq B.isOpen continuousOn_const hevB hxB
  exact one_ne_zero (h₁.symm.trans h₀)

/-- A corner contact between two disjoint bounded open pieces obstructs
Sobolev extension for all exponents on their union. -/
theorem not_isSobolevExtensionDomainAll_of_disjoint_contact {A B : Opens V}
    (hAB : Disjoint (A : Set V) (B : Set V))
    (hb : Bornology.IsBounded ((A : Set V) ∪ (B : Set V)))
    (hcontact : (closure (A : Set V) ∩ closure (B : Set V)).Nonempty) :
    ¬ IsSobolevExtensionDomainAll 2 (A ⊔ B) := by
  intro hExt
  exact not_isSobolevExtensionDomain_four_of_disjoint_contact hAB hb hcontact
    (hExt.isSobolevExtensionDomain ((4 : NNReal) : ℝ≥0∞))

end
