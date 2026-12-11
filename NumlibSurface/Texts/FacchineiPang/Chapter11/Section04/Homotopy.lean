/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Differentiable

/-!
# Perturbed implicit complementarity and path lifting
-/

open Set Filter Bornology
open Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z
local notation "T" => target ι (V × Z)

/-- Setting the product vector to zero in Equation (11.4.8) gives the
implicit mixed complementarity solution conditions. -/
theorem equation_11_4_8_zero_iff {H : E → V × Z} {p : E} :
    equation_11_4_8 H 0 p ↔ IsImplicitSolution (nonnegOrthant ι) H p.1 p.2.1 p.2.2 := by
  change (p ∈ D ∧ coordProduct p.1 p.2.1 = 0 ∧ H p = 0) ↔
    H (p.1, p.2.1, p.2.2) = 0 ∧ IsNonlinearSolution (fun _ => p.2.1) p.1
  rw [isNonlinearSolution_iff]
  constructor
  · rintro ⟨hd, hprod, hH⟩
    exact ⟨hH, fun i => ⟨hd.1 i, hd.2.1 i, congrArg (fun z : V => z i) hprod⟩⟩
  · rintro ⟨hH, h⟩
    exact ⟨⟨fun i => (h i).1, fun i => (h i).2.1, mem_univ _⟩,
      PiLp.ext fun i => (h i).2.2, hH⟩

variable [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The homotopy following Equation (11.4.8) in [facchinei2003finite].
A positive target path has a unique positive lift at each parameter.
The lift is bounded, and its limits as the parameter tends to zero solve
the perturbed problem at the endpoint. -/
theorem equation_11_4_8_path {H : E → V × Z} (h : ImplicitInteriorPointConclusion H)
    (hH : ContinuousOn H D) (hCC : IsComplementarilyCoercive H)
    {r : ℝ → V} {s : ℝ → V × Z}
    (hr : ContinuousOn r (Icc 0 1)) (hs : ContinuousOn s (Icc 0 1))
    (hr0 : MapsTo r (Icc 0 1) (nonnegOrthant ι))
    (hrpos : MapsTo r (Ioc 0 1) (interior (nonnegOrthant ι))) (hs0 : s 0 = 0) :
    ∃ u : Ioc (0 : ℝ) 1 → E, Continuous u ∧
      (∀ t, u t ∈ interior D ∧ interiorMap H (u t) = (r t, s t) ∧
        ∀ p ∈ interior D, interiorMap H p = (r t, s t) → p = u t) ∧
      IsBounded (range u) ∧
      (∀ (t : ℕ → Ioc (0 : ℝ) 1) {p : E},
        Tendsto (fun k => (t k : ℝ)) atTop (𝓝 0) →
        Tendsto (u ∘ t) atTop (𝓝 p) → equation_11_4_8 H (r 0) p) := by
  obtain ⟨e, he⟩ := h.homeomorphism
  let q (t : Ioc (0 : ℝ) 1) : ↥(interior T) := ⟨(r t, s t),
    mem_interior_target_iff.mpr (mem_interior_nonnegOrthant_iff.mp (hrpos t.2))⟩
  let v (t : Ioc (0 : ℝ) 1) := e.symm (q t)
  let u (t : Ioc (0 : ℝ) 1) : E := (v t).1
  have hq : Continuous q :=
    (((hr.prodMk hs).mono Ioc_subset_Icc_self).domRestrict).subtype_mk _
  have hu := continuous_subtype_val.comp (e.symm.continuous.comp hq)
  have heq (t : Ioc (0 : ℝ) 1) : interiorMap H (u t) = (r t, s t) :=
    (he (v t)).symm.trans (congrArg Subtype.val (e.apply_symm_apply (q t)))
  refine ⟨u, hu, fun t => ⟨(v t).2, heq t, ?_⟩, ?_, ?_⟩
  · intro p hp hmp
    have hv : (⟨p, hp⟩ : ↥(interior D)) = v t := e.injective
      (Subtype.ext ((he ⟨p, hp⟩).trans (hmp.trans (heq t).symm) |>.trans (he (v t)).symm))
    exact congrArg Subtype.val hv
  · let K := (fun t => (r t, s t)) '' Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hr.prodMk hs)
    have hsubset : K ⊆ T := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hr0 ht, mem_univ _⟩
    have hp := hCC.isProperOver hH K hsubset hK
    apply (hp.image continuous_subtype_val).isBounded.subset
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨u t, interior_subset (v t).2⟩, ?_, rfl⟩
    exact ⟨(t : ℝ), Ioc_subset_Icc_self t.2, (heq t).symm⟩
  · intro t p ht hp
    have hmem : ∀ᶠ k in atTop, (u ∘ t) k ∈ D :=
      Eventually.of_forall fun k => interior_subset (v (t k)).2
    have hpD := isClosed_domain.mem_of_tendsto hp hmem
    have hArg := tendsto_nhdsWithin_iff.mpr ⟨hp, hmem⟩
    have hCA : Tendsto (interiorMap H) (𝓝[D] p) (𝓝 (interiorMap H p)) :=
      continuousOn_interiorMap hH p hpD
    have hA := hCA.comp hArg
    have htime : Tendsto (fun k => (t k : ℝ)) atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,
        Eventually.of_forall fun k => Ioc_subset_Icc_self (t k).2⟩
    have hCB : Tendsto (fun t => (r t, s t)) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (r 0, s 0)) :=
      (hr.prodMk hs) 0 ⟨le_rfl, zero_le_one⟩
    have hB := hCB.comp htime
    have hB' : Tendsto (fun k => interiorMap H ((u ∘ t) k)) atTop (𝓝 (r 0, s 0)) :=
      hB.congr (fun k => (heq (t k)).symm)
    have hEnd := tendsto_nhds_unique hA hB'
    rw [hs0] at hEnd
    exact ⟨hpD, congrArg Prod.fst hEnd, congrArg Prod.snd hEnd⟩

end FacchineiPang.Chapter11
