/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.UniformApproximation
import Numlib.Topology.LocalHomeomorphism.UniformInverse

/-!
# Section 8.1. Uniform Newton approximation and global homeomorphisms
-/

open Filter Metric Set Topology

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E]

/-- **Definition 8.1.1** of [facchinei2003finite]. The radius, inverse
bound, and first-order remainder are uniform over the base points. -/
abbrev definition_8_1_1 (G : E → E) (A : E → Set (E → E)) (Ω : Set E) : Prop :=
  Newton.UniformNonsingularApproximationOn G A Ω

/-- The strong version of Definition 8.1.1 requires a uniform quadratic
remainder in the same model charts. -/
abbrev definition_8_1_1_strong (G : E → E) (A : E → Set (E → E)) (Ω : Set E) : Prop :=
  Newton.UniformNonsingularStrongApproximationOn G A Ω

/-- **Definition 8.1.2** of [facchinei2003finite]. An incomplete lift of
the specified path has an endpoint in the domain that lifts the endpoint value. -/
def definition_8_1_2 (G : E → E) (Ω : Set E) (q : ℝ → E) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ → E,
    ContinuousOn p (Ico 0 t) → MapsTo p (Ico 0 t) Ω →
      EqOn (G ∘ p) q (Ico 0 t) →
      ∃ a ∈ Ω, Tendsto p (𝓝[Ico 0 t] t) (𝓝 a) ∧ G a = q t

/-- The continuation direction of **Proposition 8.1.3(c)** of
[facchinei2003finite]. Inverse composition extends every lift of a
continuous path when the mapping is a global homeomorphism on the domain. -/
theorem proposition_8_1_3_c_continuation {G : E → E} {Ω : Set E}
    (e : Ω ≃ₜ E) (he : ∀ x : Ω, e x = G x) {q : ℝ → E}
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) :
    definition_8_1_2 G Ω q := by
  intro t ht p _ hp hpq
  let a := e.symm (q t)
  refine ⟨a, a.property, ?_, (he a).symm.trans (e.apply_symm_apply _)⟩
  have hq' : Tendsto q (𝓝[Ico 0 t] t) (𝓝 (q t)) :=
    (hq t ⟨ht.1.le, ht.2⟩).tendsto.mono_left
      (nhdsWithin_mono _ (fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩))
  have hlim : Tendsto (fun s ↦ (e.symm (q s) : E)) (𝓝[Ico 0 t] t) (𝓝 (a : E)) :=
    (continuous_subtype_val.comp e.symm.continuous).continuousAt.tendsto.comp hq'
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : e ⟨p s, hp hs⟩ = q s := (he _).trans (hpq hs)
  exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm)

/-- **Theorem 8.1.4** of [facchinei2003finite]. A continuous mapping with a
nonsingular uniform Newton approximation is a global homeomorphism. -/
theorem theorem_8_1_4 [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : E → E}
    {A : E → Set (E → E)} (hG : Continuous G)
    (hA : definition_8_1_1 G A (univ : Set E)) :
    IsHomeomorph G := by
  let : LocallyPathConnectedSpace E :=
    LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball)
      fun _ _ hr ↦ Metric.isPathConnected_ball hr
  obtain ⟨r, hr, L, hL, hanti, hball⟩ := hA.uniform_local_inverse hG
  apply IsCoveringMap.isHomeomorph_of_simplyConnected
  exact isCoveringMap_of_uniform_local_inverse hG hr hL hanti hball

end FacchineiPang.Chapter08
