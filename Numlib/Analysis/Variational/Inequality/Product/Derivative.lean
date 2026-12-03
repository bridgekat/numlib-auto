/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Derivatives of P₀ and uniformly P fields

Limits of difference quotients preserve lower bounds witnessed by one
of finitely many eligible blocks.
-/

open Filter Set
open scoped Topology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

omit [Fintype ι] in
private theorem eventually_add_smul_mem [Finite ι] {D : Set V} (hD : IsOpen D) {x : V}
    (hx : x ∈ D) (v : V) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ D := by
  let := Fintype.ofFinite ι
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ht.eventually (hD.mem_nhds hx)

omit [Fintype ι] in
private theorem exists_inner_ge_of_eventually_blockPairing_ge [Finite ι]
    {F : V → V} {A : V →L[ℝ] V} {x v : V} (hA : HasFDerivAt F A x)
    {s : Set ι} {c : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ i ∈ s, t ^ 2 * c ≤ blockPairing F (x + t • v) x i) :
    ∃ i ∈ s, c ≤ inner ℝ (A v i) (v i) := by
  let := Fintype.ofFinite ι
  let H (i : s) : Set V := {w | c ≤ inner ℝ (w i) (v i)}
  have hH : IsClosed (⋃ i, H i) :=
    isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      ((PiLp.continuous_apply 2 E i.val).inner continuous_const)
  have hlim := (hA.hasLineDerivAt (v := v)).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hmem : A v ∈ ⋃ i, H i := by
    apply hH.mem_of_tendsto hlim
    filter_upwards [h, hev] with t ht htpos
    obtain ⟨i, hi, hti⟩ := ht
    have ht0 : 0 < t := htpos
    have hdiff : (x + t • v) i - x i = t • v i := by
      rw [PiLp.add_apply, add_sub_cancel_left, PiLp.smul_apply]
    have hpair : blockPairing F (x + t • v) x i =
        t ^ 2 * inner ℝ (((t⁻¹ : ℝ) • (F (x + t • v) - F x)) i) (v i) := by
      rw [blockPairing, hdiff, PiLp.smul_apply, PiLp.sub_apply,
        real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [hpair] at hti
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, (mul_le_mul_iff_right₀ (pow_pos ht0 2)).mp hti⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact ⟨i, i.property, hi⟩

omit [Fintype ι] in
/-- The derivative of a P₀ field at a point of its open domain is a P₀ linear map. -/
theorem IsPZeroOn.hasFDerivAt [Finite ι] {F : V → V} {D : Set V} {A : V →L[ℝ] V}
    {x : V} (h : IsPZeroOn F D) (hD : IsOpen D) (hx : x ∈ D)
    (hA : HasFDerivAt F A x) : IsPZeroOn A univ := by
  intro u _ w _ huw
  let v := u - w
  have hv : v ≠ 0 := sub_ne_zero.mpr huw
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hloc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ i ∈ {i | v i ≠ 0}, t ^ 2 * 0 ≤ blockPairing F (x + t • v) x i := by
    filter_upwards [eventually_add_smul_mem hD hx v, hev] with t ht htpos
    have ht0 : 0 < t := htpos
    have hxt : x + t • v ≠ x := by
      intro he
      have hs : t • v = 0 := by simpa using congrArg (fun z => z - x) he
      exact (smul_ne_zero ht0.ne' hv) hs
    obtain ⟨i, hi, hti⟩ := h ht hx hxt
    refine ⟨i, ?_, by simpa using hti⟩
    intro hvi
    exact hi (by simp [PiLp.add_apply, PiLp.smul_apply, hvi])
  obtain ⟨i, hi, hvi⟩ := exists_inner_ge_of_eventually_blockPairing_ge hA hloc
  refine ⟨i, sub_ne_zero.mp hi, ?_⟩
  simpa only [v, A.map_sub, PiLp.sub_apply, blockPairing] using hvi

/-- A uniform P constant on an open domain is also a lower bound for every derivative. -/
theorem IsUniformlyPOn.hasFDerivAt {F : V → V} {D : Set V}
    (h : IsUniformlyPOn F D) (hD : IsOpen D) :
    ∃ μ > (0 : ℝ), ∀ ⦃x : V⦄, x ∈ D → ∀ ⦃A : V →L[ℝ] V⦄, HasFDerivAt F A x →
      ∀ v : V, ∃ i, μ * ‖v‖ ^ 2 ≤ inner ℝ (A v i) (v i) := by
  obtain ⟨μ, hμ, h⟩ := h
  refine ⟨μ, hμ, fun x hx A hA v => ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hloc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ i ∈ (univ : Set ι), t ^ 2 * (μ * ‖v‖ ^ 2) ≤ blockPairing F (x + t • v) x i := by
    filter_upwards [eventually_add_smul_mem hD hx v, hev] with t ht htpos
    have ht0 : 0 < t := htpos
    obtain ⟨i, hi⟩ := h ht hx
    refine ⟨i, mem_univ _, ?_⟩
    have hd : x + t • v - x = t • v := by abel
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hi
    rwa [show t ^ 2 * (μ * ‖v‖ ^ 2) = μ * (t ^ 2 * ‖v‖ ^ 2) by ring]
  obtain ⟨i, _, hi⟩ := exists_inner_ge_of_eventually_blockPairing_ge hA hloc
  exact ⟨i, hi⟩

end ProductVI
