/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.ClarkeWeightedTuples

/-!
# The finite maximum rule for Clarke subgradients
-/

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimization

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} {a : E}

/-- The pointwise maximum of a nonempty finite family. -/
noncomputable def finitePointwiseMax (f : ι → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem le_finitePointwiseMax (i : ι) (x : E) :
    f i x ≤ finitePointwiseMax f x :=
  Finset.le_sup' (fun j => f j x) (Finset.mem_univ i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem exists_eq_finitePointwiseMax (x : E) :
    ∃ i, f i x = finitePointwiseMax f x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => f j x)
  exact ⟨i, hi.symm⟩

omit [InnerProductSpace ℝ E] in
private theorem exists_lipschitzOnWith_finitePointwiseMax
    (hf : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (f i) U) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (finitePointwiseMax f) U := by
  choose K U hU hLip using hf
  let W := {x : E | ∀ i, x ∈ U i}
  let L := Finset.univ.sup K
  refine ⟨L, W, eventually_all.mpr hU, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hbound (u v : E) (hu : u ∈ W) (hv : v ∈ W) :
      finitePointwiseMax f u - finitePointwiseMax f v ≤ (L : ℝ) * dist u v := by
    obtain ⟨i, hi⟩ := exists_eq_finitePointwiseMax (f := f) u
    rw [← hi]
    calc
      f i u - finitePointwiseMax f v ≤ f i u - f i v :=
        sub_le_sub_left (le_finitePointwiseMax i v) _
      _ ≤ dist (f i u) (f i v) := by rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ (K i : ℝ) * dist u v := (hLip i).dist_le_mul _ (hu i) _ (hv i)
      _ ≤ (L : ℝ) * dist u v := mul_le_mul_of_nonneg_right
        (Finset.le_sup (f := K) (Finset.mem_univ i)) dist_nonneg
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hbound x y hx hy, by simpa only [dist_comm y x] using hbound y x hy hx⟩

omit [InnerProductSpace ℝ E] in
private theorem eventually_active_finitePointwiseMax
    (hf : ∀ i, ContinuousAt (f i) a) :
    ∀ᶠ x in 𝓝 a, ∀ i, f i x = finitePointwiseMax f x → f i a = finitePointwiseMax f a := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_finitePointwiseMax (f := f) a
  apply eventually_all.mpr
  intro i
  by_cases hi : f i a = finitePointwiseMax f a
  · exact Eventually.of_forall fun _ _ => hi
  have hlt : f i a < f i₀ a := hi₀ ▸ (le_finitePointwiseMax i a).lt_of_ne hi
  exact ((hf i).eventually_lt (hf i₀) hlt).mono fun x hx he =>
    ((hx.trans_le (le_finitePointwiseMax i₀ x)).ne he).elim

/-- Directions of the finite maximum are bounded by any common strict
upper bound for the Clarke derivatives of its active branches. -/
theorem clarkeDerivative_finitePointwiseMax_le {d : E} {b : ℝ}
    (hf : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (f i) U)
    (hb : ∀ i, f i a = finitePointwiseMax f a → clarkeDerivative (f i) a d < b) :
    clarkeDerivative (finitePointwiseMax f) a d ≤ b := by
  obtain ⟨K, U, hU, hLip⟩ := exists_lipschitzOnWith_finitePointwiseMax hf
  choose Ki Ui hUi hLip_i using hf
  have hAct := eventually_active_finitePointwiseMax
    (fun i => (hLip_i i).continuousOn.continuousAt (hUi i))
  let l : Filter (E × ℝ) := 𝓝 a ×ˢ 𝓝[>] (0 : ℝ)
  have ht : Tendsto Prod.snd l (𝓝[>] (0 : ℝ)) := tendsto_snd
  have htp : Tendsto Prod.snd l (𝓝 (0 : ℝ)) := ht.mono_right nhdsWithin_le_nhds
  have hya : Tendsto Prod.fst l (𝓝 a) := tendsto_fst
  have hshift : Tendsto (fun p : E × ℝ => p.1 + p.2 • d) l (𝓝 a) := by
    simpa only [zero_smul, add_zero] using hya.add (htp.smul tendsto_const_nhds)
  have hsecs : ∀ᶠ p : E × ℝ in l, ∀ i, f i a = finitePointwiseMax f a →
      (f i (p.1 + p.2 • d) - f i p.1) / p.2 < b := by
    apply eventually_all.mpr
    intro i
    by_cases hi : f i a = finitePointwiseMax f a
    · exact (eventually_quotient_lt_of_clarkeDerivative_lt (hUi i) (hLip_i i) (hb i hi)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  apply clarkeDerivative_le_of_eventually_quotient_le hU hLip
  filter_upwards [hshift.eventually hAct, hsecs,
    ht.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with p hp hq hpos
  obtain ⟨i, hi⟩ := exists_eq_finitePointwiseMax (f := f) (p.1 + p.2 • d)
  rw [← hi]
  exact (div_le_div_of_nonneg_right
    (sub_le_sub_left (le_finitePointwiseMax i p.1) _) hpos.le).trans (hq i (hp i hi)).le

variable [FiniteDimensional ℝ E]

/-- The Clarke subgradient of a finite maximum is contained in the convex
hull of the active subgradients. Regularity of the active branches gives
equality. -/
theorem clarkeSubgradient_finitePointwiseMax
    (hf : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (f i) U) :
    let C := convexHull ℝ (⋃ i : {i // f i a = finitePointwiseMax f a}, clarkeSubgradient (f i) a)
    clarkeSubgradient (finitePointwiseMax f) a ⊆ C ∧
      ((∀ i, f i a = finitePointwiseMax f a → IsClarkeRegularAt (f i) a) →
        clarkeSubgradient (finitePointwiseMax f) a = C) := by
  classical
  let S := ⋃ i : {i // f i a = finitePointwiseMax f a}, clarkeSubgradient (f i) a
  let C := convexHull ℝ S
  choose K U hU hLip using hf
  have hf : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (f i) U :=
    fun i => ⟨K i, U i, hU i, hLip i⟩
  have hSpt : IsCompact S := by
    apply isCompact_iUnion
    intro i
    exact isCompact_clarkeSubgradient (hU i) (hLip i)
  have hCpt : IsCompact C := hSpt.convexHull
  have hSub : clarkeSubgradient (finitePointwiseMax f) a ⊆ C := by
    intro ξ hξ
    by_contra hn
    obtain ⟨L, c, hL, hsep⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) hCpt.isClosed hn
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    obtain ⟨d, hd⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    have hEval (v : E) : L v = ⟪v, d⟫ := by
      rw [← hd, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hb (i : ι) (hi : f i a = finitePointwiseMax f a) :
        clarkeDerivative (f i) a d < c := by
      obtain ⟨v, hv, he⟩ := exists_clarkeSubgradient_support (hU i) (hLip i) d
      have hmem : v ∈ S := mem_iUnion.mpr ⟨⟨i, hi⟩, hv⟩
      have hb := hL v (subset_convexHull ℝ S hmem)
      rwa [hEval, he] at hb
    have hbd := clarkeDerivative_finitePointwiseMax_le hf hb
    exact hsep.not_ge (by rw [hEval]; exact (hξ d).trans hbd)
  refine ⟨hSub, fun hr => le_antisymm hSub (convexHull_min ?_
    (convex_clarkeSubgradient (finitePointwiseMax f) a))⟩
  intro ξ hξ
  obtain ⟨i, hξi⟩ := mem_iUnion.mp hξ
  have hreg := hr i i.property
  obtain ⟨L, V, hV, hLipM⟩ := exists_lipschitzOnWith_finitePointwiseMax hf
  intro d
  by_contra! hn
  obtain ⟨b, hMb, hbξ⟩ := exists_between hn
  have hder := hasRightLineDerivAt_iff_tendsto.mp (hreg d)
  have hray : ∀ᶠ t in 𝓝[>] (0 : ℝ), b < (f i (a + t • d) - f i a) / t := by
    have hc : b < clarkeDerivative (f i) a d := hbξ.trans_le (hξi d)
    simpa only [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul] using
      hder.eventually (lt_mem_nhds hc)
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤
      (finitePointwiseMax f (a + t • d) - finitePointwiseMax f a) / t := by
    filter_upwards [hray, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht hpos
    have hle := le_finitePointwiseMax (f := f) (i : ι) (a + t • d)
    have hbase := i.property
    rw [← hbase]
    exact ht.le.trans (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hpos.le)
  exact hMb.not_ge (le_clarkeDerivative_of_eventually_base_quotient_ge hV hLipM hm)

end Optimization
