/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricBranch
import Numlib.Optimization.Constrained.LICQMultiplierReconstruction

/-!
# Smooth dependence of multipliers on primal and parameter variables
-/

open Constrained ContinuousLinearMap Filter Set Topology

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- The multiplier reconstruction in **Theorem 5.4.15(a)** of
[facchinei2003finite]. Under independent active gradients, the multipliers
on that block are the values of a C¹ function of the primal point and
parameter. Nearby inactive multipliers vanish. -/
theorem theorem_5_4_15_smooth_multiplier_reconstruction
    {g : ι → E × P → ℝ} {F : E × P → E} {q₀ : E × P} (J : Finset ι)
    (hF : ContDiffAt ℝ 1 F q₀) (hg : ∀ i, ContDiffAt ℝ 2 (g i) q₀)
    (hslack : ∀ i ∉ J, g i q₀ < 0)
    (hind : LinearIndependent ℝ (fun i : J => partialGradient (g i) q₀)) :
    ∃ l : E × P → EuclideanSpace ℝ J, ContDiffAt ℝ 1 l q₀ ∧
      ∀ᶠ q in 𝓝 q₀, ∀ ell : EuclideanSpace ℝ ι,
        (∀ i, ell i * g i q = 0) →
        (F q + ∑ i, ell i • partialGradient (g i) q = 0) →
        ((∀ i : J, l q i = ell i) ∧ ∀ i ∉ J, ell i = 0) := by
  classical
  let A (q : E × P) : EuclideanSpace ℝ J →L[ℝ] E :=
    ∑ i : J, (PiLp.proj 2 (fun _ : J => ℝ) i).smulRight (partialGradient (g i) q)
  have hA (q : E × P) (z : EuclideanSpace ℝ J) :
      A q z = ∑ i : J, z i • partialGradient (g i) q := by
    simp only [A, sum_apply, smulRight_apply, PiLp.proj_apply]
  have hAd : ContDiffAt ℝ 1 A q₀ := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_partialGradient_one (hg i)).continuousLinearMap_comp
      (smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E (PiLp.proj 2 (fun _ : J => ℝ) i))
  have hAi : Function.Injective (A q₀) := by
    intro z w he
    simp only [hA] at he
    have hz : ∑ i : J, (z i - w i) • partialGradient (g i) q₀ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hz i)
  obtain ⟨l, hld, hl⟩ := exists_contDiffAt_reconstruct_stationary_multiplier hF hAd hAi
  have ht : ∀ᶠ q in 𝓝 q₀, ∀ i ∉ J, g i q < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ J
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    · exact ((hg i).continuousAt.eventually_lt continuousAt_const (hslack i hi)).mono
        fun _ h _ => h
  refine ⟨l, hld, ?_⟩
  filter_upwards [hl, ht] with q hq hneg
  intro ell hcomp hstat
  have hz (i : ι) (hi : i ∉ J) := (mul_eq_zero.mp (hcomp i)).resolve_right (hneg i hi).ne
  refine ⟨?_, hz⟩
  let z : EuclideanSpace ℝ J := WithLp.toLp 2 (fun i : J => ell i)
  have hs : A q z = ∑ i, ell i • partialGradient (g i) q := by
    rw [hA]
    change (∑ i ∈ J.attach, ell i • partialGradient (g i) q) = _
    rw [Finset.sum_attach J (fun i => ell i • partialGradient (g i) q)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hz i hi])
  have he := hq z (by rw [hs]; exact hstat)
  intro i
  rw [he]

/-- Along an existing local piecewise C¹ primal solution branch, the
associated multiplier map restricted to the base active block is piecewise
C¹. This is the multiplier regularity portion of **Theorem 5.4.15(a)**
of [facchinei2003finite]. -/
theorem theorem_5_4_15_piecewiseC1_multiplier_of_primal_branch
    {g : ι → E × P → ℝ} {F : E × P → E} {p₀ : P} {u : P → E} {U : Set P}
    {α : Type*} [Finite α] {pieces : α → P → E} {ell : P → EuclideanSpace ℝ ι}
    (hU : IsOpen U) (hp₀ : p₀ ∈ U) (hu : IsPiecewiseC1WithOn u pieces U)
    (J : Finset ι) (hF : ContDiffAt ℝ 1 F (u p₀, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hslack : ∀ i ∉ J, g i (u p₀, p₀) < 0)
    (hind : LinearIndependent ℝ (fun i : J => partialGradient (g i) (u p₀, p₀)))
    (hbranch : ∀ᶠ p in 𝓝 p₀,
      (∀ i, ell p i * g i (u p, p) = 0) ∧
      F (u p, p) + ∑ i, ell p i • partialGradient (g i) (u p, p) = 0) :
    ∃ (V : Set P) (l : E × P → EuclideanSpace ℝ J), V ⊆ U ∧ IsOpen V ∧ p₀ ∈ V ∧
      IsPiecewiseC1WithOn (fun p => (WithLp.toLp 2 (fun i : J => ell p i) : EuclideanSpace ℝ J))
        (fun i : activePieces u pieces p₀ => fun p => l (pieces i p, p)) V := by
  obtain ⟨l, hd, hl⟩ := theorem_5_4_15_smooth_multiplier_reconstruction
    J hF hg hslack hind
  obtain ⟨W, hWU, hWo, hpW, hW⟩ := Constrained.IsPiecewiseC1WithOn.exists_comp_prod_near
    hU hp₀ hu hd
  have hQ : ContinuousAt (fun p => (u p, p)) p₀ :=
    ((hu.1.1 p₀ hp₀).continuousAt (hU.mem_nhds hp₀)).prodMk continuousAt_id
  let q (p : P) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun i : J => ell p i)
  have he : ∀ᶠ p in 𝓝 p₀, l (u p, p) = q p := by
    filter_upwards [hQ.tendsto.eventually hl, hbranch] with p hh hp
    exact PiLp.ext (hh (ell p) hp.1 hp.2).1
  let V := W ∩ interior {p | l (u p, p) = q p}
  have hVW : V ⊆ W := inter_subset_left
  have hEq (p : P) (hp : p ∈ V) : l (u p, p) = q p := interior_subset hp.2
  refine ⟨V, l, hVW.trans hWU, hWo.inter isOpen_interior,
    ⟨hpW, mem_interior_iff_mem_nhds.mpr he⟩, ?_⟩
  refine ⟨⟨(hW.1.1.mono hVW).congr (fun p hp => (hEq p hp).symm), ?_⟩,
    fun i => (hW.2 i).mono hVW⟩
  intro p hp
  obtain ⟨i, hi⟩ := hW.1.2 p (hVW hp)
  exact ⟨i, (hEq p hp).symm.trans hi⟩

end FacchineiPang.Chapter05
