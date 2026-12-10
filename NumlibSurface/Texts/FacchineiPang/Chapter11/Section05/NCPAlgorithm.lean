/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.Endpoint
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm

/-!
# Potential reduction for nonlinear complementarity
-/

open Set Bornology Filter Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [Subsingleton Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "P" => V × V × Z
local notation "K" => nonnegOrthant ι
local notation "D" => domain ι Z

/-- The implicit field for the nonlinear complementarity problem, with
the free block trivial and the first output equal to the slack residual. -/
noncomputable def ncpInteriorField (F : V → V) (p : P) : W :=
  WithLp.toLp 2 (p.2.1 - F p.1, 0)

private theorem ncpInteriorField_derivative_mixedPZero {F : V → V} {p : P}
    (hF : DifferentiableAt ℝ F p.1)
    (hPSD : ∀ u : V, 0 ≤ ⟪fderiv ℝ F p.1 u, u⟫) :
    IsMixedPZero (firstBlock (fderiv ℝ (ncpInteriorField F) p).toLinearMap)
      (secondBlock (fderiv ℝ (ncpInteriorField F) p).toLinearMap)
      (freeBlock (fderiv ℝ (ncpInteriorField F) p).toLinearMap) := by
  let A := fderiv ℝ F p.1
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ V Z).symm
  let S := ContinuousLinearMap.fst ℝ V (V × Z)
  let T := (ContinuousLinearMap.fst ℝ V Z).comp (ContinuousLinearMap.snd ℝ V (V × Z))
  let L := f.toContinuousLinearMap.comp ((T - A.comp S).prod (0 : P →L[ℝ] Z))
  have hT : HasFDerivAt (fun q : P => q.2.1) T p := T.hasFDerivAt
  have hD : HasFDerivAt (ncpInteriorField F) L p := f.hasFDerivAt.comp p
    ((hT.sub (hF.hasFDerivAt.comp p S.hasFDerivAt)).prodMk (hasFDerivAt_const _ _))
  rw [hD.fderiv]
  constructor
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro u v z h uv
    have hv : WithLp.toLp 2 v = A (WithLp.toLp 2 u) := by
      have h' := congrArg (fun a : W => a.fst) h
      have hh : -A (WithLp.toLp 2 u) + WithLp.toLp 2 v = (0 : V) := by
        simpa [firstBlock, secondBlock, freeBlock, L, S, T, f] using h'
      exact eq_neg_of_add_eq_zero_right hh |>.trans (neg_neg _)
    have hsum : 0 ≤ ∑ i, u i * v i := by
      have hp := hPSD (WithLp.toLp 2 u)
      rw [← hv, real_inner_comm, inner_eq_sum_coordProduct] at hp
      exact hp
    by_contra! hn
    have hrow (j : ι) : u j * v j ≤ 0 := by
      by_cases hj : u j ≠ 0 ∨ v j ≠ 0
      · exact (hn j hj).le
      · exact (mul_eq_zero.mpr (by tauto : u j = 0 ∨ v j = 0)).le
    have hex : ∃ j, u j ≠ 0 ∨ v j ≠ 0 := by
      by_contra! hno
      exact uv (Prod.ext (funext fun j => (hno j).1) (funext fun j => (hno j).2))
    obtain ⟨j, hj⟩ := hex
    have ht := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hrow i)
      ⟨j, Finset.mem_univ j, hn j hj⟩
    simp only [Finset.sum_const_zero] at ht
    exact ht.not_ge hsum

/-- The NCP specialization meets the continuity and mixed P₀ Jacobian
conditions for both potential-reduction methods. -/
theorem ncpInteriorField_hypotheses {F : V → V}
    (hF : ContinuousOn F K) (hFd : ContDiffOn ℝ 1 F (interior K))
    (hm : IsMonotoneOperatorOn F (interior K)) :
    let H : P → W := ncpInteriorField F
    ContinuousOn H D ∧ ContDiffOn ℝ 1 H (interior D) ∧
      ∀ p ∈ interior D, IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap) := by
  let H : P → W := ncpInteriorField F
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ V Z).symm
  have hmap : MapsTo (Prod.fst : P → V) D K := fun _ hw => hw.1
  have hH : ContinuousOn H D := f.continuous.comp_continuousOn
    ((((continuous_fst.comp continuous_snd).continuousOn).sub
      (hF.comp continuous_fst.continuousOn hmap)).prodMk continuousOn_const)
  have hmapI : MapsTo (Prod.fst : P → V) (interior D) (interior K) :=
    fun _ hw => mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hw).1
  have hHd : ContDiffOn ℝ 1 H (interior D) := f.contDiff.comp_contDiffOn
    ((((contDiff_fst.comp contDiff_snd).contDiffOn).sub
      (hFd.comp contDiff_fst.contDiffOn hmapI)).prodMk
      contDiffOn_const)
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  have hPSD := (isMonotoneOperatorOn_iff_fderiv_nonneg isOpen_interior hconv.interior
    (hFd.differentiableOn (by norm_num))).mp hm
  have hP (w : P) (hw : w ∈ interior D) :
      IsMixedPZero (firstBlock (fderiv ℝ H w).toLinearMap)
        (secondBlock (fderiv ℝ H w).toLinearMap) (freeBlock (fderiv ℝ H w).toLinearMap) := by
    have hw₁ := mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hw).1
    exact ncpInteriorField_derivative_mixedPZero
      ((hFd.contDiffAt (isOpen_interior.mem_nhds hw₁)).differentiableAt_one) (hPSD _ hw₁)
  exact ⟨hH, hHd, hP⟩

set_option maxHeartbeats 650000 in
-- The zero-dimensional free block is represented in the general mixed algorithm.
/-- Corollary 11.5.6 of [facchinei2003finite]. A monotone strongly S
field gives a bounded potential-reduction trajectory and every
accumulation point solves nonlinear complementarity. -/
theorem corollary_11_5_6 [Nonempty ι] {F : V → V} {ζ γ : ℝ}
    (hF : ContinuousOn F K) (hFd : ContDiffOn ℝ 1 F (interior K))
    (hS : IsStronglyS F) (hm : IsMonotoneOperatorOn F (interior K))
    {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hAlg : algorithm_11_5_1 (ncpInteriorField F) ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal)) :
    let p := mixedIPCoordinates ∘ x
    let xy (k : ℕ) := ((p k).1, (p k).2.1)
    IsBounded (range xy) ∧
      ∀ (b : V × V) (φ : ℕ → ℕ), StrictMono φ → Tendsto (xy ∘ φ) atTop (𝓝 b) →
        b.1 ∈ K ∧ F b.1 ∈ K ∧ coordProduct b.1 (F b.1) = 0 := by
  let p : ℕ → P := mixedIPCoordinates ∘ x
  let xy (k : ℕ) := ((p k).1, (p k).2.1)
  let H : P → W := ncpInteriorField F
  let : FiniteDimensional ℝ Z := inferInstance
  obtain ⟨hH, hHd, hP⟩ := ncpInteriorField_hypotheses (Z := Z) hF hFd hm
  obtain ⟨_, hacc, _, hbound⟩ := theorem_11_5_2 hH hHd hP hAlg hσ
  let L : V × V →L[ℝ] P :=
    (ContinuousLinearMap.fst ℝ V V).prod
      ((ContinuousLinearMap.snd ℝ V V).prod (0 : (V × V) →L[ℝ] Z))
  let M : P →L[ℝ] V × V := (ContinuousLinearMap.fst ℝ V (V × Z)).prod
    ((ContinuousLinearMap.fst ℝ V Z).comp (ContinuousLinearMap.snd ℝ V (V × Z)))
  have hb : IsBounded (range p) := hbound fun η hη => by
    apply (L.lipschitzWith.isBounded_image (lemma_11_5_5 hF hS hm hη.le)).subset
    intro w hw
    obtain ⟨hp, hq⟩ := mem_interior_domain_iff.mp hw.1
    have hres : ‖w.2.1 - F w.1‖ ≤ η := (WithLp.norm_fst_le _ (H w)).trans hw.2.1
    exact ⟨(w.1, w.2.1), ⟨⟨mem_interior_nonnegOrthant_iff.mpr hp,
      mem_interior_nonnegOrthant_iff.mpr hq⟩, hres, hw.2.2⟩,
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
  refine ⟨?_, ?_⟩
  · change IsBounded (range (M ∘ p))
    rw [range_comp]
    exact M.lipschitzWith.isBounded_image hb
  · intro b φ hφ ht
    have heq (k : ℕ) : L ((xy ∘ φ) k) = (p ∘ φ) k := by
      change ((p (φ k)).1, (p (φ k)).2.1, (0 : Z)) = p (φ k)
      exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    have hpt : Tendsto (p ∘ φ) atTop (𝓝 (L b)) :=
      ((L.continuous.tendsto b).comp ht).congr heq
    obtain ⟨hdom, hprod, hz⟩ := hacc (L b) φ hφ hpt
    have he : b.2 = F b.1 := sub_eq_zero.mp (congrArg (fun u : W => u.fst) hz)
    exact ⟨hdom.1, he ▸ hdom.2.1, he ▸ hprod⟩

end FacchineiPang.Chapter11
