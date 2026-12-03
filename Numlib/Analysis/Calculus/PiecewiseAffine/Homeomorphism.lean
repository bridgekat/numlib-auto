/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import Numlib.Topology.LocalHomeomorphism

/-!
# Inverting a bijective piecewise linear map

For an injective map a linear piece that is used on an open set is
invertible. These pieces still cover the domain after taking closures.
They supply properness and finitely many linear inverse pieces.
-/

open Set Filter Metric Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E}

omit [FiniteDimensional ℝ E] in
private theorem isPiecewiseAffine_of_linear (hf : IsPiecewiseLinear f) : IsPiecewiseAffine f := by
  classical
  obtain ⟨hcont, S, hpick⟩ := hf
  refine ⟨hcont, S.image (fun M ↦ M.toContinuousAffineMap), fun x ↦ ?_⟩
  obtain ⟨M, hM, he⟩ := hpick x
  exact ⟨M.toContinuousAffineMap, Finset.mem_image_of_mem _ hM, he⟩

/-- An injective piecewise linear map admits a representation by invertible pieces. -/
theorem IsPiecewiseLinear.exists_invertible_pieces (hf : IsPiecewiseLinear f)
    (hinj : Function.Injective f) :
    ∃ S : Finset (E →L[ℝ] E), (∀ M ∈ S, IsUnit M) ∧ ∀ x, ∃ M ∈ S, f x = M x := by
  classical
  obtain ⟨hcont, S, hpick⟩ := hf
  let A (M : S) := {x | f x = M.val x}
  have hClosed (M : S) : IsClosed (A M) := isClosed_eq hcont M.val.continuous
  have hcover : (⋃ M : S, A M) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨M, hM, he⟩ := hpick x
    exact mem_iUnion.mpr ⟨⟨M, hM⟩, he⟩
  have hDense := dense_iUnion_interior_of_closed hClosed hcover
  refine ⟨S.filter IsUnit, fun M hM ↦ (Finset.mem_filter.mp hM).2, fun x ↦ ?_⟩
  have hxl := hDense x
  rw [closure_iUnion_of_finite] at hxl
  obtain ⟨M, hM⟩ := mem_iUnion.mp hxl
  have hMx : x ∈ A M := by
    have hh := closure_mono (interior_subset : interior (A M) ⊆ A M) hM
    rwa [(hClosed M).closure_eq] at hh
  have hMunit : IsUnit M.val := by
    have hn : (interior (A M)).Nonempty := by
      by_contra hn
      simp only [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty, mem_empty_iff_false] at hM
    obtain ⟨y, hy⟩ := hn
    have hker (z : E) (hz : M.val z = 0) : z = 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      let t := r / (‖z‖ + 1)
      have ht : 0 < t := by positivity
      have ht' : t * ‖z‖ < r := by
        have hx := div_mul_cancel₀ r (show ‖z‖ + 1 ≠ 0 by positivity)
        change r / (‖z‖ + 1) * (‖z‖ + 1) = r at hx
        change r / (‖z‖ + 1) * ‖z‖ < r
        nlinarith
      have hmove : y + t • z ∈ interior (A M) := hball (mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        exact ht'))
      have hFy : f y = M.val y := interior_subset hy
      have hFmove : f (y + t • z) = M.val (y + t • z) := interior_subset hmove
      rw [map_add, map_smul, hz, smul_zero, add_zero, ← hFy] at hFmove
      have htz : t • z = 0 := add_left_cancel ((hinj hFmove).trans (add_zero y).symm)
      exact (smul_eq_zero.mp htz).resolve_left ht.ne'
    have hMinj : Function.Injective M.val := by
      intro u v huv
      exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hMinj, M.val.toLinearMap.injective_iff_surjective.mp hMinj⟩
  exact ⟨M.val, Finset.mem_filter.mpr ⟨M.2, hMunit⟩, hMx⟩

/-- An injective piecewise linear map in finite dimensions is proper. -/
theorem IsPiecewiseLinear.isProperMap_of_injective (hf : IsPiecewiseLinear f)
    (hinj : Function.Injective f) : IsProperMap f := by
  classical
  obtain ⟨S, hunit, hS⟩ := hf.exists_invertible_pieces hinj
  let κ := ((S.sup fun A ↦ ‖Ring.inverse A‖₊ : ℝ≥0) : ℝ) + 1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hbound (x : E) : ‖x‖ ≤ κ * ‖f x‖ := by
    obtain ⟨M, hM, he⟩ := hS x
    obtain ⟨u, hu⟩ := hunit M hM
    let e := ContinuousLinearEquiv.ofUnit u
    have he' : e x = f x := by change (u : E →L[ℝ] E) x = f x; rw [hu, ← he]
    have hI : ‖(e.symm : E →L[ℝ] E)‖ ≤ κ := by
      have h := (show ‖Ring.inverse M‖₊ ≤ S.sup (fun A ↦ ‖Ring.inverse A‖₊) from
        Finset.le_sup (f := fun A : E →L[ℝ] E ↦ ‖Ring.inverse A‖₊) hM)
      have h' : ‖Ring.inverse M‖ ≤ ((S.sup fun A ↦ ‖Ring.inverse A‖₊ : ℝ≥0) : ℝ) := h
      rw [← hu, Ring.inverse_unit] at h'
      exact h'.trans (by dsimp [κ]; linarith)
    calc
      ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖e x‖ := (e.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ κ * ‖f x‖ := by
        rw [he']
        exact mul_le_mul_of_nonneg_right hI (norm_nonneg _)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.1, fun {T} hT ↦ ?_⟩
  obtain ⟨r, hr⟩ := hT.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : E ↦ x) T)
  have hsub : f ⁻¹' T ⊆ closedBall 0 (κ * r) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact (hbound x).trans (mul_le_mul_of_nonneg_left (hr (f x) hx) hκ.le)
  exact (isCompact_closedBall _ _).of_isClosed_subset (hT.isClosed.preimage hf.1) hsub

/-- A bijective piecewise linear map is a globally Lipschitz homeomorphism. -/
theorem IsPiecewiseLinear.isGloballyLipschitzHomeomorphism_iff_bijective
    (hf : IsPiecewiseLinear f) : IsGloballyLipschitzHomeomorphism f ↔ Function.Bijective f := by
  classical
  constructor
  · rintro ⟨e, he, _, _, _, _⟩
    exact he ▸ e.bijective
  · intro hb
    have hProper := hf.isProperMap_of_injective hb.1
    have hh := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨hf.1, hProper.isClosedMap, hb⟩
    let g := hh.homeomorph f
    obtain ⟨S, hunit, hS⟩ := hf.exists_invertible_pieces hb.1
    have hInv : IsPiecewiseLinear g.symm := by
      refine ⟨g.symm.continuous, S.image Ring.inverse, fun y ↦ ?_⟩
      obtain ⟨M, hM, he⟩ := hS (g.symm y)
      obtain ⟨u, hu⟩ := hunit M hM
      let e := ContinuousLinearEquiv.ofUnit u
      have hey : e (g.symm y) = y := by
        change (u : E →L[ℝ] E) (g.symm y) = y
        rw [hu, ← he]
        exact g.apply_symm_apply y
      refine ⟨Ring.inverse M, Finset.mem_image_of_mem _ hM, ?_⟩
      calc
        g.symm y = e.symm (e (g.symm y)) := (e.symm_apply_apply _).symm
        _ = e.symm y := congrArg e.symm hey
        _ = Ring.inverse M y := by rw [← hu, Ring.inverse_unit]; rfl
    obtain ⟨K, hK⟩ := (isPiecewiseAffine_of_linear hf).exists_lipschitzWith
    obtain ⟨L, hL⟩ := (isPiecewiseAffine_of_linear hInv).exists_lipschitzWith
    exact ⟨g, rfl, K, L, hK, hL⟩
