/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.Convex.Polyhedral.Quadratic
import Numlib.Analysis.InnerProductSpace.Energy

/-!
# Weak sharpness of convex quadratic programs

The linearization at an optimizer has exactly the same minimizers if and
only if the objective gap bounds the distance to the minimizers.
-/

open Set Metric ConvexAnalysis InnerProductSpace

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Weak sharp minima of an optimization problem in §6.4 of [facchinei2003finite]. -/
def IsWeakSharpMinima (f : E → ℝ) (K : Set E) : Prop :=
  ∃ u ∈ K, IsMinOn f K u ∧ ∃ L > (0 : ℝ), ∀ x ∈ K,
    infDist x {y ∈ K | IsMinOn f K y} ≤ L * (f x - f u)

private theorem quadratic_taylor (A : E →ₗ[ℝ] E) (p u v : E) :
    (inner ℝ (A v) v + inner ℝ p v) - (inner ℝ (A u) u + inner ℝ p u) =
      inner ℝ (p + (A + A.adjoint) u) (v - u) + inner ℝ (A (v - u)) (v - u) := by
  simp only [map_sub, LinearMap.add_apply, inner_add_left, inner_sub_left, inner_sub_right,
    A.adjoint_inner_left, real_inner_comm u (A v), real_inner_comm u (A u)]
  ring

private theorem quadratic_deriv (A : E →ₗ[ℝ] E) (p u : E) :
    HasFDerivAt (fun v => inner ℝ (A v) v + inner ℝ p v)
      (innerSL ℝ (p + (A + A.adjoint) u)) u := by
  refine (((A.toContinuousLinearMap.hasFDerivAt (x := u)).inner ℝ
    (hasFDerivAt_id u)).add (innerSL ℝ p).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.coe_id', id_eq,
    LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, LinearMap.add_apply,
    inner_add_left, A.adjoint_inner_left, real_inner_comm u (A v)]
  ring

set_option maxHeartbeats 2000000 in
-- Elaborate the derivative, affine-fiber estimate, and segment argument together.
/-- **Proposition 6.4.4** of [facchinei2003finite]. A bounded-below convex
quadratic on a nonempty polyhedron has weak sharp minima exactly when
at every optimizer its linearization has the same minimizers. An additive
constant in the objective cancels in the objective difference and derivative. -/
theorem proposition_6_4_4 {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (A : E →ₗ[ℝ] E) (p : E) (hA : ∀ v, 0 ≤ inner ℝ (A v) v)
    (hB : BddBelow ((fun x => inner ℝ (A x) x + inner ℝ p x) '' K)) :
    let f := fun x => inner ℝ (A x) x + inner ℝ p x
    IsWeakSharpMinima f K ↔
      ∀ u ∈ K, IsMinOn f K u →
        {x ∈ K | IsMinOn f K x} = {x ∈ K | inner ℝ (gradient f u) (x - u) ≤ 0} := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let f := fun x => inner ℝ (A x) x + inner ℝ p x
  let Q := fun v => inner ℝ (A v) v
  let T := A + A.adjoint
  let B (u : E) := innerSL ℝ (p + T u)
  let S := {x ∈ K | IsMinOn f K x}
  change IsWeakSharpMinima f K ↔ ∀ u ∈ K, IsMinOn f K u →
    S = {x ∈ K | inner ℝ (gradient f u) (x - u) ≤ 0}
  have htay (u v : E) : f v - f u = B u (v - u) + Q (v - u) := quadratic_taylor A p u v
  have hder (u : E) : HasFDerivAt f (B u) u := quadratic_deriv A p u
  have hgrad (u : E) : gradient f u = p + T u := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h : (toDual ℝ E (p + T u) : E →L[ℝ] ℝ) = B u := by
      ext v
      simp only [toDual_apply_apply, B, innerSL_apply_apply]
    rw [h]
    exact hder u
  have hcv : ConvexOn ℝ K f := by
    apply convexOn_of_add_lineDeriv_le hK.convex (f' := B)
    intro u _ v _
    linarith only [htay u v, hA (v - u)]
  have hvariation (u : E) (hu : u ∈ K) (hmu : IsMinOn f K u) (v : E) (hv : v ∈ K) :
      0 ≤ B u (v - u) :=
    (isMinOn_iff_forall_lineDeriv_nonneg hcv (fun w _ d => (hder w).hasLineDerivAt d) hu).mp
      hmu v hv
  have hsquad (x : E) : inner ℝ (T x) x = 2 * Q x := by
    simp only [T, Q, LinearMap.add_apply, inner_add_left, A.adjoint_inner_left,
      real_inner_comm x (A x)]
    ring
  have hT : T.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [T, LinearMap.add_apply, inner_add_left, inner_add_right,
        A.adjoint_inner_left, A.adjoint_inner_right, add_comm]
    · change 0 ≤ inner ℝ (T x) x
      rw [hsquad]
      exact mul_nonneg (by norm_num) (hA x)
  have hqzero {x : E} : Q x = 0 ↔ T x = 0 := by
    constructor
    · intro hx
      exact hT.apply_eq_zero_of_inner_eq_zero (by rw [hsquad, hx, mul_zero])
    · intro hx
      have he := hsquad x
      rw [hx, inner_zero_left] at he
      linarith only [he]
  have hmem (u : E) (hu : u ∈ K) (hmu : IsMinOn f K u) {x : E} (hx : x ∈ K) :
      x ∈ S ↔ B u (x - u) = 0 ∧ T (x - u) = 0 := by
    have hvalue : x ∈ S ↔ f x = f u := by
      refine ⟨fun h => le_antisymm (h.2 hu) (hmu hx), fun h => ⟨hx, ?_⟩⟩
      intro y hy
      rw [show f x = f u from h]
      exact hmu hy
    rw [hvalue]
    constructor
    · intro h
      have hv := hvariation u hu hmu x hx
      have hq := hA (x - u)
      exact ⟨by linarith only [htay u x, hv, hq, h],
        hqzero.mp (by linarith only [htay u x, hv, hq, h])⟩
    · rintro ⟨h₁, h₂⟩
      linarith only [htay u x, h₁, hqzero.mpr h₂]
  obtain ⟨u₀, hu₀, hmu₀⟩ : ∃ u ∈ K, IsMinOn f K u :=
    hK.exists_isMinOn_inner_linearMap_add hne A hA (innerSL ℝ p).toLinearMap hB
  constructor
  · rintro ⟨w, hw, hmw, L, hL, hsharp⟩ u hu hmu
    have huw : f u = f w := le_antisymm (hmu hw) (hmw hu)
    have hSclosed : IsClosed S := by
      have he : S = K ∩ {x | f x = f u} := by
        ext x
        exact ⟨fun h => ⟨h.1, le_antisymm (h.2 hu) (hmu h.1)⟩,
          fun h => ⟨h.1, fun y hy => h.2.trans_le (hmu hy)⟩⟩
      rw [he]
      exact hK.isClosed.inter (isClosed_eq (show Differentiable ℝ f from
        fun x => (hder x).differentiableAt).continuous continuous_const)
    have hSnonempty : S.Nonempty := ⟨u, hu, hmu⟩
    rw [hgrad]
    ext x
    change x ∈ S ↔ x ∈ K ∧ B u (x - u) ≤ 0
    refine ⟨fun hx => ⟨hx.1, ((hmem u hu hmu hx.1).mp hx).1.le⟩, ?_⟩
    rintro ⟨hx, hcritic⟩
    have hzero := le_antisymm hcritic (hvariation u hu hmu x hx)
    apply (hmem u hu hmu hx).mpr
    refine ⟨hzero, ?_⟩
    let d := x - u
    let N := ‖T.toContinuousLinearMap‖
    have hscale (t : ℝ) (ht : t ∈ Ioc 0 1) :
        ‖T d‖ ≤ N * L * t * Q d := by
      let v := u + t • d
      have hvK : v ∈ K := hK.convex.add_smul_sub_mem hu hx ⟨ht.1.le, ht.2⟩
      obtain ⟨y, hy, hdist⟩ := hSclosed.exists_infDist_eq_dist hSnonempty v
      have hsymm := ((hmem u hu hmu hy.1).mp hy).2
      have hsub : T (v - y) = t • T d := by
        have he : T y = T u := sub_eq_zero.mp (by simpa only [map_sub] using hsymm)
        simp only [v, map_sub, map_add, map_smul, he]
        abel
      have hb := T.toContinuousLinearMap.le_opNorm (v - y)
      change ‖T (v - y)‖ ≤ N * ‖v - y‖ at hb
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, ← dist_eq_norm, ← hdist] at hb
      have hsharp' := hsharp v hvK
      have hquad : f v - f u = t ^ 2 * Q d := by
        rw [htay, show v - u = t • d by simp [v], map_smul, hzero, smul_zero,
          zero_add]
        simp only [Q, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [← huw, hquad] at hsharp'
      have hN : 0 ≤ N := norm_nonneg _
      have hc := hb.trans (mul_le_mul_of_nonneg_left hsharp' hN)
      exact le_of_mul_le_mul_left (by nlinarith only [hc]) ht.1
    by_contra hbad
    have hpos : 0 < ‖T d‖ := norm_pos_iff.mpr hbad
    let t := min 1 (‖T d‖ / (N * L * Q d + 1))
    have hnn : 0 ≤ N * L * Q d :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hL.le) (hA d)
    have hbden : 0 < N * L * Q d + 1 := by linarith only [hnn]
    have ht : t ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min zero_lt_one (div_pos hpos hbden), min_le_left _ _⟩
    have hlow := hscale t ht
    have hup := (le_div_iff₀ hbden).mp (min_le_right (1 : ℝ) (‖T d‖ / (N * L * Q d + 1)))
    nlinarith only [hlow, hup, ht.1]
  · intro h
    have he := h u₀ hu₀ hmu₀
    rw [hgrad] at he
    have heq : S = {x ∈ K | B u₀ x = B u₀ u₀} := by
      rw [he]
      ext x
      refine and_congr_right fun hx => ?_
      change B u₀ (x - u₀) ≤ 0 ↔ B u₀ x = B u₀ u₀
      have hv := hvariation u₀ hu₀ hmu₀ x hx
      rw [map_sub] at hv ⊢
      constructor <;> intro h' <;> linarith only [h', hv]
    obtain ⟨L, hL, hH⟩ := hK.exists_pos_exists_mem_fiber_dist_le (B u₀)
    have hn : ({x ∈ K | B u₀ x = B u₀ u₀} : Set E).Nonempty := ⟨u₀, hu₀, rfl⟩
    refine ⟨u₀, hu₀, hmu₀, L, hL, fun x hx => ?_⟩
    obtain ⟨y, hy, hye, hyD⟩ := hH (B u₀ u₀) hn x hx
    have hyS : y ∈ S := heq.symm ▸ ⟨hy, hye⟩
    have hle : ‖B u₀ x - B u₀ u₀‖ ≤ f x - f u₀ := by
      rw [← map_sub, Real.norm_eq_abs, abs_of_nonneg (hvariation u₀ hu₀ hmu₀ x hx)]
      linarith only [htay u₀ x, hA (x - u₀)]
    exact (infDist_le_dist_of_mem hyS).trans (hyD.trans (mul_le_mul_of_nonneg_left hle hL.le))

end FacchineiPang.Chapter06
