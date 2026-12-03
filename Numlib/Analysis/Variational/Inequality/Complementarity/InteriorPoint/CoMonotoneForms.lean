/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Co-monotone mixed, vertical, and affine complementarity fields
-/

open Set
open scoped RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {V Z W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Co-monotonicity passes to a subset of the complementary domain. -/
theorem IsCoMonotoneOn.mono [TopologicalSpace Z] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {H : V × V × Z → W} {U U' : Set (V × V)} (h : IsCoMonotoneOn H U) (hU : U' ⊆ U) :
    IsCoMonotoneOn H U' := by
  obtain ⟨f, c, hf, hc, hz, hpair⟩ := h
  exact ⟨f, c, hf.mono (fun _ hp => hU hp), hc, hz, fun {p} hp {q} hq =>
    hpair (p := p) (q := q) (hU hp) (hU hq)⟩

/-- The residual of a monotone mixed complementarity graph is co-monotone. -/
theorem isCoMonotoneOn_of_monotone_mixedGraph [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {f : V × Z → V} {g : V × Z → Z} {K : Set V}
    (hm : ∀ p q : V × Z, p.1 ∈ K → q.1 ∈ K →
      0 ≤ ⟪p.1 - q.1, f p - f q⟫ + ⟪p.2 - q.2, g p - g q⟫) :
    IsCoMonotoneOn
      (fun p : V × V × Z => WithLp.toLp 2 (f (p.1, p.2.2) - p.2.1, g (p.1, p.2.2)))
      (K ×ˢ univ) := by
  let h (p : V × V × Z) : WithLp 2 (V × Z) := WithLp.toLp 2 (-p.1, -p.2.2)
  have hh : Continuous h := by unfold h; fun_prop
  refine ⟨h, 0, hh.continuousOn, continuous_const, fun _ => rfl, ?_⟩
  intro p hp q hq
  have hmon := hm (p.1, p.2.2) (q.1, q.2.2) hp.1 hq.1
  change 0 ≤ ⟪p.1 - q.1, f (p.1, p.2.2) - f (q.1, q.2.2)⟫ +
    ⟪p.2.2 - q.2.2, g (p.1, p.2.2) - g (q.1, q.2.2)⟫ at hmon
  have h₁ : f (p.1, p.2.2) - p.2.1 - (f (q.1, q.2.2) - q.2.1) =
      (f (p.1, p.2.2) - f (q.1, q.2.2)) - (p.2.1 - q.2.1) := by abel
  change ⟪f (p.1, p.2.2) - p.2.1 - (f (q.1, q.2.2) - q.2.1), -p.1 - -q.1⟫ +
    ⟪g (p.1, p.2.2) - g (q.1, q.2.2), -p.2.2 - -q.2.2⟫ + 0 ≤
    ⟪p.1 - q.1, p.2.1 - q.2.1⟫
  have hx : -p.1 - -q.1 = -(p.1 - q.1) := by abel
  have hz : -p.2.2 - -q.2.2 = -(p.2.2 - q.2.2) := by abel
  rw [h₁, hx, hz, inner_neg_right, inner_neg_right, inner_sub_left]
  rw [real_inner_comm (p.1 - q.1) (f _ - f _), real_inner_comm (p.2.2 - q.2.2) (g _ - g _),
    real_inner_comm (p.1 - q.1) (p.2.1 - q.2.1)]
  linarith only [hmon]

/-- Joint monotonicity of the two vertical fields gives co-monotonicity of
the implicit reformulation. The continuous witness uses only the slack
variables. -/
theorem isCoMonotoneOn_of_jointlyMonotone [TopologicalSpace Z] {F G : Z → V}
    (hm : ∀ z z', 0 ≤ ⟪F z - F z', G z - G z'⟫) :
    IsCoMonotoneOn
      (fun p : V × V × Z => WithLp.toLp 2 (p.1 - F p.2.2, p.2.1 - G p.2.2)) univ := by
  let h (p : V × V × Z) : WithLp 2 (V × V) := WithLp.toLp 2 (p.2.1, p.1)
  let c (q : WithLp 2 (V × V) × WithLp 2 (V × V)) : ℝ :=
    -⟪(WithLp.ofLp q.1).1 - (WithLp.ofLp q.2).1, (WithLp.ofLp q.1).2 - (WithLp.ofLp q.2).2⟫
  have hh : Continuous h := by unfold h; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  refine ⟨h, c, hh.continuousOn, hc, fun q => by simp [c], ?_⟩
  intro p _ q _
  let u := p.1 - q.1
  let v := p.2.1 - q.2.1
  let a := F p.2.2 - F q.2.2
  let b := G p.2.2 - G q.2.2
  have h₁ : p.1 - F p.2.2 - (q.1 - F q.2.2) = u - a := by dsimp [u, a]; abel
  have h₂ : p.2.1 - G p.2.2 - (q.2.1 - G q.2.2) = v - b := by dsimp [v, b]; abel
  change ⟪p.1 - F p.2.2 - (q.1 - F q.2.2), v⟫ +
    ⟪p.2.1 - G p.2.2 - (q.2.1 - G q.2.2), u⟫ -
    ⟪p.1 - F p.2.2 - (q.1 - F q.2.2), p.2.1 - G p.2.2 - (q.2.1 - G q.2.2)⟫ ≤
      ⟪u, v⟫
  rw [h₁, h₂, real_inner_comm u (v - b)]
  simp only [inner_sub_left, inner_sub_right]
  linarith only [hm p.2.2 q.2.2]

private theorem exists_lift_on_range [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup Z] [Module ℝ Z] (L : Z →ₗ[ℝ] W) :
    ∃ R : W →ₗ[ℝ] Z, ∀ p, L (R (L p)) = L p := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let R := g.comp L.range.orthogonalProjectionOnto.toLinearMap
  refine ⟨R, fun p => ?_⟩
  have he : L.range.orthogonalProjectionOnto (L p) = L.rangeRestrict p :=
    L.range.orthogonalProjectionOnto_mem_subspace_eq_self (L.rangeRestrict p)
  change L (g (L.range.orthogonalProjectionOnto (L p))) = L p
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (L.rangeRestrict p))

/-- An affine field whose linear kernel has nonnegative complementary
pairing is co-monotone. A lift of the residual onto a complement of the
kernel gives the witness and correction. -/
theorem isCoMonotoneOn_affine_of_nonneg_kernel
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : (V × V × Z) →ₗ[ℝ] W) (q : W)
    (hL : ∀ p, L p = 0 → 0 ≤ ⟪p.1, p.2.1⟫) :
    IsCoMonotoneOn (fun p => q + L p) univ := by
  obtain ⟨R, hR⟩ := exists_lift_on_range L
  let A : W →ₗ[ℝ] V := (LinearMap.fst ℝ V (V × Z)).comp R
  let B : W →ₗ[ℝ] V := ((LinearMap.fst ℝ V Z).comp (LinearMap.snd ℝ V (V × Z))).comp R
  let h (p : V × V × Z) := A.adjoint p.2.1 + B.adjoint p.1
  let c (v : W × W) := -⟪A (v.1 - v.2), B (v.1 - v.2)⟫
  have hh : Continuous h := (A.adjoint.continuous_of_finiteDimensional.comp
    (continuous_fst.comp continuous_snd)).add
      (B.adjoint.continuous_of_finiteDimensional.comp continuous_fst)
  have hc : Continuous c := ((A.continuous_of_finiteDimensional.comp
    (continuous_fst.sub continuous_snd)).inner
      (B.continuous_of_finiteDimensional.comp (continuous_fst.sub continuous_snd))).neg
  refine ⟨h, c, hh.continuousOn, hc, fun v => by simp [c], ?_⟩
  intro p _ p' _
  let d := p - p'
  have hker : L (d - R (L d)) = 0 := by rw [map_sub, hR, sub_self]
  have hk := hL _ hker
  change 0 ≤ ⟪d.1 - A (L d), d.2.1 - B (L d)⟫ at hk
  have hpq : q + L p - (q + L p') = L d := by rw [map_sub]; abel
  have hhd : h p - h p' = A.adjoint d.2.1 + B.adjoint d.1 := by
    dsimp [h, d]
    simp only [map_sub]
    abel
  rw [hpq, hhd, inner_add_right, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
  have hc' : c (q + L p, q + L p') = -⟪A (L d), B (L d)⟫ := by
    change -⟪A (q + L p - (q + L p')), B (q + L p - (q + L p'))⟫ = _
    rw [hpq]
  rw [hc', real_inner_comm d.1 (B (L d))]
  change _ ≤ ⟪d.1, d.2.1⟫
  simp only [inner_sub_left, inner_sub_right] at hk
  linarith only [hk]

end Complementarity.InteriorPoint
