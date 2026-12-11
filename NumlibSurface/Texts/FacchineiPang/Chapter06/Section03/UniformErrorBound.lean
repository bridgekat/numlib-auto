/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Sensitivity.UniformErrorBound

/-!
# Uniform natural residual bounds for affine VIs

Theorem 6.3.18 of [facchinei2003finite] characterizes a common global error
bound by the Lipschitzian property. Moving from a test point to its
projection contributes the residual norm to the reverse estimate. With
full solvability the normal map is open. Global unique solvability of
a polyhedral affine VI gives a uniform bound.
-/

open ConvexAnalysis Metric Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Theorem 6.3.18(a)–(b) of [facchinei2003finite]. A common global natural
error bound is equivalent to the Lipschitzian property. -/
theorem theorem_6_3_18_uniform_iff_lipschitzian {K : Set E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (M : Mat) :
    AffineVI.HasUniformNaturalErrorBound K M.toEuclideanLin ↔
      AffineVI.IsLipschitzian K M.toEuclideanLin :=
  AffineVI.hasUniformNaturalErrorBound_iff_isLipschitzian hcl hK

/-- The open normal map step of Theorem 6.3.18 of [facchinei2003finite].
Full solvability and the common natural error bound imply openness. -/
theorem theorem_6_3_18_isOpenMap_normalMap {K : Set E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (M : Mat)
    (hf : AffineVI.range K M.toEuclideanLin = univ)
    (h : AffineVI.HasUniformNaturalErrorBound K M.toEuclideanLin) :
    IsOpenMap (variationalInequalityNormalMap K M.toEuclideanLin) :=
  ((AffineVI.hasUniformNaturalErrorBound_iff_isLipschitzian hcl hK).mp h).isOpenMap_normalMap
    hcl hK hf

/-- For a fully solvable polyhedral affine pair, the uniform error bound of
Theorem 6.3.18 of [facchinei2003finite] characterizes openness of the normal map. -/
theorem theorem_6_3_18_uniform_iff_normal_open {K : Set E} (hK : Polyhedral K)
    (M : Mat) (hf : AffineVI.range K M.toEuclideanLin = univ) :
    AffineVI.HasUniformNaturalErrorBound K M.toEuclideanLin ↔
      IsOpenMap (variationalInequalityNormalMap K M.toEuclideanLin) := by
  have hz : (0 : E) ∈ AffineVI.range K M.toEuclideanLin := hf ▸ mem_univ _
  obtain ⟨x, hx⟩ := hz
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  refine ⟨theorem_6_3_18_isOpenMap_normalMap hK.isClosed hK.convex M hf, fun ho => ?_⟩
  exact (AffineVI.hasUniformNaturalErrorBound_iff_isLipschitzian hK.isClosed hK.convex).mpr
    (AffineVI.isLipschitzian_of_isOpenMap_normalMap_polyhedral hK hne ho)

/-- The converse unique-solvability implication in Theorem 6.3.18 of
[facchinei2003finite]. Global unique solvability gives a common error bound. -/
theorem theorem_6_3_18_of_globally_unique {K : Set E}
    (hK : Polyhedral K) (M : Mat)
    (hu : ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x) :
    AffineVI.HasUniformNaturalErrorBound K M.toEuclideanLin :=
  (AffineVI.hasUniformNaturalErrorBound_iff_isLipschitzian hK.isClosed hK.convex).mpr
    (AffineVI.isLipschitzian_of_globally_unique_polyhedral hK hu)

private theorem exists_gt_in_image_Ioo {f : ℝ → ℝ} (ho : IsOpenMap f)
    {a b x : ℝ} (hx : x ∈ Ioo a b) : ∃ y ∈ Ioo a b, f x < f y := by
  have hO := ho (Ioo a b) isOpen_Ioo
  have hx' : f x ∈ f '' Ioo a b := mem_image_of_mem f hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hx'
  have hy : f x + ε / 2 ∈ ball (f x) ε := by
    rw [mem_ball, Real.dist_eq]
    have hsub : f x + ε / 2 - f x = ε / 2 := by ring
    rw [hsub, abs_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨y, hy', hye⟩ := hball hy
  exact ⟨y, hy', by linarith only [hye, hε]⟩

private theorem eq_or_val_lt_endpoint_of_eq {f : ℝ → ℝ} (hf : Continuous f) (ho : IsOpenMap f)
    {a b : ℝ} (hab : a ≤ b) (he : f a = f b) : ∀ y ∈ Icc a b, f y ≤ f a := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
  have hxi : x ∉ Ioo a b := by
    intro hi
    obtain ⟨z, hz, hlt⟩ := exists_gt_in_image_Ioo ho hi
    exact hlt.not_ge ((isMaxOn_iff.mp hmax) z ⟨hz.1.le, hz.2.le⟩)
  have hend : x = a ∨ x = b := by
    by_contra! hn
    exact hxi ⟨lt_of_le_of_ne hx.1 hn.1.symm, lt_of_le_of_ne hx.2 hn.2⟩
  have hxa : f x = f a := by rcases hend with rfl | rfl; exacts [rfl, he.symm]
  exact fun y hy => ((isMaxOn_iff.mp hmax) y hy).trans_eq hxa

private theorem injective_of_continuous_open_real {f : ℝ → ℝ}
    (hf : Continuous f) (ho : IsOpenMap f) : Function.Injective f := by
  have hn {a b : ℝ} (hab : a < b) (he : f a = f b) : False := by
    have hle := eq_or_val_lt_endpoint_of_eq hf ho hab.le he
    have hneg : IsOpenMap (fun x => -f x) := (Homeomorph.neg ℝ).isOpenMap.comp ho
    have hge := eq_or_val_lt_endpoint_of_eq hf.neg hneg hab.le (congrArg Neg.neg he)
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
    have hxa : f x = f a := le_antisymm (hle x ⟨hx.1.le, hx.2.le⟩)
      (neg_le_neg_iff.mp (hge x ⟨hx.1.le, hx.2.le⟩))
    obtain ⟨y, hy, hlt⟩ := exists_gt_in_image_Ioo ho hx
    exact (hle y ⟨hy.1.le, hy.2.le⟩).not_gt (hxa ▸ hlt)
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact (hn h he).elim
  · exact h
  · exact (hn h he.symm).elim

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "Mat₁" => Matrix (Fin 1) (Fin 1) ℝ

/-- The full unique-solvability equivalence of Theorem 6.3.18 of
[facchinei2003finite] in dimension one. A continuous open map of the real line
is injective. -/
theorem theorem_6_3_18_line {K : Set E₁} (hK : Polyhedral K) (M : Mat₁)
    (hf : AffineVI.range K M.toEuclideanLin = univ) :
    AffineVI.HasUniformNaturalErrorBound K M.toEuclideanLin ↔
      ∀ q : E₁, ∃! x,
      IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x := by
  refine ⟨fun h => ?_, theorem_6_3_18_of_globally_unique hK M⟩
  let A := M.toEuclideanLin
  let N := variationalInequalityNormalMap K A
  have hr (q : E₁) : q ∈ AffineVI.range K A := hf ▸ mem_univ q
  obtain ⟨x, hx⟩ := hr 0
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hN : IsPiecewiseAffine N := AffineVI.isPiecewiseAffine_normalMap A hK hne
  have ho := theorem_6_3_18_isOpenMap_normalMap hK.isClosed hK.convex M hf h
  have hd : Module.finrank ℝ E₁ = Module.finrank ℝ ℝ := by simp
  let e : E₁ ≃L[ℝ] ℝ := (LinearEquiv.ofFinrankEq E₁ ℝ hd).toContinuousLinearEquiv
  let g : ℝ → ℝ := fun t => e (N (e.symm t))
  have hgc : Continuous g := e.continuous.comp (hN.1.comp e.symm.continuous)
  have hgo : IsOpenMap g :=
    e.toHomeomorph.isOpenMap.comp (ho.comp e.symm.toHomeomorph.isOpenMap)
  have hinj : Function.Injective N := by
    intro u v huv
    apply e.injective
    apply injective_of_continuous_open_real hgc hgo
    simpa only [g, e.symm_apply_apply] using congrArg e huv
  have hsurj := (hN.isOpenMap_iff_surjective_and_hasLipschitzFibers.mp ho).1
  exact (variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex).mp ⟨hinj, hsurj⟩

end FacchineiPang.Chapter06
