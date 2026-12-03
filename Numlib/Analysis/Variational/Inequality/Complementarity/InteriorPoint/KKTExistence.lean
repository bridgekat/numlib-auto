/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTCoercivity
import Numlib.Analysis.Variational.Inequality.Existence
import Numlib.Optimization.Constrained.VariationalInequality

/-!
# Strictly positive zeros of the implicit KKT field
-/

open Set Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι κ X : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
local notation "V" => EuclideanSpace ℝ ι
local notation "U" => EuclideanSpace ℝ κ
local notation "Z" => X × U
local notation "E" => V × V × Z

private noncomputable def affineEqualityCoordinate (A : X →ₗ[ℝ] U) (b : U) (i : κ) : X →ᵃ[ℝ] ℝ :=
  ((EuclideanSpace.projₗ i).comp A).toAffineMap + AffineMap.const ℝ X (b i)

omit [Fintype κ] [FiniteDimensional ℝ X] in
private theorem affineEqualityCoordinate_apply (A : X →ₗ[ℝ] U) (b : U) (i : κ) (x : X) :
    affineEqualityCoordinate A b i x = (A x + b) i := rfl

private theorem sum_affineEqualityCoordinate_gradient_eq_adjoint
    (A : X →ₗ[ℝ] U) (b : U) (x : X) (μ : κ → ℝ) :
    (∑ j, μ j • ∇ (affineEqualityCoordinate A b j) x) = A.adjoint (WithLp.toLp 2 μ) := by
  apply ext_inner_right ℝ
  intro d
  rw [sum_inner, LinearMap.adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_gradient_left,
    ((affineEqualityCoordinate A b j).hasFDerivAt_of_finiteDimensional x).fderiv,
    Real.inner_apply]
  simp [affineEqualityCoordinate]


/-- A bounded primal feasible set and a strict inequality point give
a zero of the implicit KKT field with positive inequality multipliers
and positive slacks. -/
theorem exists_mem_interior_kktField_eq_zero {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgd : ∀ i, ContDiff ℝ 1 (g i))
    (hK : IsBounded (relaxedKKTFeasible g A b 0 0))
    (hne : ∃ x : X, A x + b = 0 ∧ ∀ i, g i x < 0) :
    ∃ p : E, p ∈ interior (domain ι Z) ∧ kktField F g A b p = 0 := by
  classical
  obtain ⟨a, ha, hag⟩ := hne
  let c (i : ι) := g i a / 2
  let gs (i : ι) (x : X) := g i x - c i
  let e := affineEqualityCoordinate A b
  let K := Constrained.feasible (fun i => e i) gs
  have hc (i : ι) : c i < 0 := div_neg_of_neg_of_pos (hag i) (by norm_num)
  have hc' (i : ι) : g i a < c i := by
    dsimp [c]
    linarith only [hag i]
  have hKB : K = {x | A x + b = 0} ∩ ⋂ i, {x | g i x ≤ c i} := by
    ext x
    simp only [K, Constrained.mem_feasible, mem_inter_iff, mem_iInter, mem_ofPred_eq, e, gs,
      affineEqualityCoordinate_apply, sub_nonpos]
    exact and_congr_left' ⟨fun h => PiLp.ext h, fun h i => congrArg (fun v : U => v i) h⟩
  have hga : ∀ i, gs i a < 0 := fun i => sub_neg.mpr (hc' i)
  have hea : ∀ i, e i a = 0 := fun i => congrArg (fun v : U => v i) ha
  have hKa : a ∈ K := Constrained.mem_feasible.mpr ⟨hea, fun i => (hga i).le⟩
  have hKcl : IsClosed K := by
    rw [hKB]
    refine (isClosed_eq (A.continuous_of_finiteDimensional.add continuous_const)
      continuous_const).inter ?_
    exact isClosed_iInter fun i => isClosed_le (hgd i).continuous continuous_const
  have hKconv : Convex ℝ K := by
    let af : X →ᵃ[ℝ] U := A.toAffineMap + AffineMap.const ℝ X b
    rw [hKB]
    have heq : Convex ℝ {x | A x + b = 0} := (convex_singleton (0 : U)).affine_preimage af
    exact heq.inter (convex_iInter fun i => by
      simpa only [mem_univ, true_and] using (hg i).convex_le (c i))
  have hKt : K ⊆ relaxedKKTFeasible g A b 0 0 := by
    rw [hKB]
    intro x hx
    exact ⟨fun i => (mem_iInter.mp hx.2 i : g i x ≤ c i).trans (hc i).le,
      by rw [show A x + b = 0 from hx.1, norm_zero]⟩
  have hKcomp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKcl, hK.subset hKt⟩
  have hneg (i : ι) (x : X) (hx : x ∈ K) : g i x < 0 :=
    (sub_nonpos.mp ((Constrained.mem_feasible.mp hx).2 i)).trans_lt (hc i)
  let B (x : X) := F x - ∑ i, (g i x)⁻¹ • ∇ (g i) x
  have hB : ContinuousOn B K := by
    have hgrad (i : ι) : Continuous (gradient (g i)) := by
      change Continuous (fun x => (toDual ℝ X).symm (fderiv ℝ (g i) x))
      exact (toDual ℝ X).symm.continuous.comp ((hgd i).continuous_fderiv one_ne_zero)
    refine hF.continuousOn.sub (continuousOn_finsetSum _ fun i _ => ?_)
    exact ((hgd i).continuous.continuousOn.inv₀ fun x hx => (hneg i x hx).ne).smul
      (hgrad i).continuousOn
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    ⟨a, hKa⟩ hKcomp hKconv hB).1
  obtain ⟨hxK, hxVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  let f := toDual ℝ X (B x)
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ t s _ _ _ => ?_⟩
    simp only [map_add, map_smul]
    exact le_rfl
  have hfmin : IsMinOn f K x := fun y hy => by
    have h := hxVI y hy
    change 0 ≤ ⟪B x, y - x⟫ at h
    rw [inner_sub_right, sub_nonneg] at h
    exact h
  have hsv (i : ι) : ConvexOn ℝ univ (gs i) := by
    exact (show ConvexOn ℝ univ (fun z => g i z + -c i) from (hg i).add_const (-(c i))) |>.congr
      (fun z _ => (sub_eq_add_neg (g i z) (c i)).symm)
  have hsd (i : ι) (z : X) : HasFDerivAt (gs i) (fderiv ℝ (gs i) z) z :=
    (((hgd i).differentiable_one z).hasFDerivAt.sub_const (c i)).differentiableAt.hasFDerivAt
  obtain ⟨μ, lam, hKKT⟩ := Constrained.exists_kkt_of_convexOn_of_slater
    (a := e) (f' := fun _ => f) (g' := fun i => fderiv ℝ (gs i))
    hf hsv f.hasFDerivAt (fun i => hsd i x) ⟨a, hea, hga⟩ hxK hfmin
  have heD (i : κ) : fderiv ℝ (fun z => e i z) x = (e i).linear.toContinuousLinearMap :=
    ((e i).hasFDerivAt_of_finiteDimensional x).fderiv
  have hKKTvi : Constrained.IsVIKKTPoint B (fun i => e i) gs x μ lam := by
    refine ⟨hKKT.feasible_eq, hKKT.feasible_ineq, ?_, hKKT.nonneg, hKKT.complementary⟩
    simpa only [heD] using hKKT.stationary
  obtain ⟨_, hstat, hla, _⟩ := Constrained.isVIKKTPoint_iff.mp hKKTvi
  let w : V := WithLp.toLp 2 (fun i => -g i x)
  let l : V := WithLp.toLp 2 (fun i => lam i - (g i x)⁻¹)
  let u : U := WithLp.toLp 2 μ
  let p : E := (l, w, x, u)
  have hgEq (i : ι) : ∇ (gs i) x = ∇ (g i) x := by
    apply (toDual ℝ X).injective
    rw [toDual_gradient, toDual_gradient]
    exact (((hgd i).differentiable_one x).hasFDerivAt.sub_const (c i)).fderiv
  have hstat' : lagrangianField F g A l x u = 0 := by
    unfold Constrained.vectorLagrangian at hstat
    simp only [hgEq, e, sum_affineEqualityCoordinate_gradient_eq_adjoint] at hstat
    unfold lagrangianField
    change F x + (∑ i, (lam i - (g i x)⁻¹) • ∇ (g i) x) + A.adjoint u = 0
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hstat]
    change _ = B x + A.adjoint u + _
    dsimp [B]
    abel
  refine ⟨p, mem_interior_domain_iff.mpr ⟨fun i => ?_, fun i => neg_pos.mpr (hneg i x hxK)⟩, ?_⟩
  · exact sub_pos.mpr ((inv_lt_zero'.mpr (hneg i x hxK)).trans_le (hla i))
  · have hxE : A x + b = 0 := (congrArg (fun s : Set X => x ∈ s) hKB).mp hxK |>.1
    have hw : w + WithLp.toLp 2 (fun i => g i x) = 0 := by
      ext i
      exact neg_add_cancel (g i x)
    change WithLp.toLp 2 (w + WithLp.toLp 2 (fun i => g i x),
      WithLp.toLp 2 (lagrangianField F g A l x u, A x + b)) = 0
    rw [hw, hstat', hxE]
    rfl

end Complementarity.InteriorPoint
