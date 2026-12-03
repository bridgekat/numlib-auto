/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Differentiable
import Numlib.Analysis.Normed.Module.Homogeneous

/-!
# Complementary coercivity for affine implicit fields
-/

open Set Bornology

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linear part of an affine implicit field in its three input blocks. -/
noncomputable def affineLinearPart (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) : E →ₗ[ℝ] W :=
  (A.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap).coprod
    ((B.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap).coprod C)

omit [Fintype ι] in
/-- The linear part is the sum of the three block maps. -/
@[simp]
theorem affineLinearPart_apply (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) (p : E) :
    affineLinearPart A B C p = A (WithLp.ofLp p.1) + B (WithLp.ofLp p.2.1) + C p.2.2 := by
  exact add_assoc _ _ _ |>.symm

/-- An affine implicit field with a constant term and three linear blocks. -/
noncomputable def affineField (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W)
    (p : E) : W :=
  q + affineLinearPart A B C p

/-- A column representative chooses the columns of the second map on the
selected indices and the columns of the first map elsewhere. -/
noncomputable def affineColumnRepresentative (A B : (ι → ℝ) →ₗ[ℝ] W) (α : Finset ι) :
    (ι → ℝ) →ₗ[ℝ] W := by
  classical
  refine
    { toFun := fun u => A (fun i => if i ∈ α then 0 else u i) +
        B (fun i => if i ∈ α then u i else 0)
      map_add' := fun u v => ?_
      map_smul' := fun t u => ?_ }
  · have hf : (fun i => if i ∈ α then (0 : ℝ) else (u + v) i) =
        (fun i => if i ∈ α then 0 else u i) + (fun i => if i ∈ α then 0 else v i) := by
      funext i
      by_cases hi : i ∈ α <;> simp [hi]
    have hg : (fun i => if i ∈ α then (u + v) i else (0 : ℝ)) =
        (fun i => if i ∈ α then u i else 0) + (fun i => if i ∈ α then v i else 0) := by
      funext i
      by_cases hi : i ∈ α <;> simp [hi]
    rw [hf, hg, map_add, map_add]
    abel
  · have hf : (fun i => if i ∈ α then (0 : ℝ) else (t • u) i) =
        t • (fun i => if i ∈ α then 0 else u i) := by
      funext i
      by_cases hi : i ∈ α <;> simp [hi]
    have hg : (fun i => if i ∈ α then (t • u) i else (0 : ℝ)) =
        t • (fun i => if i ∈ α then u i else 0) := by
      funext i
      by_cases hi : i ∈ α <;> simp [hi]
    rw [hf, hg, map_smul, map_smul, smul_add, RingHom.id_apply]

omit [Fintype ι] in
/-- The representative maps the masked coordinate vectors through their
respective blocks. -/
@[simp]
theorem affineColumnRepresentative_apply [DecidableEq ι]
    (A B : (ι → ℝ) →ₗ[ℝ] W) (α : Finset ι) (u : ι → ℝ) :
    affineColumnRepresentative A B α u = A (fun i => if i ∈ α then 0 else u i) +
      B (fun i => if i ∈ α then u i else 0) := by
  unfold affineColumnRepresentative
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1 <;> congr 1
  all_goals
    funext i
    by_cases hi : i ∈ α <;> simp [hi]

/-- The representative-column condition forces the homogeneous kernel
on nonnegative complementary triples to be trivial. -/
theorem eq_zero_of_coordMin_eq_zero_of_columnRepresentatives
    {A B : (ι → ℝ) →ₗ[ℝ] W} {C : Z →ₗ[ℝ] W}
    (hR : ∀ (α : Finset ι) (u : ι → ℝ) (z : Z), (∀ i, 0 ≤ u i) →
      affineColumnRepresentative A B α u + C z = 0 → u = 0 ∧ z = 0)
    {p : E} (hp : p ∈ domain ι Z) (hm : coordMin p.1 p.2.1 = 0)
    (hz : affineLinearPart A B C p = 0) : p = 0 := by
  classical
  let α := Finset.univ.filter fun i => 0 < p.2.1 i
  let u : ι → ℝ := fun i => p.1 i + p.2.1 i
  have hx : (fun i => if i ∈ α then 0 else u i) = WithLp.ofLp p.1 := by
    funext i
    have hi : min (p.1 i) (p.2.1 i) = 0 := congrArg (fun q : V => q i) hm
    by_cases hy : 0 < p.2.1 i
    · have hxz : p.1 i = 0 := by
        rcases min_choice (p.1 i) (p.2.1 i) with h | h
        · exact h.symm.trans hi
        · exact False.elim (hy.ne' (h.symm.trans hi))
      simp [α, hy, hxz]
    · have hyz := le_antisymm (not_lt.mp hy) (hp.2.1 i)
      simp [α, u, hyz]
  have hy : (fun i => if i ∈ α then u i else 0) = WithLp.ofLp p.2.1 := by
    funext i
    by_cases h : 0 < p.2.1 i
    · have hea := congrFun hx i
      have hmem : i ∈ α := by simp [α, h]
      have hxi : p.1 i = 0 := by simpa [hmem] using hea.symm
      simp [hmem, u, hxi]
    · have hyz := le_antisymm (not_lt.mp h) (hp.2.1 i)
      simp [α, hyz]
  have hsum : affineColumnRepresentative A B α u + C p.2.2 = 0 := by
    rw [affineColumnRepresentative_apply, hx, hy]
    simpa only [affineLinearPart_apply] using hz
  obtain ⟨hu, hw⟩ := hR α u p.2.2 (fun i => add_nonneg (hp.1 i) (hp.2.1 i)) hsum
  have hc (i : ι) : p.1 i + p.2.1 i = 0 := congrFun hu i
  refine Prod.ext (by ext i; exact (add_eq_zero_iff_of_nonneg (hp.1 i) (hp.2.1 i)).mp (hc i) |>.1)
    (Prod.ext ?_ hw)
  ext i
  exact (add_eq_zero_iff_of_nonneg (hp.1 i) (hp.2.1 i)).mp (hc i) |>.2

omit [Fintype ι] in
private theorem continuous_coordMin {Q : Type*} [TopologicalSpace Q]
    (x y : Q → V) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => coordMin (x p) (y p)) := by
  unfold coordMin
  fun_prop

omit [Fintype ι] in
private theorem coordMin_smul (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    coordMin (t • x) (t • y) = t • coordMin x y := by
  ext i
  change min (t * x i) (t * y i) = t * min (x i) (y i)
  exact (mul_min_of_nonneg _ _ ht).symm

/-- A trivial homogeneous complementary kernel implies complementary
coercivity of each affine shift. -/
theorem isComplementarilyCoercive_affine [FiniteDimensional ℝ Z]
    {A B : (ι → ℝ) →ₗ[ℝ] W} {C : Z →ₗ[ℝ] W} (q : W)
    (hR : ∀ (α : Finset ι) (u : ι → ℝ) (z : Z), (∀ i, 0 ≤ u i) →
      affineColumnRepresentative A B α u + C z = 0 → u = 0 ∧ z = 0) :
    IsComplementarilyCoercive (affineField q A B C) := by
  let L := affineLinearPart A B C
  let G (p : E) := (coordMin p.1 p.2.1, L p, coordMin p.1 0, coordMin p.2.1 0)
  have hx : Continuous (fun p : E => p.1) := continuous_fst
  have hy : Continuous (fun p : E => p.2.1) := continuous_fst.comp continuous_snd
  have hG : Continuous G := (continuous_coordMin _ _ hx hy).prodMk
    (L.continuous_of_finiteDimensional.prodMk
      ((continuous_coordMin _ _ hx continuous_const).prodMk
        (continuous_coordMin _ _ hy continuous_const)))
  have hhom (t : ℝ) (ht : 0 ≤ t) (p : E) : G (t • p) = t • G p := by
    change (coordMin (t • p.1) (t • p.2.1), L (t • p),
      coordMin (t • p.1) 0, coordMin (t • p.2.1) 0) =
      (t • coordMin p.1 p.2.1, t • L p, t • coordMin p.1 0, t • coordMin p.2.1 0)
    have hzero (x : V) : coordMin (t • x) 0 = t • coordMin x 0 := by
      simpa only [smul_zero] using coordMin_smul t ht x 0
    rw [coordMin_smul t ht, map_smul, hzero, hzero]
  have hmin (x : V) : coordMin x 0 = 0 ↔ x ∈ nonnegOrthant ι := by
    constructor
    · intro h i
      have hi : min (x i) 0 = 0 := congrArg (fun u : V => u i) h
      exact hi ▸ min_le_left (x i) 0
    · intro hx
      ext i
      exact min_eq_right (hx i)
  have hnz (p : E) (hp : p ≠ 0) : G p ≠ 0 := by
    intro he
    exact hp (eq_zero_of_coordMin_eq_zero_of_columnRepresentatives hR
      ⟨(hmin _).mp (congrArg (fun g => g.2.2.1) he),
      (hmin _).mp (congrArg (fun g => g.2.2.2) he), mem_univ _⟩
      (congrArg Prod.fst he) (congrArg (fun g => g.2.1) he))
  obtain ⟨c, hc, hcG⟩ := exists_pos_mul_norm_le_norm_of_homogeneous hG hhom hnz
  intro r
  refine isBounded_iff_forall_norm_le.mpr ⟨max (r + ‖q‖) 0 / c, fun p hp => ?_⟩
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  refine (hcG p).trans ?_
  have ha : ‖L p‖ ≤ r + ‖q‖ := by
    have hh := norm_sub_le (affineField q A B C p) q
    rw [affineField, add_sub_cancel_left] at hh
    exact hh.trans (add_le_add_left hp.2.2 _)
  change max ‖coordMin p.1 p.2.1‖ (max ‖L p‖
    (max ‖coordMin p.1 0‖ ‖coordMin p.2.1 0‖)) ≤ _
  rw [(hmin _).mpr hp.1.1, (hmin _).mpr hp.1.2.1, norm_zero, max_self]
  exact max_le (hp.2.1.trans ((le_add_of_nonneg_right (norm_nonneg q)).trans (le_max_left _ _)))
    (max_le (ha.trans (le_max_left _ _)) (le_max_right _ _))

end Complementarity.InteriorPoint
