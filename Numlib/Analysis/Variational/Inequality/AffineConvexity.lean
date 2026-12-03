/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import Numlib.Analysis.Variational.Inequality.Polyhedral

/-!
# Convexity and cross pairings of affine VI solutions

Convexity of the solution set on a convex domain is equivalent to zero cross
pairings among all solutions. For a polyhedron this condition also yields a
representation using just the inequality normals that are active at every
solution and the span of the equality normals.
-/

open ConvexAnalysis Set
open scoped Pointwise

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q : V}

private theorem affine_mix (x y : V) (a b : ℝ) (hab : a + b = 1) :
    q + A (a • x + b • y) = a • (q + A x) + b • (q + A y) := by
  have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
  simp only [map_add, map_smul, smul_add]
  calc
    q + (a • A x + b • A y) = (a • q + b • q) + (a • A x + b • A y) := by rw [hq]
    _ = _ := by abel

/-- Convexity of affine VI solutions on a convex set is equivalent to zero cross pairings. -/
theorem convex_solutions_iff_cross_pairing (hK : Convex ℝ K) :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    Convex ℝ S ↔ ∀ x ∈ S, ∀ y ∈ S, inner ℝ (q + A x) (y - x) = 0 := by
  let F (x : V) := q + A x
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  change Convex ℝ S ↔ ∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) (y - x) = 0
  have hVI {x : V} : x ∈ S ↔ x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) :=
    isVariationalInequalitySolution_zero_zero_iff
  have hself (x : V) (a b : ℝ) (hab : a + b = 1) : a • x + b • x = x := by
    rw [← add_smul, hab, one_smul]
  have hsub (x y : V) (a b : ℝ) (hab : a + b = 1) :
      a • x + b • y - x = b • (y - x) := by
    calc
      a • x + b • y - x = a • x + b • y - (a • x + b • x) := by rw [hself x a b hab]
      _ = _ := by rw [smul_sub]; abel
  constructor
  · intro h x hx y hy
    have ht (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
        a * inner ℝ (F x) (y - x) + b * inner ℝ (F y) (y - x) = 0 := by
      let z := a • x + b • y
      have hz := (hVI.mp (h hx hy ha.le hb.le hab)).2
      have hzx := hz x (hVI.mp hx).1
      have hzy := hz y (hVI.mp hy).1
      have he₁ : x - z = -b • (y - x) := by
        rw [neg_smul, ← hsub x y a b hab, neg_sub]
      have he₂ : y - z = a • (y - x) := by
        have he : z - y = a • (x - y) := by
          simpa only [z, add_comm] using hsub y x b a (by linarith)
        rw [← neg_sub z y, he, ← smul_neg, neg_sub]
      change 0 ≤ inner ℝ (F z) (x - z) at hzx
      change 0 ≤ inner ℝ (F z) (y - z) at hzy
      rw [he₁, real_inner_smul_right] at hzx
      rw [he₂, real_inner_smul_right] at hzy
      have hzero := le_antisymm
        (nonpos_of_mul_nonneg_right hzx (neg_neg_of_pos hb))
        (nonneg_of_mul_nonneg_right hzy ha)
      change inner ℝ (q + A (a • x + b • y)) (y - x) = 0 at hzero
      rw [affine_mix x y a b hab, inner_add_left,
        real_inner_smul_left, real_inner_smul_left] at hzero
      exact hzero
    linarith only [ht (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num),
      ht (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)]
  · intro h x hx y hy a b ha hb hab
    have hzx : inner ℝ (F x) (a • x + b • y - x) = 0 := by
      rw [hsub x y a b hab, real_inner_smul_right, h x hx y hy, mul_zero]
    have hzy : inner ℝ (F y) (a • x + b • y - y) = 0 := by
      rw [add_comm (a • x) (b • y), hsub y x b a (by linarith),
        real_inner_smul_right, h y hy x hx, mul_zero]
    refine hVI.mpr ⟨hK (hVI.mp hx).1 (hVI.mp hy).1 ha hb hab, fun z hz => ?_⟩
    have hpairx : inner ℝ (F x) (z - (a • x + b • y)) = inner ℝ (F x) (z - x) := by
      rw [show z - (a • x + b • y) = z - x - (a • x + b • y - x) by abel,
        inner_sub_right, hzx, sub_zero]
    have hpairy : inner ℝ (F y) (z - (a • x + b • y)) = inner ℝ (F y) (z - y) := by
      rw [show z - (a • x + b • y) = z - y - (a • x + b • y - y) by abel,
        inner_sub_right, hzy, sub_zero]
    change 0 ≤ inner ℝ (q + A (a • x + b • y)) (z - (a • x + b • y))
    rw [affine_mix x y a b hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hpairx, hpairy]
    exact add_nonneg (mul_nonneg ha ((hVI.mp hx).2 z hz)) (mul_nonneg hb ((hVI.mp hy).2 z hz))

/-- Cross pairings vanish exactly when the quadratic form of the linear part
vanishes on all differences of affine VI solutions. -/
theorem cross_pairing_iff_quadratic_difference :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    (∀ x ∈ S, ∀ y ∈ S, inner ℝ (q + A x) (y - x) = 0) ↔
      ∀ x ∈ S, ∀ y ∈ S, inner ℝ (A (x - y)) (x - y) = 0 := by
  let F (x : V) := q + A x
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  change (∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) (y - x) = 0) ↔
    ∀ x ∈ S, ∀ y ∈ S, inner ℝ (A (x - y)) (x - y) = 0
  have heq (x y : V) : inner ℝ (A (x - y)) (x - y) =
      -(inner ℝ (F x) (y - x) + inner ℝ (F y) (x - y)) := by
    rw [map_sub, show A x - A y = F x - F y by dsimp only [F]; abel, inner_sub_left]
    rw [show y - x = -(x - y) by abel, inner_neg_right]
    ring
  constructor
  · intro h x hx y hy
    rw [heq, h x hx y hy, h y hy x hx, add_zero, neg_zero]
  · intro h x hx y hy
    have hxv : IsVariationalInequalitySolution F 0 0 K x := hx
    have hyv : IsVariationalInequalitySolution F 0 0 K y := hy
    have hx' := isVariationalInequalitySolution_zero_zero_iff.mp hxv
    have hy' := isVariationalInequalitySolution_zero_zero_iff.mp hyv
    have hxy := hx'.2 y hy'.1
    have hyx := hy'.2 x hx'.1
    have hz := h x hx y hy
    rw [heq] at hz
    linarith only [hxy, hyx, hz]

variable [FiniteDimensional ℝ V]

/-- A solution set of an affine VI on a polyhedron is polyhedral exactly when it is convex. -/
theorem polyhedral_solutions_iff_convex (hK : Polyhedral K) :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    Polyhedral S ↔ Convex ℝ S :=
  ⟨Polyhedral.convex, (piecewisePolyhedral_solutions hK q A).polyhedral_of_convex⟩

/-- If the cross pairing of any two solutions is zero, the solutions are exactly the points
on the common active constraints for which the negative field belongs to the sum of
the equality normal span and the cone of common active inequality normals. -/
theorem solutions_eq_of_cross_pairing {ι κ : Type*} [Finite ι] [Finite κ]
    (a : ι → V) (b : ι → ℝ) (c : κ → V) (g : κ → ℝ) (F : V → V) :
    let K := {x | (∀ i, inner ℝ x (a i) ≤ b i) ∧ (∀ j, inner ℝ x (c j) = g j)}
    let S := {x | IsVariationalInequalitySolution F 0 0 K x}
    let I := {i | ∀ x ∈ S, inner ℝ x (a i) = b i}
    (∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) (y - x) = 0) →
      S = {x ∈ K | -F x ∈
        (Submodule.span ℝ (Set.range c) : Set V) +
          (PointedCone.hull ℝ (a '' I) : Set V) ∧ ∀ i ∈ I, inner ℝ x (a i) = b i} := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let K := {x | (∀ i, inner ℝ x (a i) ≤ b i) ∧ (∀ j, inner ℝ x (c j) = g j)}
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  let I := {i | ∀ x ∈ S, inner ℝ x (a i) = b i}
  change (∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) (y - x) = 0) → _
  intro h
  ext x
  constructor
  · intro hx
    have hxVI : IsVariationalInequalitySolution F 0 0 K x := hx
    obtain ⟨hxa, hxc, l, μ, hl, hstat, hslack⟩ :=
      (isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers a b c g).mp hxVI
    let v := ∑ i, l i • a i
    let w := ∑ j, μ j • c j
    have hv (y : V) : inner ℝ v y = ∑ i, l i * inner ℝ y (a i) := by
      rw [real_inner_comm y v]
      simp only [v, inner_sum, real_inner_smul_right]
    have hw (y : V) (hy : y ∈ K) : inner ℝ w y = ∑ j, μ j * g j := by
      rw [real_inner_comm y w]
      simp only [w, inner_sum, real_inner_smul_right, hy.2]
    have hconst (y : V) (hy : y ∈ S) : ∑ i, l i * (b i - inner ℝ y (a i)) = 0 := by
      have hyVI : IsVariationalInequalitySolution F 0 0 K y := hy
      have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hyVI).1
      have hp := h x hx y hy
      rw [inner_sub_right, sub_eq_zero] at hp
      have hpx := congrArg (fun p => inner ℝ p x) hstat
      have hpy := congrArg (fun p => inner ℝ p y) hstat
      change inner ℝ 0 x = inner ℝ (F x + w + v) x at hpx
      change inner ℝ 0 y = inner ℝ (F x + w + v) y at hpy
      simp only [inner_zero_left, inner_add_left, hv, hw x ⟨hxa, hxc⟩] at hpx
      simp only [inner_zero_left, inner_add_left, hv, hw y hyK] at hpy
      have hxsum : (∑ i, l i * b i) = ∑ i, l i * inner ℝ x (a i) :=
        Finset.sum_congr rfl fun i _ => by linarith only [hslack i]
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith only [hxsum, hpx, hpy, hp]
    have hvcone : v ∈ PointedCone.hull ℝ (a '' I) := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : l i = 0
      · rw [hi, zero_smul]
        exact (PointedCone.hull ℝ _).zero_mem
      · have hI : i ∈ I := by
          intro y hy
          have hyVI : IsVariationalInequalitySolution F 0 0 K y := hy
          have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hyVI).1
          have hnonneg (i : ι) : 0 ≤ l i * (b i - inner ℝ y (a i)) :=
            mul_nonneg (hl i) (sub_nonneg.mpr (hyK.1 i))
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp (hconst y hy)
            i (Finset.mem_univ i)
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)).symm
        exact Submodule.smul_mem _ (⟨l i, hl i⟩ : {r : ℝ // 0 ≤ r})
          (PointedCone.subset_hull (mem_image_of_mem _ hI))
    have hwspan : w ∈ Submodule.span ℝ (Set.range c) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨μ, rfl⟩
    have hsum : w + v = -F x := by
      change 0 = F x + w + v at hstat
      rw [add_assoc] at hstat
      exact eq_neg_of_add_eq_zero_right hstat.symm
    exact ⟨⟨hxa, hxc⟩, ⟨w, hwspan, v, hvcone, hsum⟩, fun i hi => hi x hx⟩
  · rintro ⟨hxK, ⟨w, hw, v, hv, heq⟩, hxI⟩
    have hwN : w ∈ normalPointedCone (innerₗ V) K x := by
      obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
      intro y hy
      change inner ℝ (y - x) (∑ j, μ j • c j) ≤ 0
      simp only [inner_sum, real_inner_smul_right, inner_sub_left, hxK.2, hy.2,
        sub_self, Finset.sum_const_zero, le_refl]
    have hvN : v ∈ normalPointedCone (innerₗ V) K x := by
      apply (show PointedCone.hull ℝ (a '' I) ≤ normalPointedCone (innerₗ V) K x from ?_) hv
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩ y hy
      change inner ℝ (y - x) (a i) ≤ 0
      rw [inner_sub_left, hxI i hi, sub_nonpos]
      exact hy.1 i
    have hn := (normalPointedCone (innerₗ V) K x).add_mem hwN hvN
    change w + v = -F x at heq
    rw [heq] at hn
    change IsVariationalInequalitySolution F 0 0 K x
    exact isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone.mpr ⟨hxK, hn⟩

end AffineVI
