/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Data

/-!
# Elman, Silvester and Wathen, Chapter 1: Lipschitz graphs for planar rectangular wedges

The interior of a closed coordinate half-plane has a flat boundary graph. A closed quadrant or the
union of the three complementary closed quadrants has a graph of absolute value or negative absolute
value in diagonal coordinates. The same charts describe interiors of sets that agree with these
models on a ball. This material accompanies Chapter 1 of [elman2014finite].
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 1)
local notation "LipGraphs" => (Set.ofPred (fun g : W → ℝ => ∃ K, LipschitzWith K g))

private theorem interior_closure_planar_epigraph {g : W → ℝ} (hg : Continuous g) :
    interior (closure (EuclideanSpace.epigraph g)) = EuclideanSpace.epigraph g := by
  refine Subset.antisymm ?_ ((EuclideanSpace.isOpen_epigraph hg).subset_interior_iff.mpr
    subset_closure)
  intro y hy
  let U := (fun t : ℝ => EuclideanSpace.snocLast (EuclideanSpace.init y) t) ⁻¹'
    interior (closure (EuclideanSpace.epigraph g))
  have hcont : Continuous (fun t : ℝ => EuclideanSpace.snocLast (EuclideanSpace.init y) t) := by
    change Continuous (fun t : ℝ => (EuclideanSpace.lastInitL 1).symm (t, EuclideanSpace.init y))
    fun_prop
  have ho : IsOpen U := isOpen_interior.preimage hcont
  have hmem : y (Fin.last 1) ∈ U := by
    change y.init.snocLast (y (Fin.last 1)) ∈ interior (closure (EuclideanSpace.epigraph g))
    rwa [EuclideanSpace.snocLast_init_last]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ hmem
  let t := y (Fin.last 1) - ε / 2
  have ht : t ∈ Metric.ball (y (Fin.last 1)) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show t - y (Fin.last 1) = -(ε / 2) by dsimp [t]; ring,
      abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hz := interior_subset (hball ht)
  exact (EuclideanSpace.snocLast_mem_closure_epigraph hg _ _).mp hz |>.trans_lt
    (sub_lt_self _ (half_pos hε))

/-- If a set locally agrees with a closed Lipschitz epigraph in affine
isometric coordinates, its interior has a Lipschitz boundary graph there. -/
theorem rectangleBoundaryGraphAt_of_closed_epigraph
    {C : Set V} {z : V} {r : ℝ} (T : V ≃ᵃⁱ[ℝ] V) (g : W → ℝ) {K : NNReal}
    (hg : LipschitzWith K g)
    (hC : ∀ x ∈ Metric.ball z r, x ∈ C ↔ g (EuclideanSpace.init (T x)) ≤ T x 1) :
    IsBoundaryGraphAt (d := 1) LipGraphs (interior C) z r := by
  let E := T ⁻¹' EuclideanSpace.epigraph g
  have hcl : closure E = T ⁻¹' {y | g (EuclideanSpace.init y) ≤ y (Fin.last 1)} := by
    change closure (T.toHomeomorph ⁻¹' EuclideanSpace.epigraph g) = _
    rw [← T.toHomeomorph.preimage_closure, EuclideanSpace.closure_epigraph hg.continuous]
    rfl
  have hreg : interior (closure E) = E := by
    change interior (closure (T.toHomeomorph ⁻¹' EuclideanSpace.epigraph g)) =
      T.toHomeomorph ⁻¹' EuclideanSpace.epigraph g
    rw [← T.toHomeomorph.preimage_closure, ← T.toHomeomorph.preimage_interior,
      interior_closure_planar_epigraph hg.continuous]
  have he : C ∩ Metric.ball z r = closure E ∩ Metric.ball z r := by
    ext x
    rw [hcl]
    constructor
    · exact fun ⟨hx, hb⟩ => ⟨(hC x hb).mp hx, hb⟩
    · exact fun ⟨hx, hb⟩ => ⟨(hC x hb).mpr hx, hb⟩
  have h := congrArg interior he
  rw [interior_inter, interior_inter, Metric.isOpen_ball.interior_eq, hreg] at h
  exact ⟨T, g, ⟨K, hg⟩, h.trans (inter_comm _ _)⟩

private def centered (z : V) (L : V ≃ₗᵢ[ℝ] V) : V ≃ᵃⁱ[ℝ] V :=
  (AffineIsometryEquiv.constVAdd ℝ V (-z)).trans L.toAffineIsometryEquiv

private theorem centered_apply (z : V) (L : V ≃ₗᵢ[ℝ] V) (x : V) :
    centered z L x = L (x - z) := by
  change L (-z + x) = L (x - z)
  rw [sub_eq_neg_add]

private def signMap (s : Fin 2 → ℝ) : V →ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun i => s i * x i)
  map_add' x y := by
    ext i
    change s i * (x i + y i) = s i * x i + s i * y i
    ring
  map_smul' c x := by
    ext i
    change s i * (c * x i) = c * (s i * x i)
    ring

private theorem signMap_apply (s : Fin 2 → ℝ) (x : V) (i : Fin 2) :
    signMap s x i = s i * x i := rfl

private def signIsometry (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) : V ≃ₗᵢ[ℝ] V :=
  let hsq (i : Fin 2) : s i ^ 2 = 1 := by rcases hs i with h | h <;> norm_num [h]
  { toLinearEquiv := LinearEquiv.ofInvolutive (signMap s) (by
      intro x
      ext i
      simp only [signMap_apply, ← mul_assoc, ← pow_two, hsq, one_mul])
    norm_map' := fun x => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      apply Finset.sum_congr rfl
      intro i _
      change (s i * x i) ^ 2 = x i ^ 2
      rw [mul_pow, hsq, one_mul] }

private theorem signIsometry_apply (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (x : V) (i : Fin 2) : signIsometry s hs x i = s i * x i := rfl

private def diagonalScale : ℝ := Real.sqrt (1 / 2)

private theorem diagonalScale_pos : 0 < diagonalScale := Real.sqrt_pos.2 (by norm_num)

private theorem diagonalScale_sq : diagonalScale ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private def diagonalMap : V →ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 ![diagonalScale * (x 1 - x 0), diagonalScale * (x 0 + x 1)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring

private theorem diagonalMap_zero (x : V) :
    diagonalMap x 0 = diagonalScale * (x 1 - x 0) := rfl

private theorem diagonalMap_one (x : V) :
    diagonalMap x 1 = diagonalScale * (x 0 + x 1) := rfl

private def diagonalIsometry : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv := LinearEquiv.ofInvolutive diagonalMap (by
    intro x
    ext i
    fin_cases i
    · change diagonalMap (diagonalMap x) 0 = x 0
      rw [diagonalMap_zero, diagonalMap_one, diagonalMap_zero]
      linear_combination 2 * x 0 * diagonalScale_sq
    · change diagonalMap (diagonalMap x) 1 = x 1
      rw [diagonalMap_one, diagonalMap_zero, diagonalMap_one]
      linear_combination 2 * x 1 * diagonalScale_sq)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    change (diagonalScale * (x 1 - x 0)) ^ 2 + (diagonalScale * (x 0 + x 1)) ^ 2 = _
    rw [mul_pow, mul_pow, diagonalScale_sq]
    ring

private theorem diagonal_components (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (z x : V) :
    let T := centered z ((signIsometry s hs).trans diagonalIsometry)
    let a := s 0 * (x 0 - z 0)
    let b := s 1 * (x 1 - z 1)
    T x 0 = diagonalScale * (b - a) ∧ T x 1 = diagonalScale * (a + b) := by
  dsimp only
  rw [centered_apply]
  exact ⟨rfl, rfl⟩

private def absGraph (y : W) : ℝ := |y 0|

private theorem absGraph_lipschitz :
    LipschitzWith ‖(EuclideanSpace.proj (0 : Fin 1) : W →L[ℝ] ℝ)‖₊ absGraph := by
  have h : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := abs_abs_sub_abs_le_abs_sub x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h
  have hc := h.comp (EuclideanSpace.proj (0 : Fin 1) : W →L[ℝ] ℝ).lipschitzWith
  change LipschitzWith (1 * _) absGraph at hc
  rwa [one_mul] at hc

private theorem absGraph_on_init (x : V) :
    absGraph (EuclideanSpace.init x) = |x 0| := rfl

/-- The interior of a local closed coordinate half-plane has a flat graph. -/
theorem rectangleBoundaryGraphAt_of_halfPlane {C : Set V} {z : V} {r : ℝ}
    (k : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hC : ∀ x ∈ Metric.ball z r, x ∈ C ↔ 0 ≤ s * (x k - z k)) :
    IsBoundaryGraphAt (d := 1) LipGraphs (interior C) z r := by
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k (1 : Fin 2))
  let T := centered z ((signIsometry (fun _ => s) (fun _ => hs)).trans P)
  apply rectangleBoundaryGraphAt_of_closed_epigraph T (fun _ => 0) (K := 0) (LipschitzWith.const _)
  intro x hx
  rw [hC x hx]
  change 0 ≤ s * (x k - z k) ↔ 0 ≤ T x 1
  have hT : T x 1 = s * (x k - z k) := by
    dsimp only [T]
    rw [centered_apply]
    change P (signIsometry (fun _ => s) (fun _ => hs) (x - z)) 1 = _
    simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, signIsometry_apply, PiLp.sub_apply]
    ring
  rw [hT]

/-- The interior of a local closed quadrant has the graph of absolute
value after taking diagonal coordinates. -/
theorem rectangleBoundaryGraphAt_of_quadrant {C : Set V} {z : V} {r : ℝ}
    (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hC : ∀ x ∈ Metric.ball z r, x ∈ C ↔
      0 ≤ s 0 * (x 0 - z 0) ∧ 0 ≤ s 1 * (x 1 - z 1)) :
    IsBoundaryGraphAt (d := 1) LipGraphs (interior C) z r := by
  let T := centered z ((signIsometry s hs).trans diagonalIsometry)
  apply rectangleBoundaryGraphAt_of_closed_epigraph T absGraph absGraph_lipschitz
  intro x hx
  have h := diagonal_components s hs z x
  dsimp only at h
  rw [hC x hx, absGraph_on_init, show T x 0 = _ from h.1, show T x 1 = _ from h.2,
    abs_mul, abs_of_pos diagonalScale_pos, mul_le_mul_iff_right₀ diagonalScale_pos, abs_le]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith only [h₀, h₁]

/-- The interior of a local union of three closed quadrants has the
graph of negative absolute value in diagonal coordinates. The two signed
coordinates point away from the missing quadrant. -/
theorem rectangleBoundaryGraphAt_of_three_quadrants {C : Set V} {z : V} {r : ℝ}
    (s : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hC : ∀ x ∈ Metric.ball z r, x ∈ C ↔
      0 ≤ s 0 * (x 0 - z 0) ∨ 0 ≤ s 1 * (x 1 - z 1)) :
    IsBoundaryGraphAt (d := 1) LipGraphs (interior C) z r := by
  let T := centered z ((signIsometry s hs).trans diagonalIsometry)
  apply rectangleBoundaryGraphAt_of_closed_epigraph T (-absGraph) absGraph_lipschitz.neg
  intro x hx
  have h := diagonal_components s hs z x
  dsimp only at h
  let a := s 0 * (x 0 - z 0)
  let b := s 1 * (x 1 - z 1)
  rw [hC x hx]
  change (0 ≤ a ∨ 0 ≤ b) ↔ -absGraph (EuclideanSpace.init (T x)) ≤ T x 1
  rw [absGraph_on_init, show T x 0 = diagonalScale * (b - a) from h.1,
    show T x 1 = diagonalScale * (a + b) from h.2, abs_mul, abs_of_pos diagonalScale_pos,
    ← mul_neg, mul_le_mul_iff_right₀ diagonalScale_pos]
  by_cases hab : 0 ≤ b - a
  · rw [abs_of_nonneg hab]
    constructor
    · rintro (ha | hb)
      · linarith only [ha, hab]
      · linarith only [hb, hab]
    · exact fun hb => Or.inr (by linarith only [hb])
  · rw [abs_of_neg (lt_of_not_ge hab)]
    constructor
    · rintro (ha | hb)
      · linarith only [ha, hab]
      · linarith only [hb, hab]
    · exact fun ha => Or.inl (by linarith only [ha])

end
end ElmanSilvesterWathen.Chapter01
