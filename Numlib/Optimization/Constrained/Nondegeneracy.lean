/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Optimization.Constrained.VariationalInequality
import Numlib.Optimization.LogBarrier

/-!
# Nondegeneracy and strict complementarity

For a convex set described by inequalities, Abadie's constraint qualification
represents the normal cone as the image of the nonnegative orthant under the
linear map whose columns are the active gradients. The relative interior is
the image of the strictly positive orthant.
-/

open ConvexAnalysis InnerProductSpace Set

namespace Constrained

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [CompleteSpace E]

/-- A vector in the relative interior of the polar of homogeneous halfspaces is a
linear combination of their normals with strictly positive coefficients. -/
private theorem mem_intrinsicInterior_polarCone_halfspaces_iff (a : ι → E) (v : E) :
    v ∈ intrinsicInterior ℝ (polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0}) ↔
      ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧ (∑ i, l i • a i) = v := by
  let C := Optimization.nonnegativeOrthant ι
  let A : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun l => ∑ i, l i • a i
      map_add' := fun l m => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t l => by simp [Finset.smul_sum, mul_smul] }
  have hC : Convex ℝ C := convex_pi (fun _ _ => convex_Ici 0)
  have hi : interior C = (univ : Set ι).pi fun _ => Ioi (0 : ℝ) := by
    change interior ((univ : Set ι).pi fun _ => Ici (0 : ℝ)) = _
    rw [interior_pi_set finite_univ]
    simp only [interior_Ici]
  have hcne : (interior C).Nonempty := by
    rw [hi]
    exact ⟨fun _ => 1, fun _ _ => show (0 : ℝ) < 1 from zero_lt_one⟩
  have hri := intrinsicInterior_eq_interior (hC.interior_nonempty_iff_affineSpan_eq_top.mp hcne)
  have hEq : polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} = A '' C := by
    have hN : normalCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} 0 =
        polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} := by
      ext w
      simp only [mem_normalCone, mem_polarCone, sub_zero]
    rw [← hN]
    ext w
    have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
    change w ∈ normalCone (innerₗ E) {d | ∀ i, innerₗ E d (a i) ≤ (fun _ => 0) i} 0 ↔ _
    rw [mem_normalCone_halfspaces_iff (fun _ => by simp)]
    simp only [innerₗ_apply_apply, inner_zero_left, sub_self, mul_zero,
      forall_true_iff, and_true, mem_image, C, Optimization.nonnegativeOrthant, mem_pi,
      mem_univ, true_implies, mem_Ici]
    rfl
  rw [hEq, hC.relint_image, hri, hi, mem_image]
  simp only [mem_pi, mem_univ, true_implies, mem_Ioi]
  rfl

/-- At a solution of a convex inequality-constrained VI satisfying Abadie's constraint
qualification, nondegeneracy is equivalent to existence of a strictly complementary
KKT multiplier. -/
theorem isNondegenerateVISolution_iff_exists_strictComplementarity
    {g : ι → E → ℝ} {F : E → E} {x : E}
    (hA : IsAbadiePoint (fun (_ : Fin 0) _ => 0) (fun _ _ => 0)
      g (fun j => fderiv ℝ (g j)) x)
    (hC : Convex ℝ (feasible (fun (_ : Fin 0) _ => 0) g))
    (hx : IsVariationalInequalitySolution F 0 0 (feasible (fun (_ : Fin 0) _ => 0) g) x) :
    IsNondegenerateVISolution (feasible (fun (_ : Fin 0) _ => 0) g) F x ↔
      ∃ l : ι → ℝ, IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) l ∧
        ∀ j, 0 < l j - g j x := by
  classical
  let I := {j : ι // j ∈ activeSet g x}
  let a (j : I) := gradient (g j) x
  let K := feasible (fun (_ : Fin 0) _ => (0 : ℝ)) g
  have hxK : x ∈ K := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hT : posTangentConeAt K x = {d | ∀ j, inner ℝ d (a j) ≤ 0} := by
    rw [hA.2]
    ext d
    simp only [mem_linearizationCone_iff, mem_ofPred_eq, Subtype.forall, a, I,
      ← toDual_gradient, toDual_apply_apply]
    constructor
    · rintro ⟨_, hd⟩ j hj
      rw [real_inner_comm]
      exact hd j hj
    · intro hd
      refine ⟨fun i => i.elim0, fun j hj => ?_⟩
      rw [real_inner_comm]
      exact hd j hj
  have hre : IsNondegenerateVISolution K F x ↔
      ∃ l : I → ℝ, (∀ j, 0 < l j) ∧ (∑ j, l j • a j) = -F x := by
    have hsol : IsVariationalInequalitySolution F 0 0 K x := hx
    have hnormal : normalCone (innerₗ E) K x = polarCone (innerₗ E) (posTangentConeAt K x) :=
      normalCone_eq_polarCone_posTangentConeAt hC hxK
    rw [IsNondegenerateVISolution, hnormal, hT]
    exact (and_iff_right hsol).trans (mem_intrinsicInterior_polarCone_halfspaces_iff a (-F x))
  change IsNondegenerateVISolution K F x ↔ _
  rw [hre]
  have hs (l : ι → ℝ) (hzero : ∀ j ∉ activeSet g x, l j = 0) :
      ∑ j : I, l j • a j = ∑ j, l j • gradient (g j) x := by
    exact (sum_eq_sum_activeSet (g := g) (x := x) (F := fun j => l j • gradient (g j) x)
      (fun j hj => by rw [hzero j hj, zero_smul])).symm
  constructor
  · rintro ⟨l, hp, hstat⟩
    let w (j : ι) : ℝ := if hj : j ∈ activeSet g x then l ⟨j, hj⟩ else 0
    have hzero (j : ι) (hj : j ∉ activeSet g x) : w j = 0 := dite_eq_right hj
    have hw (j : I) : w j = l j := dite_eq_left j.property
    have hstat' : ∑ j, w j • gradient (g j) x = -F x := by
      rw [← hs w hzero]
      simpa only [hw] using hstat
    refine ⟨w, isVIKKTPoint_iff.mpr ⟨hxK, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [vectorLagrangian]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hstat', add_neg_cancel]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · exact (hp ⟨j, hj⟩).le.trans_eq (hw ⟨j, hj⟩).symm
      · rw [hzero j hj]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, mul_zero]
      · rw [hzero j hj, zero_mul]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, sub_zero]
        exact (hw ⟨j, hj⟩).symm ▸ hp ⟨j, hj⟩
      · rw [hzero j hj, zero_sub, neg_pos]
        exact lt_of_le_of_ne ((mem_feasible.mp hxK).2 j) (mt mem_activeSet.mpr hj)
  · rintro ⟨l, hk, hspos⟩
    refine ⟨fun j => l j, fun j => ?_, ?_⟩
    · simpa only [mem_activeSet.mp j.property, sub_zero] using hspos j
    · rw [hs l (fun _ => hk.eq_zero_of_notMem_activeSet)]
      have hh := (isVIKKTPoint_iff.mp hk).2.1
      simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hh
      exact eq_neg_of_add_eq_zero_right hh

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- If a linear combination has a strictly positive coefficient vector, the generators
are independent exactly when every nonnegative coefficient vector for the same value
is strictly positive. A nontrivial null vector can be followed until one coefficient
first reaches zero. -/
private theorem linearIndependent_iff_positive_coefficients {a : ι → E} {l : ι → ℝ}
    (hl : ∀ j, 0 < l j) :
    LinearIndependent ℝ a ↔ ∀ w : ι → ℝ, (∀ j, 0 ≤ w j) →
      (∑ j, w j • a j) = ∑ j, l j • a j → ∀ j, 0 < w j := by
  classical
  constructor
  · intro h w _ hw j
    have hz : ∑ i, (w i - l i) • a i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hw, sub_self]
    have hj := (Fintype.linearIndependent_iff.mp h) (fun i => w i - l i) hz j
    rw [sub_eq_zero.mp hj]
    exact hl j
  · intro h
    by_contra hn
    obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
    obtain ⟨d, hd, hneg⟩ : ∃ d : ι → ℝ, (∑ i, d i • a i) = 0 ∧ ∃ i, d i < 0 := by
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · exact ⟨c, hc, j, hneg⟩
      · refine ⟨fun i => -c i, ?_, j, neg_neg_of_pos hpos⟩
        simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
    let J := {i | d i < 0}
    let ratio (i : ι) := l i / (-d i)
    obtain ⟨k, hk, hmin⟩ := Set.exists_min_image J ratio (Set.toFinite _) hneg
    let t := ratio k
    have ht : 0 < t := div_pos (hl k) (neg_pos.mpr hk)
    let w (i : ι) := l i + t * d i
    have hnonneg (i : ι) : 0 ≤ w i := by
      by_cases hi : i ∈ J
      · have hle := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i hi)
        change t * (-d i) ≤ l i at hle
        dsimp only [w]
        linarith
      · have hdi : 0 ≤ d i := le_of_not_gt hi
        exact add_nonneg (hl i).le (mul_nonneg ht.le hdi)
    have hsum : ∑ i, w i • a i = ∑ i, l i • a i := by
      simp only [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hd,
        smul_zero, add_zero]
    have hk0 : t * (-d k) = l k := div_mul_cancel₀ _ (neg_pos.mpr hk).ne'
    have hpos := h w hnonneg hsum k
    dsimp only [w] at hpos
    linarith

omit [FiniteDimensional ℝ E] in
/-- If one strictly complementary multiplier exists, all multipliers are strictly
complementary exactly when the active constraint gradients are independent. -/
theorem linearIndependent_activeGradients_iff_forall_strictComplementarity
    {g : ι → E → ℝ} {F : E → E} {x : E}
    (hex : ∃ l : ι → ℝ, IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) l ∧
      ∀ j, 0 < l j - g j x) :
    LinearIndependent ℝ (fun j : activeSet g x => gradient (g j) x) ↔
      ∀ l : ι → ℝ, IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) l →
        ∀ j, 0 < l j - g j x := by
  classical
  obtain ⟨l, hl, hlpos⟩ := hex
  let a (j : activeSet g x) := gradient (g j) x
  have hx := hl.mem_feasible
  have hstat {w : ι → ℝ} (hw : IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) w) :
      ∑ j : activeSet g x, w j • a j = -F x := by
    have heq := sum_eq_sum_activeSet (g := g) (x := x) (F := fun i => w i • gradient (g i) x)
      (fun i hi => by rw [hw.eq_zero_of_notMem_activeSet hi, zero_smul])
    change ∑ j : activeSet g x, w j • gradient (g j) x = -F x
    rw [← heq]
    have hs := (isVIKKTPoint_iff.mp hw).2.1
    simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs
  have hp (i : activeSet g x) : 0 < l i := by
    simpa only [mem_activeSet.mp i.property, sub_zero] using hlpos i
  rw [linearIndependent_iff_positive_coefficients (a := a) hp]
  constructor
  · intro h w hw j
    by_cases hj : j ∈ activeSet g x
    · rw [mem_activeSet.mp hj, sub_zero]
      exact h (fun i => w i) (fun i => hw.nonneg i) ((hstat hw).trans (hstat hl).symm) ⟨j, hj⟩
    · rw [hw.eq_zero_of_notMem_activeSet hj, zero_sub, neg_pos]
      exact lt_of_le_of_ne ((mem_feasible.mp hx).2 j) (mt mem_activeSet.mpr hj)
  · intro h w hwn hws j
    let q (i : ι) := if hi : i ∈ activeSet g x then w ⟨i, hi⟩ else 0
    have hq (i : activeSet g x) : q i = w i := dite_eq_left i.property
    have hzero (i : ι) (hi : i ∉ activeSet g x) : q i = 0 := dite_eq_right hi
    have hqsum : ∑ i, q i • gradient (g i) x = -F x := by
      rw [sum_eq_sum_activeSet (fun i hi => by rw [hzero i hi, zero_smul])]
      change ∑ i : activeSet g x, q i • a i = -F x
      simp only [hq]
      exact hws.trans (hstat hl)
    have hk : IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) q := by
      apply isVIKKTPoint_iff.mpr
      refine ⟨hx, ?_, ?_, ?_⟩
      · simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          hqsum, add_neg_cancel]
      · intro i
        by_cases hi : i ∈ activeSet g x
        · exact (hwn ⟨i, hi⟩).trans_eq (hq ⟨i, hi⟩).symm
        · rw [hzero i hi]
      · intro i
        by_cases hi : i ∈ activeSet g x
        · rw [mem_activeSet.mp hi, mul_zero]
        · rw [hzero i hi, zero_mul]
    simpa only [hq j, mem_activeSet.mp j.property, sub_zero] using h q hk j

end Constrained
