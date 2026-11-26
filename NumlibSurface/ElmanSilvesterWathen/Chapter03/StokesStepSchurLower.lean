/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepTentSpectrum
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# The smallest pressure Schur eigenvalue on the backward-facing step

Both diagonal pressure differences at a free vertex come directly
from the two velocity components of the assembled transpose divergence.
Adjacent row pairs give alternating pressure chains reaching the open
outlet. A discrete Poincaré inequality on each chain controls the full
pressure norm, including the cells upstream of the step.

## Deviations from the source

* **Remark 3.31** of [elman2014finite]. On this fitted step family the
  least pressure Schur eigenvalue has matching quadratic mesh scaling.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

private theorem chain_sq_le (u : ℕ → ℝ) {L N : ℕ} (hu : u N = 0) :
    (∑ i ∈ Finset.Ico L N, u i ^ 2) ≤
      (N : ℝ) ^ 2 * ∑ i ∈ Finset.Ico L N, (u i - u (i + 1)) ^ 2 := by
  let E := ∑ i ∈ Finset.Ico L N, (u i - u (i + 1)) ^ 2
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htel (i : ℕ) (hi : i ≤ N) : (∑ j ∈ Finset.Ico i N, (u j - u (j + 1))) = u i := by
    rw [Finset.sum_Ico_eq_sub _ hi, Finset.sum_range_sub', Finset.sum_range_sub', hu]
    ring
  have hpoint (i : ℕ) (hi : i ∈ Finset.Ico L N) : u i ^ 2 ≤ (N : ℝ) * E := by
    obtain ⟨hil, hin⟩ := Finset.mem_Ico.mp hi
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.Ico i N)
      (fun _ => 1) (fun j => u j - u (j + 1))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [htel i hin.le, Nat.card_Ico] at hcs
    have hsub : (∑ j ∈ Finset.Ico i N, (u j - u (j + 1)) ^ 2) ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_Ico.mpr ⟨hil.trans (Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2⟩) (fun _ _ _ => sq_nonneg _)
    exact hcs.trans (mul_le_mul (by exact_mod_cast Nat.sub_le N i) hsub
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN)
  calc
    _ ≤ ∑ _ ∈ Finset.Ico L N, (N : ℝ) * E := Finset.sum_le_sum fun i hi => hpoint i hi
    _ = ((N - L : ℕ) : ℝ) * ((N : ℝ) * E) := by simp [nsmul_eq_mul, Nat.card_Ico]
    _ ≤ (N : ℝ) * ((N : ℝ) * E) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N L) (mul_nonneg hN hE)
    _ = _ := by rw [pow_two, mul_assoc]

private theorem interlaced_sq_le (u v : ℕ → ℝ) {L N : ℕ} (hu : u N = 0) (hv : v N = 0) :
    (∑ i ∈ Finset.Ico L N, (u i ^ 2 + v i ^ 2)) ≤
      (N : ℝ) ^ 2 * ∑ i ∈ Finset.Ico L N,
        ((u i - v (i + 1)) ^ 2 + (v i - u (i + 1)) ^ 2) := by
  let a (i : ℕ) := if i % 2 = 0 then u i else v i
  let b (i : ℕ) := if i % 2 = 0 then v i else u i
  have ha : a N = 0 := by simp [a, hu, hv]
  have hb : b N = 0 := by simp [b, hu, hv]
  have h₀ (i : ℕ) : a i ^ 2 + b i ^ 2 = u i ^ 2 + v i ^ 2 := by
    by_cases h : i % 2 = 0 <;> simp [a, b, h, add_comm]
  have h₁ (i : ℕ) :
      (a i - a (i + 1)) ^ 2 + (b i - b (i + 1)) ^ 2 =
        (u i - v (i + 1)) ^ 2 + (v i - u (i + 1)) ^ 2 := by
    by_cases hi : i % 2 = 0
    · have hn : (i + 1) % 2 ≠ 0 := by omega
      simp [a, b, hi, hn]
    · have hn : (i + 1) % 2 = 0 := by omega
      simp [a, b, hi, hn, add_comm]
  have h := add_le_add (chain_sq_le a (L := L) ha) (chain_sq_le b (L := L) hb)
  rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib] at h
  simpa only [h₀, h₁] using h

private theorem pair_cover (f : ℕ → ℝ) {L H : ℕ} (hLH : L + 2 ≤ H) :
    (∑ j ∈ Finset.Ico L H, f j ^ 2) ≤
      ∑ j ∈ Finset.Ico L (H - 1), (f j ^ 2 + f (j + 1) ^ 2) := by
  have htop : H - 1 + 1 = H := by omega
  have h12 : H - 2 + 1 = H - 1 := by omega
  have hsum := Finset.sum_Ico_add_eq_sum_Ico_add_one (show L ≤ H - 1 by omega)
    (fun j => f j ^ 2)
  rw [htop] at hsum
  have hlast := Finset.single_le_sum (s := Finset.Ico L (H - 1))
    (f := fun j => f (j + 1) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_Ico.mpr (show L ≤ H - 2 ∧ H - 2 < H - 1 by omega))
  rw [h12] at hlast
  rw [← hsum, Finset.sum_add_distrib]
  exact add_le_add_right hlast _

private def stepDiagonalSq {m : ℕ} (p : StokesStepCell m → ℝ) (j i : ℕ) : ℝ :=
  (stokesStepPressureAt p i j - stokesStepPressureAt p (i + 1) (j + 1)) ^ 2 +
    (stokesStepPressureAt p i (j + 1) - stokesStepPressureAt p (i + 1) j) ^ 2

private theorem stepPressure_outside_col {m : ℕ} (p : StokesStepCell m → ℝ) {i j : ℕ}
    (hi : 6 * m ≤ i) : stokesStepPressureAt p i j = 0 := by
  unfold stokesStepPressureAt
  rw [dite_eq_right (not_lt_of_ge hi)]

private theorem stepPressure_mask_zero {m : ℕ} (p : StokesStepCell m → ℝ) {i j : ℕ}
    (hi : i < m) (hj : j < m) : stokesStepPressureAt p i j = 0 := by
  unfold stokesStepPressureAt
  have h : ¬ (m ≤ i ∨ m ≤ j) := by omega
  split_ifs <;> rfl

private theorem stepPressure_at_cell {m : ℕ} (p : StokesStepCell m → ℝ) (c : StokesStepCell m) :
    stokesStepPressureAt p c.val.1.val c.val.2.val = p c := by
  unfold stokesStepPressureAt
  rw [dite_eq_left c.val.1.isLt, dite_eq_left c.val.2.isLt, dite_eq_left c.property]

private theorem stepBand_sq_le {m : ℕ} (p : StokesStepCell m → ℝ) {L J H : ℕ}
    (hJH : J + 2 ≤ H) :
    (∑ j ∈ Finset.Ico J H, ∑ i ∈ Finset.Ico L (6 * m), stokesStepPressureAt p i j ^ 2) ≤
      ((6 * m : ℕ) : ℝ) ^ 2 *
        ∑ j ∈ Finset.Ico J (H - 1), ∑ i ∈ Finset.Ico L (6 * m), stepDiagonalSq p j i := by
  have hrow :
      (∑ j ∈ Finset.Ico J H, ∑ i ∈ Finset.Ico L (6 * m), stokesStepPressureAt p i j ^ 2) ≤
        ∑ j ∈ Finset.Ico J (H - 1), ∑ i ∈ Finset.Ico L (6 * m),
          (stokesStepPressureAt p i j ^ 2 + stokesStepPressureAt p i (j + 1) ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_comm
      (s := Finset.Ico J (H - 1)) (t := Finset.Ico L (6 * m))]
    exact Finset.sum_le_sum fun i _ => pair_cover (stokesStepPressureAt p i) hJH
  refine hrow.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact interlaced_sq_le (fun i => stokesStepPressureAt p i j)
    (fun i => stokesStepPressureAt p i (j + 1))
    (stepPressure_outside_col p le_rfl) (stepPressure_outside_col p le_rfl)

private theorem stepPressure_sum_on_bands {m : ℕ} (p : StokesStepCell m → ℝ) :
    (∑ c, p c ^ 2) =
      (∑ j ∈ Finset.Ico 0 m, ∑ i ∈ Finset.Ico m (6 * m), stokesStepPressureAt p i j ^ 2) +
        ∑ j ∈ Finset.Ico m (2 * m), ∑ i ∈ Finset.Ico 0 (6 * m), stokesStepPressureAt p i j ^ 2 := by
  classical
  let I := Fin (6 * m) × Fin (2 * m)
  let mask (c : I) : Prop := m ≤ c.1.val ∨ m ≤ c.2.val
  let f (c : I) := stokesStepPressureAt p c.1.val c.2.val ^ 2
  have hp : (∑ c, p c ^ 2) = ∑ c : I, f c := by
    have hf : (∑ c ∈ Finset.univ.filter mask, f c) =
        ∑ c : StokesStepCell m, f c.val :=
      Finset.sum_subtype _ (by simp [mask]) f
    have he : (∑ c ∈ Finset.univ.filter mask, f c) = ∑ c : I, f c := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c _ hc
      have hnot : ¬ (m ≤ c.1.val ∨ m ≤ c.2.val) := by simpa [mask] using hc
      simp [f, stepPressure_mask_zero p (by omega : c.1.val < m) (by omega : c.2.val < m)]
    simp only [f, stepPressure_at_cell] at hf
    exact hf.symm.trans he
  let F (j : ℕ) := ∑ i ∈ Finset.Ico 0 (6 * m), stokesStepPressureAt p i j ^ 2
  have hfull : (∑ c : I, f c) = ∑ j ∈ Finset.Ico 0 (2 * m), F j := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hi (j : Fin (2 * m)) :
        (∑ i : Fin (6 * m), f (i, j)) = F j.val := by
      simp only [f, F, Nat.Ico_zero_eq_range]
      exact Fin.sum_univ_eq_sum_range (fun i => stokesStepPressureAt p i j.val ^ 2) (6 * m)
    simp only [hi, Nat.Ico_zero_eq_range]
    exact Fin.sum_univ_eq_sum_range F (2 * m)
  have hshort (j : ℕ) (hj : j ∈ Finset.Ico 0 m) :
      F j = ∑ i ∈ Finset.Ico m (6 * m), stokesStepPressureAt p i j ^ 2 := by
    unfold F
    rw [← Finset.sum_Ico_consecutive (fun i => stokesStepPressureAt p i j ^ 2)
      (Nat.zero_le m) (by omega : m ≤ 6 * m)]
    have hzero : (∑ i ∈ Finset.Ico 0 m, stokesStepPressureAt p i j ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [stepPressure_mask_zero p (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hj).2]
    rw [hzero, zero_add]
  rw [hp, hfull, ← Finset.sum_Ico_consecutive F (Nat.zero_le m) (by omega : m ≤ 2 * m)]
  exact congrArg (fun t : ℝ => t + ∑ j ∈ Finset.Ico m (2 * m), F j)
    (Finset.sum_congr rfl hshort)

private def stepChainSites (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 0 (m - 1) ×ˢ Finset.Ico m (6 * m)) ∪
    (Finset.Ico m (2 * m - 1) ×ˢ Finset.Ico 0 (6 * m))

private theorem stepChainSites_sum {m : ℕ} (p : StokesStepCell m → ℝ) :
    (∑ s ∈ stepChainSites m, stepDiagonalSq p s.1 s.2) =
      (∑ j ∈ Finset.Ico 0 (m - 1), ∑ i ∈ Finset.Ico m (6 * m), stepDiagonalSq p j i) +
        ∑ j ∈ Finset.Ico m (2 * m - 1), ∑ i ∈ Finset.Ico 0 (6 * m), stepDiagonalSq p j i := by
  unfold stepChainSites
  rw [Finset.sum_union]
  · simp only [Finset.sum_product]
  · rw [Finset.disjoint_left]
    intro s ha hb
    simp only [Finset.mem_product, Finset.mem_Ico] at ha hb
    omega

private def stepChainVertex {m : ℕ} (s : ↥(stepChainSites m)) : StokesStepFreeNode m := by
  have hs := s.property
  have hb : s.val.2 + 1 ≤ 6 * m ∧ s.val.1 + 1 < 2 * m ∧
      (m < s.val.2 + 1 ∨ m < s.val.1 + 1) := by
    simp only [stepChainSites, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at hs
    omega
  exact ⟨(⟨s.val.2 + 1, by omega⟩, ⟨s.val.1 + 1, by omega⟩),
    Nat.succ_pos _, Nat.succ_pos _, hb.2.1, hb.2.2⟩

private def stepChainVertexEmbedding (m : ℕ) : ↥(stepChainSites m) ↪ StokesStepFreeNode m where
  toFun := stepChainVertex
  inj' := by
    intro s t h
    have h₀ : s.val.2 + 1 = t.val.2 + 1 :=
      congrArg (fun v : StokesStepFreeNode m => v.val.1.val) h
    have h₁ : s.val.1 + 1 = t.val.1 + 1 :=
      congrArg (fun v : StokesStepFreeNode m => v.val.2.val) h
    exact Subtype.ext (Prod.ext (by omega) (by omega))

private theorem stepChainVertex_diagonal {m : ℕ} (p : StokesStepCell m → ℝ)
    (s : ↥(stepChainSites m)) :
    let g := (stokesStepDivergence m)ᵀ *ᵥ p
    let v := stepChainVertex s
    g (0, v) ^ 2 + g (1, v) ^ 2 = stokesStepWidth m ^ 2 / 2 * stepDiagonalSq p s.val.1 s.val.2 := by
  intro g v
  have h₀ := stokesStepDivergence_transpose_row p v 0
    (i := s.val.2) (j := s.val.1) rfl rfl
  have h₁ := stokesStepDivergence_transpose_row p v 1
    (i := s.val.2) (j := s.val.1) rfl rfl
  simp only [ite_true] at h₀
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h₁
  dsimp only [g]
  rw [h₀, h₁]
  unfold stepDiagonalSq
  ring

private theorem stepChainSites_control {m : ℕ} (p : StokesStepCell m → ℝ) :
    let g := (stokesStepDivergence m)ᵀ *ᵥ p
    stokesStepWidth m ^ 2 / 2 * (∑ s ∈ stepChainSites m, stepDiagonalSq p s.1 s.2) ≤ g ⬝ᵥ g := by
  classical
  intro g
  let E := stepChainVertexEmbedding m
  let H (v : StokesStepFreeNode m) := g (0, v) ^ 2 + g (1, v) ^ 2
  have hlocal (s : ↥(stepChainSites m)) :
      stokesStepWidth m ^ 2 / 2 * stepDiagonalSq p s.val.1 s.val.2 = H (E s) :=
    (stepChainVertex_diagonal p s).symm
  calc
    _ = ∑ s ∈ stepChainSites m, stokesStepWidth m ^ 2 / 2 * stepDiagonalSq p s.1 s.2 :=
      Finset.mul_sum _ _ _
    _ = ∑ s ∈ (stepChainSites m).attach, H (E s) := by
      rw [← Finset.sum_attach (stepChainSites m) (fun s =>
        stokesStepWidth m ^ 2 / 2 * stepDiagonalSq p s.1 s.2)]
      exact Finset.sum_congr rfl fun s _ => hlocal s
    _ = ∑ v ∈ (stepChainSites m).attach.map E, H v :=
      (Finset.sum_map _ E H).symm
    _ ≤ ∑ v, H v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      simp only [H, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pow_two,
        Finset.sum_add_distrib]

/-- The exact assembled transpose divergence controls the pressure
coefficient norm with the correct mesh dependence. -/
theorem stokesStepDivergence_transpose_norm_sq_lower {m : ℕ} (hm : 2 ≤ m)
    (p : StokesStepCell m → ℝ) :
    let h := stokesStepWidth m
    let g := (stokesStepDivergence m)ᵀ *ᵥ p
    h ^ 4 / 72 * (p ⬝ᵥ p) ≤ g ⬝ᵥ g := by
  intro h g
  have hP : p ⬝ᵥ p ≤ ((6 * m : ℕ) : ℝ) ^ 2 *
      (∑ s ∈ stepChainSites m, stepDiagonalSq p s.1 s.2) := by
    simp only [dotProduct, ← pow_two]
    rw [stepPressure_sum_on_bands, stepChainSites_sum, mul_add]
    exact add_le_add (stepBand_sq_le p (L := m) (J := 0) (H := m) (by omega))
      (stepBand_sq_le p (L := 0) (J := m) (H := 2 * m) (by omega))
  have hwidth : (m : ℝ) * h = 1 := mul_inv_cancel₀ (by positivity)
  have hc : h ^ 4 / 72 * ((6 * m : ℕ) : ℝ) ^ 2 = h ^ 2 / 2 := by
    push_cast
    calc
      _ = (h ^ 2 / 2) * ((m : ℝ) * h) ^ 2 := by ring
      _ = _ := by rw [hwidth, one_pow, mul_one]
  calc
    _ ≤ (h ^ 4 / 72) * (((6 * m : ℕ) : ℝ) ^ 2 *
        (∑ s ∈ stepChainSites m, stepDiagonalSq p s.1 s.2)) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (h ^ 2 / 2) * (∑ s ∈ stepChainSites m, stepDiagonalSq p s.1 s.2) := by
      rw [← mul_assoc, hc]
    _ ≤ _ := stepChainSites_control p

private def squareCornerOffset (a : Fin 4) : ℕ × ℕ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)] a

private theorem stepVertex_offset {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) (a : Fin 4) :
    (stokesStepRectangle hm c).vertex a =
      stokesStepVertex m (c.val.1.val + (squareCornerOffset a).1)
        (c.val.2.val + (squareCornerOffset a).2) := by
  fin_cases a <;> norm_num [squareCornerOffset, stokesStepRectangle_vertex]

private theorem corner_scatter_sq_le {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) (b : Fin 2) (a : Fin 4) :
    (∑ c, stokesStepVelocityNodalData z b ((stokesStepRectangle hm c).vertex a) ^ 2) ≤
      ∑ v : StokesStepFreeNode m, z (b, v) ^ 2 := by
  classical
  let i (c : StokesStepCell m) := c.val.1.val + (squareCornerOffset a).1
  let j (c : StokesStepCell m) := c.val.2.val + (squareCornerOffset a).2
  simp only [stepVertex_offset hm, stokesStepVelocityNodalData_vertex_sq hm]
  change (∑ c : StokesStepCell m, ∑ v : StokesStepFreeNode m,
    if i c = v.val.1.val ∧ j c = v.val.2.val then z (b, v) ^ 2 else 0) ≤ _
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : ∃ c, i c = v.val.1.val ∧ j c = v.val.2.val
  · obtain ⟨c, hc⟩ := hv
    rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro d _ hdc
      apply ite_eq_right
      intro hd
      apply hdc
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (Nat.add_right_cancel (hd.1.trans hc.1.symm))
      · exact Fin.ext (Nat.add_right_cancel (hd.2.trans hc.2.symm))
    · simp
  · have hz : (∑ c : StokesStepCell m,
        if i c = v.val.1.val ∧ j c = v.val.2.val then z (b, v) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [ite_eq_right (fun h => hv ⟨c, h⟩)]
    rw [hz]
    exact sq_nonneg _

/-- The exact physical velocity stiffness is at most four times the
Euclidean coefficient norm squared on the full fitted mixed step. -/
theorem stokesStepVelocityStiffness_coeffBound {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) :
    z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z) ≤ 4 * (z ⬝ᵥ z) := by
  let f (b : Fin 2) (c : StokesStepCell m) (a : Fin 4) :=
    stokesStepVelocityNodalData z b ((stokesStepRectangle hm c).vertex a)
  have hform : z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z) =
      ∑ b : Fin 2, ∑ c, f b c ⬝ᵥ (rectangleQ1Stiffness (stokesStepRectangle hm c) *ᵥ f b c) := by
    rw [stokesStepVelocityStiffness_quadratic hm]
    exact Finset.sum_congr rfl fun b _ => stokesRectangleQ1_gradNorm_sq_eq_cellEnergy_sum
      (stokesStepQ1Mesh hm) (stokesStepVelocityNodalData z b)
  rw [hform]
  calc
    _ ≤ ∑ b : Fin 2, ∑ c : StokesStepCell m, ∑ a : Fin 4, f b c a ^ 2 :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        squareQ1_cellEnergy_le_sum_sq (stokesStepRectangle hm c) rfl (f b c)
    _ = ∑ b : Fin 2, ∑ a : Fin 4, ∑ c : StokesStepCell m, f b c a ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ b : Fin 2, ∑ _ : Fin 4, ∑ v : StokesStepFreeNode m, z (b, v) ^ 2 :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => corner_scatter_sq_le hm z b a
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, ← Finset.mul_sum, dotProduct, Fintype.sum_prod_type, ← pow_two]

private theorem stepSchur_least_euclidean {m : ℕ} (hm : 0 < m) (p : StokesStepCell m → ℝ) :
    let A := stokesStepVelocityStiffness hm
    let B := stokesStepDivergence m
    let g := Bᵀ *ᵥ p
    (g ⬝ᵥ g) / 4 ≤ p ⬝ᵥ (stokesPressureSchur A B *ᵥ p) := by
  intro A B g
  let S := stokesPressureSchur A B
  have hA : A.PosDef := stokesStepVelocityStiffness_posDef hm
  have hS : 0 ≤ p ⬝ᵥ (S *ᵥ p) := by
    simpa only [star_trivial] using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg p
  by_cases hg : g = 0
  · simpa [hg] using hS
  have hgp : 0 < g ⬝ᵥ g := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hg
  have hgA : 0 < g ⬝ᵥ (A *ᵥ g) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hg
  have hpB : p ⬝ᵥ (B *ᵥ g) = g ⬝ᵥ g := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec]
  have hv := (stokesPressureSchur_isGreatest hA B p).2 (Set.mem_range_self g)
  change |p ⬝ᵥ (B *ᵥ g)| / Real.sqrt (g ⬝ᵥ (A *ᵥ g)) ≤ Real.sqrt (p ⬝ᵥ (S *ᵥ p)) at hv
  rw [hpB, abs_of_pos hgp] at hv
  have he := (div_le_iff₀ (Real.sqrt_pos.mpr hgA)).mp hv
  have hsq := pow_le_pow_left₀ hgp.le he 2
  rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hgA.le, pow_two] at hsq
  have hbound := hsq.trans
    (mul_le_mul_of_nonneg_left (stokesStepVelocityStiffness_coeffBound hm g) hS)
  rw [← mul_assoc] at hbound
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    ((mul_le_mul_iff_left₀ hgp).mp hbound)

private theorem stepSchurPressureMass_form {m : ℕ} (p : StokesStepCell m → ℝ) :
    p ⬝ᵥ (stokesStepPressureMass m *ᵥ p) = stokesStepWidth m ^ 2 * (p ⬝ᵥ p) := by
  rw [stokesStepPressureMass, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The assembled unstabilized Schur quadratic is bounded below by
$h^2/288$ times the physical pressure mass on every fitted step grid
with at least two cells through the inlet height. -/
theorem stokesStepSchur_quadratic_lower {m : ℕ} (hm : 2 ≤ m) (p : StokesStepCell m → ℝ) :
    let S := stokesPressureSchur (stokesStepVelocityStiffness (show 0 < m by omega))
      (stokesStepDivergence m)
    stokesStepWidth m ^ 2 / 288 * (p ⬝ᵥ (stokesStepPressureMass m *ᵥ p)) ≤
      p ⬝ᵥ (S *ᵥ p) := by
  intro S
  let g := (stokesStepDivergence m)ᵀ *ᵥ p
  rw [stepSchurPressureMass_form]
  calc
    _ = (stokesStepWidth m ^ 4 / 72 * (p ⬝ᵥ p)) / 4 := by ring
    _ ≤ (g ⬝ᵥ g) / 4 := div_le_div_of_nonneg_right
      (stokesStepDivergence_transpose_norm_sq_lower hm p) (by norm_num)
    _ ≤ _ := stepSchur_least_euclidean (by omega) p

private theorem stepSchurPressureMass_posDef {m : ℕ} (hm : 0 < m) :
    (stokesStepPressureMass m).PosDef :=
  Matrix.PosDef.one.smul (by unfold stokesStepWidth; positivity)

/-- Every eigenvalue of the full physical step pencil is at least
$h^2/288$. The lower bound has the same mesh order as the tent upper bound. -/
theorem stokesStepSchur_eigenvalues_lower {m : ℕ} (hm : 2 ≤ m) :
    have hS := stokesStepSchur_posDef hm
    have hQ := stepSchurPressureMass_posDef (show 0 < m by omega)
    ∀ i : Fin (Fintype.card (StokesStepCell m)),
      stokesStepWidth m ^ 2 / 288 ≤ pencilEigenvalues hS.1 hQ i := by
  intro hS hQ i
  let S := stokesPressureSchur (stokesStepVelocityStiffness (show 0 < m by omega))
    (stokesStepDivergence m)
  let Q := stokesStepPressureMass m
  have hmem : pencilEigenvalues hS.1 hQ i ∈ pencilSpectrum S Q := by
    rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
    exact ⟨i, rfl⟩
  obtain ⟨p, hp⟩ := (mem_pencilSpectrum_iff_exists S Q _).mp hmem
  have hpQ : 0 < p ⬝ᵥ (Q *ᵥ p) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp.1
  have hb := stokesStepSchur_quadratic_lower hm p
  change stokesStepWidth m ^ 2 / 288 * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) at hb
  rw [hp.2, dotProduct_smul, smul_eq_mul] at hb
  exact (mul_le_mul_iff_left₀ hpQ).mp hb

/-- The least eigenvalue of the physical pressure pencil is of precise
quadratic mesh order on the fitted backward-facing step. -/
theorem remark_3_31_step_leastEigenvalue_quadratic {m : ℕ} (hm : 8 ≤ m) :
    have hS := stokesStepSchur_posDef (show 2 ≤ m by omega)
    have hQ := stepSchurPressureMass_posDef (show 0 < m by omega)
    ∃ i : Fin (Fintype.card (StokesStepCell m)), i.val + 1 = Fintype.card (StokesStepCell m) ∧
      stokesStepWidth m ^ 2 / 288 ≤ pencilEigenvalues hS.1 hQ i ∧
        pencilEigenvalues hS.1 hQ i ≤ 384 * stokesStepWidth m ^ 2 := by
  intro hS hQ
  obtain ⟨i, hi, hu⟩ := remark_3_31_step_tentEnvelope_quadratic (m := m) (k := 1) (by omega)
    (by omega)
  refine ⟨i, hi, stokesStepSchur_eigenvalues_lower (show 2 ≤ m by omega) i, ?_⟩
  simpa only [Nat.cast_one, one_add_one_eq_two, show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (96 : ℝ) * 4 = 384 by norm_num] using (hu i le_rfl).2

/-- For any fixed number of eigenvalues and any positive threshold there
are arbitrarily fine fitted meshes on which all those bottom eigenvalues
lie below the threshold. A gap after a fixed index therefore cannot be
uniform in the mesh width. -/
theorem remark_3_31_step_no_fixed_index_gap {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∃ hm : 2 ≤ m,
      have hS := stokesStepSchur_posDef hm
      have hQ := stepSchurPressureMass_posDef (show 0 < m by omega)
      ∃ i : Fin (Fintype.card (StokesStepCell m)), i.val + k = Fintype.card (StokesStepCell m) ∧
        ∀ j, i ≤ j → pencilEigenvalues hS.1 hQ j < ε := by
  let C : ℝ := 96 * ((k : ℝ) + 1) ^ 2
  let N := max m₀ (4 * (k + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨m, hb⟩ := exists_nat_gt (C / ε + (N : ℝ) + 1)
  have hN : N ≤ m := by
    have hnum : (N : ℝ) ≤ (m : ℝ) := by linarith only [hb, div_nonneg hC hε.le]
    exact_mod_cast hnum
  have hfine : 4 * (k + 1) ≤ m := (le_max_right _ _).trans hN
  have hm : 2 ≤ m := by omega
  obtain ⟨i, hi, hu⟩ := remark_3_31_step_tentEnvelope_quadratic hk hfine
  refine ⟨m, (le_max_left _ _).trans hN, hm, i, hi, fun j hj => (hu j hj).2.trans_lt ?_⟩
  have hmpos : (0 : ℝ) < m := by positivity
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hs : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg hmpos.le (sub_nonneg.mpr hmone)]
  have ht : C / ε < (m : ℝ) := by
    have hN₀ : (0 : ℝ) ≤ N := by positivity
    linarith only [hb, hN₀]
  change C * stokesStepWidth m ^ 2 < ε
  rw [stokesStepWidth, inv_pow, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).mpr
  have hct := (div_lt_iff₀ hε).mp ht
  rw [mul_comm (m : ℝ) ε] at hct
  exact hct.trans_le (mul_le_mul_of_nonneg_left hs hε.le)

end
end ElmanSilvesterWathen.Chapter03
