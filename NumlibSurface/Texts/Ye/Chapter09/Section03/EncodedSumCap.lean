/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NonnegativeVertexCore
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedCondition
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCapStationarity

/-!
# Ye, Section 9.3.3: An explicit binary cap

A basis inverse bound controls every extreme point of a full-row-rank
encoded standard-form system. Its extreme-point hull then provides a
dominating cap computable from the dimensions and input entry width.
-/

namespace Ye

open Matrix Set

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The binary exponent bounding the sum at a basic feasible point. -/
def sumCapExponent (D : EncodedLinearProgram m n) : ℕ :=
  Fintype.card m ^ 2 + 4 * Fintype.card m + Fintype.card n + 2 * D.bitSize

/-- A basic feasible point of an encoded standard-form system has
coordinate sum bounded by its explicit binary width. -/
theorem basicFeasible_sum_le_sumCap (D : EncodedLinearProgram m n)
    {B : Set n} {x : n → ℝ} (hx : D.toLinearProgram.IsBasicFeasible B x) :
    (∑ i, x i) ≤ (2 : ℝ) ^ D.sumCapExponent := by
  classical
  obtain ⟨e⟩ := exists_basis_equiv hx.1
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let G := D.toLinearProgram.A.submatrix id f
  let v : m → ℝ := x ∘ f
  have hLI : LinearIndependent ℝ Gᵀ.row := hx.1.1.linearIndependent.comp e e.injective
  have hU : IsUnit G := mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr hLI)
  have hdet : G.det ≠ 0 := isUnit_iff_ne_zero.mp (G.isUnit_iff_isUnit_det.mp hU)
  have hf : Function.extend f v (0 : n → ℝ) = x := by
    funext i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [f.injective.extend_apply]
      rfl
    · have hiB : i ∉ B := by
        intro hiB
        exact hi ⟨e.symm ⟨i, hiB⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hiB⟩)⟩
      rw [Function.extend_apply' _ _ _ hi]
      exact (hx.2.2 i hiB).symm
  have hb : G *ᵥ v = D.toLinearProgram.b := by
    rw [show G = D.toLinearProgram.A.submatrix id f from rfl]
    rw [submatrix_mulVec_eq_comp_mulVec_extend _ _ f.injective, Function.comp_id, hf]
    exact hx.2.1.1
  have hv : v = G⁻¹ *ᵥ D.toLinearProgram.b := by
    rw [← hb, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  let M := Fintype.card m
  let N := Fintype.card n
  let E := M ^ 2 + 3 * M + D.bitSize
  let L := (2 : ℝ) ^ (E + D.bitSize)
  have hG (i j : m) : |G⁻¹ i j| ≤ (2 : ℝ) ^ E :=
    D.inverseEntry_le (Function.Embedding.refl m) f hdet i j
  have hq (j : m) : |D.toLinearProgram.b j| ≤ (2 : ℝ) ^ D.bitSize := by
    have hbit : (D.b j).bitSize ≤ ∑ i, (D.b i).bitSize :=
      Finset.single_le_sum (f := fun i ↦ (D.b i).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    refine (D.b j).abs_value_le_pow.trans (pow_le_pow_right₀ (by norm_num) ?_)
    have hwidth : (∑ i, (D.b i).bitSize) ≤ D.bitSize := by unfold bitSize; omega
    exact hbit.trans hwidth
  have hvb (i : m) : v i ≤ (M : ℝ) * L := calc
    _ = ∑ j, G⁻¹ i j * D.toLinearProgram.b j := congrFun hv i
    _ ≤ ∑ _j : m, L := by
      apply Finset.sum_le_sum
      intro j _
      have hj := mul_le_mul (hG i j) (hq j) (abs_nonneg _) (by positivity)
      rw [← pow_add] at hj
      calc
        _ ≤ |G⁻¹ i j * D.toLinearProgram.b j| := le_abs_self _
        _ ≤ L := by
          rw [abs_mul]
          exact hj
    _ = _ := by simp [M]
  have hcoord (j : n) : x j ≤ (M : ℝ) * L := by
    by_cases hj : j ∈ B
    · let i := e.symm ⟨j, hj⟩
      have hij : v i = x j := congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩))
      simpa only [hij] using hvb i
    · rw [hx.2.2 j hj]
      positivity
  calc
    _ ≤ ∑ _j : n, (M : ℝ) * L := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (N : ℝ) * ((M : ℝ) * L) := by simp [N]
    _ ≤ 2 ^ N * (2 ^ M * L) := by
      have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
      have hM : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast M.lt_two_pow_self.le
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← pow_add, ← pow_add]
      congr 1
      dsimp [N, M, E, sumCapExponent]
      omega

/-- The binary cap on the extreme-point sums dominates the original
encoded feasible set, for a full-row-rank system. -/
theorem primalFeasible_has_dominating_sumCap (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin) :
    ∀ x ∈ D.toLinearProgram.primalFeasible,
      ∃ u ∈ D.toLinearProgram.primalFeasible,
        u ≤ x ∧ (∑ j, u j) ≤ (2 : ℝ) ^ D.sumCapExponent := by
  let S := D.toLinearProgram.primalFeasible
  let f : (n → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have happly (v : n → ℝ) : f v = ∑ j, v j := by simp [f, LinearMap.sum_apply]
  have hc := D.toLinearProgram.polyhedral_primalFeasible
  have hpos : S ⊆ Ici 0 := fun _ hz ↦ hz.2
  intro x hx
  obtain ⟨u, hu, hul⟩ := ConvexAnalysis.exists_convexHull_extremePoints_le_of_subset_nonnegative
    hc.convex hc.isClosed hpos hx
  have huS : u ∈ S :=
    convexHull_min (fun _ hv ↦ extremePoints_subset hv) hc.convex hu
  have hsub : S.extremePoints ℝ ⊆ f ⁻¹' Iic ((2 : ℝ) ^ D.sumCapExponent) := by
    intro v hv
    obtain ⟨B, hB⟩ := (D.toLinearProgram.exists_basicFeasible_iff_mem_extremePoints hA).2 hv
    change f v ≤ _
    rw [happly]
    exact D.basicFeasible_sum_le_sumCap hB
  have hI : Convex ℝ (f ⁻¹' Iic ((2 : ℝ) ^ D.sumCapExponent)) := (convex_Iic _).linear_preimage f
  have huf := convexHull_min hsub hI hu
  change f u ≤ _ at huf
  rw [happly] at huf
  exact ⟨u, huS, hul, huf⟩

end EncodedLinearProgram

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- In the original GLCP standard-form encoding, a full-row-rank
equality formulation has a dominating cap of explicitly bounded width. -/
theorem glcpSumCapDominates_of_encoded (D : EncodedLinearProgram m (n ⊕ n ⊕ d))
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    (hA : D.toLinearProgram.A = glcpPotentialConstraint A B C) (hb : D.toLinearProgram.b = q)
    (hr : Function.Surjective D.toLinearProgram.A.mulVecLin) :
    glcpSumCapDominates A B C q ((2 : ℝ) ^ D.sumCapExponent + 1) := by
  have hfeas (v : GlcpPotentialPoint n d) :
      glcpPotentialCoordinates v ∈ D.toLinearProgram.primalFeasible ↔ v ∈ glcpFeasible A B C q := by
    rw [LinearProgram.mem_primalFeasible, hA, hb]
    exact glcpPhaseIProgram_feasible_iff
  intro x hx
  obtain ⟨v, hv, hvl, hsv⟩ := D.primalFeasible_has_dominating_sumCap hr _
    ((hfeas x).2 hx)
  let u : GlcpPotentialPoint n d := (fun i ↦ v (Sum.inl i),
    fun i ↦ v (Sum.inr (Sum.inl i)), fun i ↦ v (Sum.inr (Sum.inr i)))
  have huv : glcpPotentialCoordinates u = v := by
    funext i
    rcases i with i | (i | i) <;> rfl
  refine ⟨u, (hfeas u).1 (huv.symm ▸ hv), huv.symm ▸ hvl, ?_⟩
  have he : glcpSumCapTotal u = ∑ j, glcpPotentialCoordinates u j := by
    simp [glcpSumCapTotal, glcpPotentialCoordinates, Fintype.sum_sum_type, add_assoc]
  rw [he, huv]
  exact hsv.trans_lt (lt_add_of_pos_right _ zero_lt_one)

end Ye
