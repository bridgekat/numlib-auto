/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.NeumannMultigrid

/-!
# The Neumann transpose-restriction kernel

For (2.50) and Figure 2.4 of [elman2014finite], the even node values of a
vector in the restriction kernel are fixed by its midpoint values. This
gives the stated oscillatory basis. The stiffness-weighted kernel can
differ on the same grid.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Submodule
open scoped Matrix

noncomputable section

private def neumannEvenNode {n : ℕ} (j : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * (j : ℕ), by have := j.isLt; omega⟩

private def neumannMidpointNode {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩

private def neumannNodeSplit (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (Sum.elim neumannEvenNode neumannMidpointNode) (by
    constructor
    · rintro (j | i) (k | l) h
      · have hv := congrArg Fin.val h
        change 2 * (j : ℕ) = 2 * (k : ℕ) at hv
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have hv := congrArg Fin.val h
        change 2 * (j : ℕ) = 2 * (l : ℕ) + 1 at hv
        omega
      · have hv := congrArg Fin.val h
        change 2 * (i : ℕ) + 1 = 2 * (k : ℕ) at hv
        omega
      · have hv := congrArg Fin.val h
        change 2 * (i : ℕ) + 1 = 2 * (l : ℕ) + 1 at hv
        exact congrArg Sum.inr (Fin.ext (by omega))
    · intro i
      have hi := i.isLt
      by_cases h : (i : ℕ) % 2 = 0
      · exact ⟨Sum.inl ⟨(i : ℕ) / 2, by omega⟩, Fin.ext
          (by change 2 * ((i : ℕ) / 2) = i; omega)⟩
      · exact ⟨Sum.inr ⟨(i : ℕ) / 2, by omega⟩, Fin.ext
          (by change 2 * ((i : ℕ) / 2) + 1 = i; omega)⟩)

private theorem neumannLinearInterpolation_even (n : ℕ) (j k : Fin (n + 1)) :
    neumannLinearInterpolation n (neumannEvenNode j) k = if j = k then 1 else 0 := by
  by_cases he : j = k
  · subst k
    simp [neumannLinearInterpolation, neumannEvenNode]
  · have hn : (j : ℕ) ≠ (k : ℕ) := fun h => he (Fin.ext h)
    have h₁ : 2 * (j : ℕ) ≠ 2 * (k : ℕ) := by omega
    have h₂ : ¬ (2 * (j : ℕ) + 1 = 2 * (k : ℕ) ∨ 2 * (j : ℕ) = 2 * (k : ℕ) + 1) := by omega
    simp [neumannLinearInterpolation, neumannEvenNode, he, h₁, h₂]

private theorem neumannLinearInterpolation_midpoint (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    neumannLinearInterpolation n (neumannMidpointNode i) j =
      (if (j : ℕ) = i then 1 / 2 else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 / 2 else 0) := by
  change (if 2 * (i : ℕ) + 1 = 2 * (j : ℕ) then 1 else
    if (2 * (i : ℕ) + 1) + 1 = 2 * (j : ℕ) ∨ 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1
    then 1 / 2 else 0) = _
  split_ifs <;> first | omega | norm_num

private theorem neumannTranspose_mulVec (n : ℕ) (v : Fin (2 * n + 1) → ℝ) (j : Fin (n + 1)) :
    ((neumannLinearInterpolation n)ᵀ *ᵥ v) j = v (neumannEvenNode j) +
      ∑ i : Fin n,
        neumannLinearInterpolation n (neumannMidpointNode i) j * v (neumannMidpointNode i) := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply]
  rw [← Equiv.sum_comp (neumannNodeSplit n), Fintype.sum_sum_type]
  change (∑ k : Fin (n + 1), neumannLinearInterpolation n (neumannEvenNode k) j *
      v (neumannEvenNode k)) +
        (∑ i : Fin n, neumannLinearInterpolation n (neumannMidpointNode i) j *
          v (neumannMidpointNode i)) = _
  simp only [neumannLinearInterpolation_even, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The oscillation centered at a new midpoint has coefficients
$(1/2,-1,1/2)$ at its three neighboring fine-grid nodes. -/
def neumannMidpointOscillation (n : ℕ) (i : Fin n) (k : Fin (2 * n + 1)) : ℝ :=
  (if (k : ℕ) = 2 * (i : ℕ) then 1 / 2 else 0) -
    (if (k : ℕ) = 2 * (i : ℕ) + 1 then 1 else 0) +
    (if (k : ℕ) = 2 * (i : ℕ) + 2 then 1 / 2 else 0)

private theorem neumannMidpointOscillation_even (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    neumannMidpointOscillation n i (neumannEvenNode j) =
      neumannLinearInterpolation n (neumannMidpointNode i) j := by
  rw [neumannLinearInterpolation_midpoint]
  change ((if 2 * (j : ℕ) = 2 * (i : ℕ) then (1 / 2 : ℝ) else 0) -
      (if 2 * (j : ℕ) = 2 * (i : ℕ) + 1 then 1 else 0) +
        (if 2 * (j : ℕ) = 2 * (i : ℕ) + 2 then 1 / 2 else 0)) = _
  have h₀ : 2 * (j : ℕ) = 2 * (i : ℕ) ↔ (j : ℕ) = i := by omega
  have h₁ : 2 * (j : ℕ) ≠ 2 * (i : ℕ) + 1 := by omega
  have h₂ : 2 * (j : ℕ) = 2 * (i : ℕ) + 2 ↔ (j : ℕ) = (i : ℕ) + 1 := by omega
  simp only [h₀, h₁, h₂, ite_false, sub_zero]

private theorem neumannMidpointOscillation_odd (n : ℕ) (i k : Fin n) :
    neumannMidpointOscillation n i (neumannMidpointNode k) = if i = k then -1 else 0 := by
  change ((if 2 * (k : ℕ) + 1 = 2 * (i : ℕ) then (1 / 2 : ℝ) else 0) -
      (if 2 * (k : ℕ) + 1 = 2 * (i : ℕ) + 1 then 1 else 0) +
        (if 2 * (k : ℕ) + 1 = 2 * (i : ℕ) + 2 then 1 / 2 else 0)) = _
  have h₀ : 2 * (k : ℕ) + 1 ≠ 2 * (i : ℕ) := by omega
  have h₁ : 2 * (k : ℕ) + 1 = 2 * (i : ℕ) + 1 ↔ i = k := by rw [Fin.ext_iff]; omega
  have h₂ : 2 * (k : ℕ) + 1 ≠ 2 * (i : ℕ) + 2 := by omega
  simp only [h₀, h₁, h₂, ite_false, zero_sub, add_zero]
  split_ifs <;> norm_num

private theorem neumannMidpointOscillation_in_kernel (n : ℕ) (i : Fin n) :
    neumannMidpointOscillation n i ∈ LinearMap.ker (neumannLinearInterpolation n)ᵀ.mulVecLin := by
  rw [LinearMap.mem_ker]
  ext j
  change ((neumannLinearInterpolation n)ᵀ *ᵥ neumannMidpointOscillation n i) j = 0
  rw [neumannTranspose_mulVec, neumannMidpointOscillation_even]
  simp only [neumannMidpointOscillation_odd, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_neg, mul_one, add_neg_cancel]

/-- Equation (2.50) and Figure 2.4 of [elman2014finite]. The centered
midpoint oscillations form a basis of the transpose restriction kernel. -/
theorem poissonNeumannTransfer_kernel (n : ℕ) :
    LinearIndependent ℝ (neumannMidpointOscillation n) ∧
      LinearMap.ker (neumannLinearInterpolation n)ᵀ.mulVecLin =
        Submodule.span ℝ (Set.range (neumannMidpointOscillation n)) := by
  constructor
  · refine Fintype.linearIndependent_iff.2 fun a ha k => ?_
    have h := congrFun ha (neumannMidpointNode k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neumannMidpointOscillation_odd,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_neg, mul_one,
      Pi.zero_apply, neg_eq_zero] at h
    exact h
  · apply le_antisymm
    · intro v hv
      have hnode (j : Fin (n + 1)) : v (neumannEvenNode j) +
          ∑ i : Fin n, neumannLinearInterpolation n (neumannMidpointNode i) j *
            v (neumannMidpointNode i) = 0 := by
        have h := congrFun (LinearMap.mem_ker.1 hv) j
        change ((neumannLinearInterpolation n)ᵀ *ᵥ v) j = 0 at h
        rwa [neumannTranspose_mulVec] at h
      have he : v = ∑ i : Fin n, (-v (neumannMidpointNode i)) • neumannMidpointOscillation n i := by
        funext k
        obtain ⟨j, rfl⟩ := (neumannNodeSplit n).surjective k
        rcases j with j | j
        · change v (neumannEvenNode j) =
            (∑ i : Fin n, (-v (neumannMidpointNode i)) • neumannMidpointOscillation n i)
              (neumannEvenNode j)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neumannMidpointOscillation_even,
            neg_mul]
          calc
            _ = -(∑ i : Fin n, neumannLinearInterpolation n (neumannMidpointNode i) j *
                v (neumannMidpointNode i)) := (eq_neg_iff_add_eq_zero).2 (hnode j)
            _ = _ := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_comm]
        · change v (neumannMidpointNode j) =
            (∑ i : Fin n, (-v (neumannMidpointNode i)) • neumannMidpointOscillation n i)
              (neumannMidpointNode j)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neumannMidpointOscillation_odd,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_neg, mul_one,
            neg_neg]
      rw [he]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 (neumannMidpointOscillation_in_kernel n))

/-- An endpoint-inclusive interval example where transpose restriction
annihilates a midpoint oscillation while the stiffness-weighted
restriction gives a nonzero vector. -/
theorem poissonNeumannTransfer_kernel_stiffness_counterexample :
    let A : Matrix (Fin 5) (Fin 5) ℝ :=
      !![1, -1, 0, 0, 0;
         -1, 2, -1, 0, 0;
         0, -1, 2, -1, 0;
         0, 0, -1, 2, -1;
         0, 0, 0, -1, 1]
    let w := neumannMidpointOscillation 2 0
    (neumannLinearInterpolation 2)ᵀ *ᵥ w = 0 ∧
      (((neumannLinearInterpolation 2)ᵀ *ᵥ (A *ᵥ w)) (1 : Fin 3)) = 1 / 4 := by
  dsimp only
  refine ⟨LinearMap.mem_ker.1 (neumannMidpointOscillation_in_kernel 2 0), ?_⟩
  norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, neumannLinearInterpolation,
    neumannMidpointOscillation, Fin.sum_univ_succ]

end
end ElmanSilvesterWathen.Chapter02
