/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.TensorLagrange

/-!
# Tensor nodal traces under signed coordinate permutations
-/

namespace Approximation.TensorLagrange

open Polynomial

noncomputable section

variable {𝕜 ι κ : Type*}

section
variable [Field 𝕜] [Fintype κ] [DecidableEq κ]

private theorem eval_basis_reflect (v : κ → 𝕜) (r : Equiv.Perm κ)
    (hr : ∀ j, v (r j) = -v j) (a : κ) (x : 𝕜) :
    (Lagrange.basis Finset.univ v (r a)).eval (-x) =
      (Lagrange.basis Finset.univ v a).eval x := by
  symm
  simp only [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_bij (fun j _ => r j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (r.injective h)
  · intro j _ l _ h
    exact r.injective h
  · intro j hj
    refine ⟨r.symm j, ?_, r.apply_symm_apply j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (by rw [← h, r.apply_symm_apply])
  · intro j _
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, hr]
    rw [show -v a - -v j = -(v a - v j) by ring,
      show -x - -v j = -(x - v j) by ring, inv_neg, neg_mul_neg]

end

/-- Reorder and reflect coordinate values according to the signed coordinate map. -/
def signedReindex [Neg 𝕜] (σ : Equiv.Perm ι) (rev : ι → Bool) (x : ι → 𝕜) : ι → 𝕜 :=
  fun j => if rev j then -x (σ j) else x (σ j)

/-- The corresponding permutation of grid indices for a reflection-symmetric axis. -/
def signedNodeReindex (r : Equiv.Perm κ) (σ : Equiv.Perm ι) (rev : ι → Bool) :
    Equiv.Perm (ι → κ) :=
  (Equiv.piCongrLeft' (fun _ : ι => κ) σ.symm).trans
    (Equiv.piCongrRight fun j => if rev j then r else Equiv.refl κ)

/-- The permuted node index at coordinate $j$ is $a(\sigma(j))$, with the permutation $r$ applied
when the coordinate is reversed. -/
@[simp]
theorem signedNodeReindex_apply (r : Equiv.Perm κ) (σ : Equiv.Perm ι) (rev : ι → Bool)
    (a : ι → κ) (j : ι) :
    signedNodeReindex r σ rev a j = if rev j then r (a (σ j)) else a (σ j) := by
  cases h : rev j <;> simp [signedNodeReindex, h]

variable [Field 𝕜]

/-- Signed coordinate changes preserve the physical correspondence of tensor nodes. -/
theorem node_signedNodeReindex (v : κ → 𝕜) (r : Equiv.Perm κ)
    (hr : ∀ j, v (r j) = -v j) (σ : Equiv.Perm ι) (rev : ι → Bool) (a : ι → κ) :
    node v (signedNodeReindex r σ rev a) = signedReindex σ rev (node v a) := by
  funext j
  cases h : rev j <;> simp [node, signedReindex, h, hr]

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Tensor nodal shapes commute with the signed coordinate map and the
corresponding permutation of nodal indices. -/
theorem shape_signedNodeReindex (v : κ → 𝕜) (r : Equiv.Perm κ)
    (hr : ∀ j, v (r j) = -v j) (σ : Equiv.Perm ι) (rev : ι → Bool)
    (a : ι → κ) (x : ι → 𝕜) :
    shape v (signedNodeReindex r σ rev a) (signedReindex σ rev x) = shape v a x := by
  classical
  unfold shape
  calc
    _ = ∏ j, (Lagrange.basis Finset.univ v (a (σ j))).eval (x (σ j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      cases h : rev j <;> simp [signedReindex, h, eval_basis_reflect v r hr]
    _ = _ := σ.prod_comp Finset.univ
      (fun j => (Lagrange.basis Finset.univ v (a j)).eval (x j)) (fun _ _ => Finset.mem_univ _)

/-- A tensor shape vanishes on any grid coordinate plane off its own grid index. -/
theorem shape_eq_zero_of_off_coordinate (v : κ → 𝕜) (a : ι → κ) {i : ι} {b : κ}
    (ha : a i ≠ b) {x : ι → 𝕜} (hx : x i = v b) : shape v a x = 0 := by
  unfold shape
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hx, Lagrange.eval_basis_of_ne ha (Finset.mem_univ b)]

/-- Tensor interpolation on a coordinate face uses only data on that face.
A signed permutation of the axes transports the second chart and its grid indices. -/
theorem nodalInterp_eq_of_signedReindex_on_face [DecidableEq ι] (v : κ → 𝕜) (r : Equiv.Perm κ)
    (hr : ∀ j, v (r j) = -v j) (σ : Equiv.Perm ι) (rev : ι → Bool) (fixed : ι → Option κ)
    {f g : (ι → 𝕜) → 𝕜}
    (hfg : ∀ a, (∀ i b, fixed i = some b → a i = b) →
      f (node v a) = g (node v (signedNodeReindex r σ rev a)))
    {x : ι → 𝕜} (hx : ∀ i b, fixed i = some b → x i = v b) :
    nodalInterp (node v) (shape v) f x =
      nodalInterp (node v) (shape v) g (signedReindex σ rev x) := by
  classical
  simp only [nodalInterp_apply]
  calc
    _ = ∑ a, shape v a x • g (node v (signedNodeReindex r σ rev a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : ∀ i b, fixed i = some b → a i = b
      · rw [hfg a ha]
      · push Not at ha
        obtain ⟨i, b, hb, hne⟩ := ha
        rw [shape_eq_zero_of_off_coordinate v a hne (hx i b hb)]
        simp
    _ = ∑ a, shape v (signedNodeReindex r σ rev a) (signedReindex σ rev x) •
        g (node v (signedNodeReindex r σ rev a)) := by
      simp only [shape_signedNodeReindex v r hr]
    _ = _ := (signedNodeReindex r σ rev).sum_comp Finset.univ
      (fun a => shape v a (signedReindex σ rev x) • g (node v a)) (fun _ _ => Finset.mem_univ _)

end

end Approximation.TensorLagrange
