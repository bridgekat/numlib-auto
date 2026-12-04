/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Coercivity

/-!
# Euclidean projection on a finite product
-/

open Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- Euclidean projection onto a nonempty product of closed convex sets
is given coordinatewise by the block projectors. -/
theorem bestApprox_feasible_apply {K : ∀ i, Set (E i)}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i)) (x : PiLp 2 E) (i : ι) :
    bestApprox (feasible K) x i = bestApprox (K i) (x i) := by
  let p : PiLp 2 E := WithLp.toLp 2 (fun j => bestApprox (K j) (x j))
  obtain ⟨a, ha⟩ := hne
  have hne' (j : ι) : (K j).Nonempty := ⟨a j, ha j⟩
  have he : bestApprox (feasible K) x = p := by
    apply (bestApprox_eq_iff ⟨a, ha⟩ (isClosed_feasible hcl) (convex_feasible hcv)).mpr
    refine ⟨fun j => bestApprox_mem (hne' j) (hcl j) (hcv j) _, fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun j _ =>
      inner_sub_bestApprox_le_zero (hne' j) (hcl j) (hcv j) (x j) (y j) (hy j)
  rw [he]

end ProductVI
