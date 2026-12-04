/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
import Numlib.Analysis.Variational.Inequality.Product.Projection

/-!
# Subanalytic graphs of product projectors
-/

open ProductVI Set

namespace RealAnalyticGeometry

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- The projector onto a nonempty product of closed convex sets has a
subanalytic graph if the graphs of its block projectors are subanalytic. -/
theorem isSubanalytic_graph_bestApprox_feasible {K : ∀ i, Set (E i)}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i))
    (hg : ∀ i, IsSubanalytic (range (fun x : E i => (x, bestApprox (K i) x)))) :
    IsSubanalytic (range (fun x : PiLp 2 E => (x, bestApprox (feasible K) x))) := by
  let f (i : ι) (q : PiLp 2 E × PiLp 2 E) := (q.1 i, q.2 i)
  let G (i : ι) := range (fun x : E i => (x, bestApprox (K i) x))
  have hf (i : ι) : AnalyticOnNhd ℝ (f i) univ := by
    let p := PiLp.proj (𝕜 := ℝ) 2 E i
    exact ((p.analyticOnNhd univ).comp analyticOnNhd_fst (mapsTo_univ _ _)).prod
      ((p.analyticOnNhd univ).comp analyticOnNhd_snd (mapsTo_univ _ _))
  have heq : range (fun x : PiLp 2 E => (x, bestApprox (feasible K) x)) = ⋂ i, f i ⁻¹' G i := by
    ext ⟨x, y⟩
    rw [mem_iInter]
    constructor
    · rintro ⟨z, hz⟩ i
      have hzx : z = x := congrArg Prod.fst hz
      subst z
      have hy : bestApprox (feasible K) x = y := congrArg Prod.snd hz
      exact ⟨x i, Prod.ext rfl ((bestApprox_feasible_apply hne hcl hcv x i).symm.trans
        (congrArg (fun v : PiLp 2 E => v i) hy))⟩
    · intro h
      refine ⟨x, Prod.ext rfl (PiLp.ext fun i => ?_)⟩
      obtain ⟨z, hz⟩ := h i
      have hzx : z = x i := congrArg Prod.fst hz
      subst z
      exact (bestApprox_feasible_apply hne hcl hcv x i).trans (congrArg Prod.snd hz)
  rw [heq]
  exact IsSubanalytic.iInter_finite (fun i => (hg i).preimage (hf i))

end RealAnalyticGeometry
