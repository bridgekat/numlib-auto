/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.PolyhedralCriticalStability

/-!
# Stability on finite products of polyhedra
-/

open AffineVI ConvexAnalysis Filter Set Topology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]
  {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E} {a : PiLp 2 E}

local notation "V" => PiLp 2 E

omit [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)] in
/-- A finite product of polyhedra is polyhedral. -/
theorem polyhedral_feasible [Finite ι] (hK : ∀ i, Polyhedral (K i)) : Polyhedral (feasible K) := by
  rw [show feasible K = ⋂ i, (PiLp.projₗ (𝕜 := ℝ) (β := E) 2 i) ⁻¹' K i by
    ext x
    simp [feasible, PiLp.projₗ]]
  exact polyhedral_iInter fun i => (hK i).comap (PiLp.projₗ (𝕜 := ℝ) (β := E) 2 i)

/-- The critical cone of a VI solution on a product of polyhedra splits
into a product of critical cones defined with the component normals. -/
theorem criticalConeAt_feasible_eq (hK : ∀ i, Polyhedral (K i))
    (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a) :
    criticalConeAt (feasible K) a (-F a) =
      feasible (fun i => criticalConeAt (K i) (a i) (-F a i)) := by
  have hvi := isVariationalInequalitySolution_zero_zero_pi_iff.mp ha
  have htan (v : V) : v ∈ posTangentConeAt (feasible K) a ↔
      ∀ i, v i ∈ posTangentConeAt (K i) (a i) := by
    rw [(polyhedral_feasible hK).mem_posTangentConeAt_iff_eventually_ray ha.1]
    simp only [feasible, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, eventually_all]
    exact forall_congr' fun i =>
      ((hK i).mem_posTangentConeAt_iff_eventually_ray (hvi i).1).symm
  ext v
  rw [mem_criticalConeAt, htan, inner_neg_right, neg_eq_zero, PiLp.inner_apply]
  constructor
  · rintro ⟨ht, hz⟩ i
    have hn (j : ι) : 0 ≤ inner ℝ (v j) (F a j) := by
      rw [real_inner_comm]
      exact inner_nonneg_on_posTangentConeAt (hvi j).2 (ht j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (Finset.mem_univ i)
    exact ⟨ht i, by simpa only [mem_ofPred_eq, inner_neg_right, neg_eq_zero] using hi⟩
  · intro h
    refine ⟨fun i => (h i).1, Finset.sum_eq_zero fun i _ => ?_⟩
    have hi := (mem_criticalConeAt.mp (h i)).2
    rwa [inner_neg_right, neg_eq_zero] at hi

/-- A VI on a finite product of polyhedra with semicopositive critical
derivative is stable exactly when the critical pair has trivial kernel. -/
theorem isVIStableSolution_iff_isRZero_of_isSemicopositiveOn
    (d : BrouwerDegree V) (hK : ∀ i, Polyhedral (K i))
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F a)
    (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    (hA : IsSemicopositiveOn (fderiv ℝ F a).toLinearMap (criticalConeAt (feasible K) a (-F a))) :
    IsVIStableSolution (feasible K) F a ↔
      IsRZero (criticalConeAt (feasible K) a (-F a)) (fderiv ℝ F a).toLinearMap := by
  let _ : ∀ i, CompleteSpace (E i) := fun i => FiniteDimensional.completeSpace ℝ (E i)
  let A := (fderiv ℝ F a).toLinearMap
  have hProd := polyhedral_feasible hK
  have hvi := isVariationalInequalitySolution_zero_zero_pi_iff.mp ha
  have hcone (i : ι) : ∃ C : PointedCone ℝ (E i),
      criticalConeAt (K i) (a i) (-F a i) = (C : Set (E i)) ∧ IsClosed (C : Set (E i)) := by
    let fi : E i → E i := fun _ => F a i
    have hvi' : IsVariationalInequalitySolution fi 0 0 (K i) (a i) :=
      isVariationalInequalitySolution_zero_zero_iff.mpr (hvi i)
    obtain ⟨C, he, hcl⟩ := (hK i).exists_closed_projectionCriticalCone
      ⟨a i, (hvi i).1⟩ (a i - F a i)
    rw [(hK i).projectionCriticalCone_eq_criticalConeAt_of_isSolution hvi'] at he
    exact ⟨C, he, hcl⟩
  choose C hC hcl using hcone
  have he : criticalConeAt (feasible K) a (-F a) = (feasibleCone C : Set V) := by
    rw [criticalConeAt_feasible_eq hK ha]
    change feasible _ = feasible _
    congr 1
    funext i
    exact hC i
  refine ⟨fun h => hProd.isRZero_of_isVISemistableSolution hF hFd h.1, fun hR => ?_⟩
  apply hProd.isVIStableSolution_of_isRZero_regularized d hF ha hFd
  intro τ hτ
  rcases hτ.eq_or_lt with h0 | hpos
  · simpa only [← h0, zero_smul, add_zero] using hR
  · rw [he] at hA ⊢
    exact (hA.isStrictlySemicopositiveOn_add_id hpos).isRZero hcl

end ProductVI
