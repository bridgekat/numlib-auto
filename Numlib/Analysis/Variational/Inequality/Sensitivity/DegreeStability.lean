/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.ExistenceStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation

/-!
# Stability of VI solution sets from nonzero degree
-/

open Bornology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- The normal-map zeros are the images of VI solutions under $x \mapsto x-F(x)$. -/
theorem variationalInequalityNormalMap_zeroSet_eq_image_solutions [CompleteSpace E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) :
    (variationalInequalityNormalMap K F) ⁻¹' {0} =
      (fun x => x - F x) '' {y | IsVariationalInequalitySolution F 0 0 K y} := by
  ext z
  change variationalInequalityNormalMap K F z = 0 ↔
    z ∈ (fun x => x - F x) '' {y | IsVariationalInequalitySolution F 0 0 K y}
  constructor
  · intro hz
    obtain ⟨hsol, he⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hz
    exact ⟨bestApprox K z, hsol, he.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hzero := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hx
    have hp : bestApprox K (x - F x) = x := (sub_eq_zero.mp hzero).symm
    simp only [variationalInequalityNormalMap, hp]
    abel

/-- A bounded open set containing all normal-map zeros and having nonzero
degree gives solvability under appropriately small weighted field perturbations. -/
theorem hasVariationalInequalityPerturbationExistence_of_normalMap_degree_ne_zero
    [FiniteDimensional ℝ E] (d : BrouwerDegree E)
    (hKne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    {Ω : Set E} (ho : IsOpen Ω) (hb : IsBounded Ω)
    (hsub : (variationalInequalityNormalMap K F) ⁻¹' {0} ⊆ Ω)
    (hdeg : d.value (variationalInequalityNormalMap K F) Ω 0 ≠ 0) :
    HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  have hP : Continuous P := (lipschitzWith_bestApprox hKne hcl hK).continuous
  have hN : Continuous N := continuousOn_univ.mp
    (continuousOn_variationalInequalityNormalMap hKne hcl hK hF
      (fun z _ => bestApprox_mem hKne hcl hK z))
  have hSsub : S ⊆ P '' Ω := by
    intro x hx
    obtain ⟨z, he, hz⟩ :=
      (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hKne hcl hK).mp hx
    exact ⟨z, hsub hz, he.symm⟩
  have hSb : IsBounded S := ((hb.isCompact_closure.image hP).isBounded.subset
    ((image_mono subset_closure : P '' Ω ⊆ P '' closure Ω))).subset hSsub
  apply HasVariationalInequalityPerturbationExistence.weighted_of_uniform_of_isBounded _ hSb
  intro U hU hSU
  let V := Ω ∩ P ⁻¹' U
  have hVo : IsOpen V := ho.inter (hU.preimage hP)
  have hVb : IsBounded V := hb.subset inter_subset_left
  have hVsub {z : E} (hz : N z = 0) : z ∈ V :=
    ⟨hsub hz, hSU ((variationalInequalityNormalMap_eq_zero_iff hKne hcl hK).mp hz).1⟩
  have hΩa : BrouwerDegree.Admissible N Ω 0 := by
    refine ⟨ho, hb, hN.continuousOn, ?_⟩
    rintro ⟨z, hz, hzero⟩
    exact hz.2 (ho.interior_eq.symm ▸ hsub hzero)
  have hVa : BrouwerDegree.Admissible N V 0 := by
    refine ⟨hVo, hVb, hN.continuousOn, ?_⟩
    rintro ⟨z, hz, hzero⟩
    exact hz.2 (hVo.interior_eq.symm ▸ hVsub hzero)
  have hVd : d.value N V 0 ≠ 0 := by
    rw [← d.excision hΩa inter_subset_left hVo (fun _ _ hz => hVsub hz)]
    exact hdeg
  have hfrontier : IsCompact (frontier V) :=
    hVb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hclN : IsClosed (N '' frontier V) := (hfrontier.image hN).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclN.isOpen_compl 0 hVa.2.2.2
  refine ⟨ε, hε, fun G hG hg => ?_⟩
  have hnormalG : Continuous (variationalInequalityNormalMap K G) :=
    ((hG.comp hP).add continuous_id).sub hP
  have hPV : MapsTo P (closure V) (K ∩ closure U) := by
    intro z hz
    have hPcl : closure V ⊆ P ⁻¹' closure U :=
      closure_minimal (fun _ hx => subset_closure hx.2) (isClosed_closure.preimage hP)
    exact ⟨bestApprox_mem hKne hcl hK z, hPcl hz⟩
  have hclose (z : E) (hz : z ∈ frontier V) :
      dist (variationalInequalityNormalMap K G z) (N z) < dist (N z) 0 := by
    have hei : ε ≤ dist (N z) 0 :=
      le_of_not_gt fun h => (hball (mem_ball.mpr h)) (mem_image_of_mem N hz)
    change dist (variationalInequalityNormalMap K G z) (variationalInequalityNormalMap K F z) < _
    rw [dist_variationalInequalityNormalMap_eq_dist, dist_eq_norm]
    have he : ‖G (P z) - F (P z)‖ < ε := by
      simpa only [Pi.one_apply, mul_one] using hg (P z) (hPV (frontier_subset_closure hz))
    exact he.trans_le hei
  obtain ⟨hGa, he⟩ := d.admissible_and_value_eq_of_boundary_close hVa hnormalG.continuousOn hclose
  obtain ⟨z, hz, hzero⟩ := d.exists_preimage_of_value_ne_zero hGa (he ▸ hVd)
  exact ⟨P z, hz.2, ((variationalInequalityNormalMap_eq_zero_iff hKne hcl hK).mp hzero).1⟩

/-- For a semistable VI, a nonzero normal index at one solution suffices
for stability of the solution set. -/
theorem IsVariationalInequalitySemistable.isStable_of_normalMap_index_ne_zero
    [FiniteDimensional ℝ E] (d : BrouwerDegree E) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hs : IsVariationalInequalitySemistable K F) {a : E}
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    (hind : d.index (variationalInequalityNormalMap K F) (a - F a) ≠ 0) :
    IsVariationalInequalityStable K F := by
  refine ⟨hs, fun U hU hSU => ?_⟩
  obtain ⟨ε, hε, h⟩ :=
    exists_pos_forall_exists_variationalInequalitySolution_of_normalMap_index_ne_zero
      d hcl hK ha (hU.mem_nhds (hSU ha)) hind
  exact ⟨ε, hε, fun G hG hclose =>
    h G hG.continuousOn fun x hx => hclose x ⟨hx.1, subset_closure hx.2⟩⟩
