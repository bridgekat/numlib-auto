/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SmallSublevels
import Numlib.Analysis.Variational.Inequality.Sensitivity.CompositeRange
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Field convergence for composite complementarity

Source: [facchinei2003finite], Volume II, Exercise 9.5.18, printed page 882.
-/

open Bornology Complementarity Filter InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

variable {n m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)

/-- The boundedness and common field limit in Exercise 9.5.18 follow if
the merit tends to zero. The intermediate map needs continuity and strong
monotonicity on the linear range. -/
theorem exercise_9_5_18_of_tendsto_merit_zero {A : E →L[ℝ] H} {G : H → H} {b : E}
    (hG : IsStronglyMonotoneOn G (range A)) (hGc : ContinuousOn G (range A))
    (hne : {x | IsNonlinearSolution (CompositeVI.field A G b) x}.Nonempty)
    (hB : IsBounded {x | IsNonlinearSolution (CompositeVI.field A G b) x})
    {x : ℕ → E}
    (hm : Tendsto (fun k ↦ fischerBurmeisterMerit (CompositeVI.field A G b) (x k))
      atTop (𝓝 0)) :
    IsBounded (range x) ∧
      ∃ p : E, CompositeVI.field A G b '' {x | IsNonlinearSolution (CompositeVI.field A G b) x} =
        {p} ∧ Tendsto (fun k ↦ CompositeVI.field A G b (x k)) atTop (𝓝 p) := by
  let F := CompositeVI.field A G b
  have hF := CompositeVI.continuous_field hGc b
  have hG' := CompositeVI.strictlyMonotone_of_strong hG
  have hmono : IsMonotoneOperatorOn F univ := by
    rw [isMonotoneOperatorOn_iff]
    intro u _ v _
    have he : F u - F v = A.adjoint (G (A u) - G (A v)) := by
      simp [F, CompositeVI.field, map_sub]
    rw [he, A.adjoint_inner_left, map_sub]
    by_cases h : A u = A v
    · simp [h]
    · exact (hG' (mem_range_self u) (mem_range_self v) h).le
  have hP := (ProductVI.isPStarOnWith_of_monotone hmono zero_lt_one).isPZeroOn
  obtain ⟨η, hη, hsub⟩ := exists_pos_isBounded_fischerBurmeisterMerit_sublevel hF hP hne hB
  have hxB := isBounded_range_of_tendsto_fischerBurmeisterMerit_zero hη hsub hm
  obtain ⟨u, hu⟩ := hne
  let bb : CompositeVI.solvabilityRange (nonnegOrthant (Fin n)) A G :=
    ⟨b, ⟨u, isVariationalInequalitySolution_iff_isNonlinearSolution.mpr hu⟩⟩
  have hAu {v : E} (hv : IsNonlinearSolution F v) : A v = CompositeVI.solutionImage bb :=
    ((CompositeVI.isSolution_iff hG' bb v).mp
      (isVariationalInequalitySolution_iff_isNonlinearSolution.mpr hv)).1
  have hvalue {v : E} (hv : IsNonlinearSolution F v) : F v = F u := by
    unfold F CompositeVI.field
    rw [hAu hv, hAu hu]
  refine ⟨hxB, F u, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_singleton_iff.mpr (hvalue hv)
    · exact singleton_subset_iff.mpr ⟨u, hu, rfl⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨a, _, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hxB
      (x := x ∘ ns) (fun k ↦ mem_range_self (ns k))
    have hma := hm.comp (hns.comp hφ.tendsto_atTop)
    have hcont : Continuous (fischerBurmeisterMerit F) := by
      rw [funext (fischerBurmeisterMerit_eq_sum F)]
      apply continuous_finsetSum
      intro i _
      unfold fischerBurmeister
      let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have hp := P.continuous
      have hq := hp.comp hF
      exact ((((hp.pow 2).add (hq.pow 2)).sqrt.sub hp).sub hq |>.pow 2).div_const 2
    have hzero : fischerBurmeisterMerit F a = 0 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.comp ha) hma
    have hRa : fischerBurmeisterResidual F a = 0 := by
      unfold fischerBurmeisterMerit at hzero
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp hzero).resolve_right
        (by norm_num)))
    have haS := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mpr hRa
    exact ⟨φ, hvalue haS ▸ (hF.continuousAt.tendsto.comp ha)⟩

end FacchineiPang.Chapter09
