/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiberCardinality
import Numlib.Analysis.Analytic.SemianalyticGraphLimits
import NumlibSurface.Texts.Ye.Chapter08.Section04.CentralPath

/-!
# Ye, Section 8.4.3: Central-path endpoints for semianalytic fields

This module proves the convergence in Theorem 8.26(iv) of [ye1997interior] under an extra
hypothesis. A semianalytic graph of the homogeneous field yields a semianalytic
graph of the central path. The one-sided graph limit theorem then
identifies the whole path near zero with the limit from any cluster.
-/

open Filter Set Topology Complementarity Complementarity.InteriorPoint RealAnalyticGeometry
open scoped RealInnerProductSpace Topology

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))

/-- The homogeneous central path has semianalytic graph whenever the
positive-domain graph of the homogeneous field is semianalytic. -/
theorem isSemianalytic_homogeneousMcpCentralPath {f : V → V}
    (hf : IsSemianalytic (W₊.graphOn (homogeneousMcpField f))) :
    IsSemianalytic {q : ℝ × (W × W) |
      q.1 ∈ Ioc (0 : ℝ) 1 ∧ q.2 ∈ homogeneousMcpCentralPath f q.1} := by
  let E := ℝ × (W × W)
  let r := homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes)
  have hX : AnalyticOnNhd ℝ (fun q : E ↦ q.2.1) univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hS : AnalyticOnNhd ℝ (fun q : E ↦ q.2.2) univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hF : IsSemianalytic {q : E | q.2.1 ∈ W₊ ∧
      homogeneousMcpField f q.2.1 = q.2.2 - q.1 • r} := by
    have hR : AnalyticOnNhd ℝ (fun q : E ↦ q.2.2 - q.1 • r) univ :=
      hS.sub (analyticOnNhd_fst.smul analyticOnNhd_const)
    convert hf.preimage (hX.prod hR) using 1
    ext q
    change (_ ∧ _) ↔ (q.2.1, q.2.2 - q.1 • r) ∈ W₊.graphOn _
    rw [mem_graphOn]
  have hxi (i : n ⊕ Unit) : AnalyticOnNhd ℝ (fun q : E ↦ q.2.1 i) univ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticOnNhd univ).comp hX (mapsTo_univ _ _)
  have hsi (i : n ⊕ Unit) : AnalyticOnNhd ℝ (fun q : E ↦ q.2.2 i) univ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticOnNhd univ).comp hS (mapsTo_univ _ _)
  have hSP : IsSemianalytic (⋂ i : n ⊕ Unit, {q : E | 0 < q.2.2 i}) :=
    IsSemianalytic.iInter_finite fun i ↦ isSemianalytic_setOf_lt analyticOnNhd_const (hsi i)
  have hProd : IsSemianalytic (⋂ i : n ⊕ Unit, {q : E | q.2.1 i * q.2.2 i = q.1}) :=
    IsSemianalytic.iInter_finite fun i ↦
      isSemianalytic_setOf_eq ((hxi i).mul (hsi i)) analyticOnNhd_fst
  have hθgt : IsSemianalytic {q : E | 0 < q.1} :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst
  have hθle : IsSemianalytic {q : E | q.1 ≤ 1} :=
    isSemianalytic_setOf_le analyticOnNhd_fst analyticOnNhd_const
  convert (hθgt.inter hθle).inter (hF.inter (hSP.inter hProd)) using 1
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_Ioc, mem_homogeneousMcpCentralPath]
  have hprod_iff : coordProduct q.2.1 q.2.2 = q.1 • homogeneousMcpOnes ↔
      ∀ i, q.2.1 i * q.2.2 i = q.1 := by
    constructor
    · intro h i
      have hi := congrArg (fun v : W ↦ v i) h
      simpa only [PiLp.smul_apply, smul_eq_mul, homogeneousMcpOnes_apply, mul_one, coordProduct]
        using hi
    · intro h
      apply PiLp.ext
      intro i
      simpa only [PiLp.smul_apply, smul_eq_mul, homogeneousMcpOnes_apply, mul_one, coordProduct]
        using h i
  have hres_iff : homogeneousMcpResidual f q.2 = q.1 • r ↔
      homogeneousMcpField f q.2.1 = q.2.2 - q.1 • r := by
    change q.2.2 - homogeneousMcpField f q.2.1 = q.1 • r ↔ _
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm (q.1 • r)]
    exact eq_comm
  rw [hprod_iff, hres_iff]
  change _ ∧ (q.2.1 ∈ W₊ ∧ q.2.2 ∈ W₊) ∧ _ ↔
    (0 < q.1 ∧ q.1 ≤ 1) ∧
      (q.2.1 ∈ W₊ ∧ homogeneousMcpField f q.2.1 = q.2.2 - q.1 • r) ∧
      (∀ i, 0 < q.2.2 i) ∧ ∀ i, q.2.1 i * q.2.2 i = q.1
  rw [mem_interior_nonnegOrthant_iff (x := q.2.2)]
  tauto

/-- **Theorem 8.26(iv)** of [ye1997interior], endpoint under a semianalytic
homogeneous field graph. The whole path tends to a maximal complementary
solution as the positive parameter tends to zero.

**Correction.** The source asserts convergence of the path without the semianalytic hypothesis.
That form fails, see `Ye.exists_homogeneousMcpCentralPath_without_limit`; the extra hypothesis
restores the limit. -/
theorem theorem_8_26_limit_of_isSemianalytic_graph {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    (hsem : IsSemianalytic (W₊.graphOn (homogeneousMcpField f)))
    {p : ℝ → W × W}
    (hp : ∀ θ ∈ Ioc (0 : ℝ) 1, p θ ∈ homogeneousMcpCentralPath f θ) :
    ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) ∧ IsHomogeneousMcpMaximalSolution f a := by
  obtain ⟨path, _, hpath⟩ := theorem_8_26_ii hc hf
  let q (θ : ℝ) := if θ ≤ 1 then p θ else 0
  have hqeq {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) : q θ = p θ := ite_eq_left hθ.2
  let T := {z : ℝ × (W × W) | 1 < z.1 ∧ z.2 = 0}
  have hT : IsSemianalytic T :=
    show IsSemianalytic ({z : ℝ × (W × W) | 1 < z.1} ∩ {z | z.2 = 0}) from
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst).inter
      (isSemianalytic_setOf_eq_finiteDimensional analyticOnNhd_snd analyticOnNhd_const)
  have hG : IsSemianalytic ((Ioi (0 : ℝ)).graphOn q) := by
    convert (isSemianalytic_homogeneousMcpCentralPath hsem).union hT using 1
    ext z
    simp only [mem_graphOn, mem_Ioi, mem_union, mem_ofPred_eq, mem_Ioc, T]
    by_cases hz : z.1 ≤ 1
    · have hnot : ¬ 1 < z.1 := not_lt_of_ge hz
      simp only [q, ite_eq_left hz, hnot, false_and, or_false, hz, and_true]
      constructor
      · rintro ⟨hpos, he⟩
        exact ⟨hpos, he ▸ hp _ ⟨hpos, hz⟩⟩
      · rintro ⟨hpos, hmem⟩
        exact ⟨hpos, ((hpath ⟨_, hpos, hz⟩ _).mp (hp _ ⟨hpos, hz⟩)).trans
          ((hpath ⟨_, hpos, hz⟩ _).mp hmem).symm⟩
    · have hlt := lt_of_not_ge hz
      have hpos : 0 < z.1 := zero_lt_one.trans hlt
      simp only [q, ite_eq_right hz, hz, and_false, false_and, false_or, hlt, hpos, true_and,
        eq_comm]
  obtain ⟨a, ha⟩ := exists_homogeneousMcpPathClusterPoint hc hf
  have hmax := theorem_8_26_iv hf ha
  obtain ⟨θ, u, hmem, hθ, hu⟩ := ha
  have ht : Tendsto θ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ, Eventually.of_forall fun k ↦ (hmem k).1.1⟩
  have hqu : Tendsto (q ∘ θ) atTop (𝓝 a) := by
    apply hu.congr
    intro k
    have hk := (hmem k).1
    exact ((hpath ⟨_, hk⟩ _).mp (hmem k).2).trans
      (((hpath ⟨_, hk⟩ _).mp (hp _ hk)).symm.trans (hqeq hk).symm)
  have hlim := hG.tendsto_of_mapClusterPt_graphOn_Ioi (MapClusterPt.of_comp ht hqu.mapClusterPt)
  have hIoc : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ ∈ Ioc (0 : ℝ) 1 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    exact self_mem_nhdsWithin
  exact ⟨a, hlim.congr' (hIoc.mono fun _ hθ' ↦ hqeq hθ'), hmax⟩

end Ye
