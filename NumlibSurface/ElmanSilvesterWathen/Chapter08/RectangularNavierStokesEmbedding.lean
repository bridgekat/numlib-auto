/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Function.LpSeminorm.Basic
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02

/-! # The physical convection embedding on rectangular partitions -/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2200000 in
-- The closed graph is expressed using the two physical volume inclusions.
/-- The scalar $H^1$ to $L^4$ embedding on a finite rectangular partition
preserves the physical representative almost everywhere, including for a
mesh whose open cells cover the enclosure up to a null set. -/
def NavierStokesL4Embedding.ofRectangularPartition
    {D : Opens V} [IsFiniteMeasure μ[D]] {I : Type*} [Finite I]
    (M : PoissonRectanglePartition D I) : NavierStokesL4Embedding D := by
  let : Fintype I := Fintype.ofFinite I
  let O (i : I) := (M.cells i).cell
  have hμ : μ[D] ≤ ∑ i, μ[O i] := by
    have h := Measure.restrict_iUnion_le (μ := (volume : Measure V))
      (s := fun i => (O i : Set V))
    rw [Measure.sum_fintype] at h
    exact (Measure.restrict_congr_set M.ae_union).symm.le.trans h
  have hmem (u : H[D]) : MemLp (fn u) 4 μ[D] := by
    apply MemLp.mono_measure hμ
    apply memLp_finsetSum_measure (by norm_num) ENNReal.ofNat_ne_top
    intro i _
    let v := restrictL ℝ basis 1 2 volume (M.cell_le i) u
    let E := NavierStokesL4Embedding.ofExtensionTwo
      ((M.cells i).isSobolevExtensionDomainAll.isSobolevExtensionDomain 2)
    exact (Lp.memLp (E.toL4 v)).ae_eq ((E.ae_eq v).trans (fn_restrictL (M.cell_le i) u))
  let L := toLpₗ ℝ basis 1 2 D volume hmem
  let J := Lp.monoExponentL ℝ μ[D] 4 2 (by norm_num)
  let K := fnL ℝ basis 1 2 D volume
  have hJK (u : H[D]) : J (L u) = K u := by
    apply Lp.ext
    exact (Lp.coeFn_monoExponentL (by norm_num : (2 : ℝ≥0∞) ≤ 4) _).trans
      (toLpₗ_coeFn hmem u)
  have hclosed : IsClosed (L.graph : Set (H[D] × Lp ℝ 4 μ[D])) := by
    have he : (L.graph : Set (H[D] × Lp ℝ 4 μ[D])) =
        {z | J z.2 = K z.1} := by
      ext z
      change z.2 = L z.1 ↔ J z.2 = K z.1
      rw [← hJK]
      exact ⟨fun h => congrArg J h, fun h =>
        (Lp.monoExponentL_injective (by norm_num : (2 : ℝ≥0∞) ≤ 4)) h⟩
    rw [he]
    exact isClosed_eq (J.continuous.comp continuous_snd) (K.continuous.comp continuous_fst)
  exact ⟨⟨L, L.continuous_of_isClosed_graph hclosed⟩, toLpₗ_coeFn hmem⟩

/-- Every physical scalar convection embedding on a fixed domain agrees
with the same inclusion on Sobolev representatives. -/
theorem NavierStokesL4Embedding.eq_of_same_domain
    {d : ℕ} {D : Opens (FlowSpace d)} (E F : NavierStokesL4Embedding D) : E = F := by
  have he : E.toL4 = F.toL4 := by
    apply ContinuousLinearMap.ext
    intro u
    exact Lp.ext ((E.ae_eq u).trans (F.ae_eq u).symm)
  cases E
  cases F
  cases he
  rfl

end
end ElmanSilvesterWathen.Chapter08
