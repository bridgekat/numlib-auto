/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Variational.Inequality.AffineKernel
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03

/-!
# Section 3.3. Isolation on a polyhedral feasible set
-/

open Filter Metric Set ConvexAnalysis
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The feasible-displacement test in equation (3.3.7). -/
def polyhedralIsolationTest (K : Set E) (F D : E → E) (x : E) : Prop :=
  ∀ d, x + d ∈ K → ⟪d, F x⟫ = 0 → d ≠ 0 →
    (∀ y ∈ K, 0 ≤ ⟪F x + D d, y - x⟫) → 0 < ⟪d, D d⟫

/-- **Proposition 3.3.7** of [facchinei2003finite]. Uniqueness in the
homogeneous critical-cone problem is equivalent to the feasible-displacement
test and implies local uniqueness of the original solution. For an affine
field, local uniqueness also implies both tests. -/
theorem proposition_3_3_7 {K : Set E} {F D : E → E} {x : E} (hK : Polyhedral K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x) :
    let C := viCriticalCone K F x
    let h := ∀ d, Complementarity.IsSolution C D d → d = 0
    (h ↔ polyhedralIsolationTest K F D x) ∧ (h → definition_3_3_1 K F x) ∧
      ((∀ y, F y = F x + D (y - x)) → (definition_3_3_1 K F x → h)) := by
  dsimp only
  obtain ⟨hxK, hxF⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  let z := x - F x
  let C := viCriticalCone K F x
  have hne : K.Nonempty := ⟨x, hxK⟩
  have hz : bestApprox K z = x :=
    (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
      hne hK.isClosed hK.convex).mp hx)).symm
  have hCeq : projectionCriticalCone K z = C := by
    rw [projectionCriticalCone, hz, show z - x = -F x by dsimp only [z]; abel]
  obtain ⟨D₀, hD₀, hDc⟩ := hK.exists_closed_projectionCriticalCone hne z
  have hC₀ : C = (D₀ : Set E) := hCeq.symm.trans hD₀
  have hC0 : (0 : E) ∈ C := hC₀.symm ▸ D₀.zero_mem
  have hCc : IsClosed C := hC₀.symm ▸ hDc
  have hCv : Convex ℝ C := hC₀.symm ▸ D₀.convex
  have hcone : IsCone C := hC₀.symm ▸ isCone_coe_pointedCone D₀
  have hP (d : E) : Complementarity.IsSolution C D d ↔
      d - bestApprox C (d - D d) = 0 :=
    (Complementarity.isVariationalInequalitySolution_iff hcone hC0).symm.trans
      (isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨0, hC0⟩ hCc hCv)
  have htest : (∀ d, Complementarity.IsSolution C D d → d = 0) ↔
      polyhedralIsolationTest K F D x := by
    constructor
    · intro h d hd horth hdne hb
      have hdC : d ∈ C := by
        refine ⟨?_, ?_⟩
        · have hd' := sub_mem_posTangentConeAt_of_segment_subset (hK.convex.segment_subset hxK hd)
          simpa only [add_sub_cancel_left] using hd'
        · change ⟪d, -F x⟫ = 0
          rw [inner_neg_right, horth, neg_zero]
      have hdual : D d ∈ PointedCone.dual (innerₗ E) C := by
        apply PointedCone.mem_dual.mpr
        intro y hy
        have hn := inner_nonneg_on_posTangentConeAt hb hy.1
        have ho : ⟪F x, y⟫ = 0 := by
          have ho' : ⟪y, -F x⟫ = 0 := hy.2
          rwa [inner_neg_right, neg_eq_zero, real_inner_comm] at ho'
        rw [inner_add_left, ho, zero_add] at hn
        simpa only [innerₗ_apply_apply, real_inner_comm] using hn
      have hp : 0 ≤ ⟪d, D d⟫ := by
        simpa only [innerₗ_apply_apply, real_inner_comm] using PointedCone.mem_dual.mp hdual hdC
      by_contra! hnp
      exact hdne (h d (Complementarity.isSolution_iff.mpr ⟨hdC, hdual, le_antisymm hnp hp⟩))
    · intro h d hd
      by_contra hn
      obtain ⟨hdC, hdu, ho⟩ := Complementarity.isSolution_iff.mp hd
      let u (t : ℝ) := z - t • D d
      have hul : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        have hc : Continuous u := continuous_const.sub (continuous_id.smul continuous_const)
        simpa only [u, zero_smul, sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hloc := hul.eventually (hK.eventuallyEq_bestApprox_add_criticalCone hne z)
      have hdRay := (hK.mem_posTangentConeAt_iff_eventually_ray hxK).mp hdC.1
      obtain ⟨t, ⟨htp, htK⟩, htp'⟩ := ((hloc.and hdRay).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have ht : 0 < t := htp'
      have hcp : bestApprox C (-(t • D d)) = 0 := by
        refine (bestApprox_eq_iff ⟨0, hC0⟩ hCc hCv).mpr ⟨hC0, fun y hy => ?_⟩
        have hn' : 0 ≤ ⟪D d, y⟫ := by
          simpa only [innerₗ_apply_apply, real_inner_comm] using PointedCone.mem_dual.mp hdu hy
        rw [sub_zero, sub_zero, inner_neg_left, real_inner_smul_left, neg_nonpos]
        exact mul_nonneg ht.le hn'
      have hp' : bestApprox K (u t) = x := by
        change bestApprox K (u t) = bestApprox K z +
          bestApprox (projectionCriticalCone K z) (u t - z) at htp
        rw [htp, hz, hCeq, show u t - z = -(t • D d) by dsimp only [u]; abel, hcp, add_zero]
      have hv : ∀ y ∈ K, 0 ≤ ⟪F x + D (t • d), y - x⟫ := by
        intro y hy
        have hnn := ((bestApprox_eq_iff hne hK.isClosed hK.convex).mp hp').2 y hy
        have he : u t - x = -(F x + t • D d) := by dsimp only [u, z]; abel
        rwa [he, inner_neg_left, neg_nonpos, ← hF.map_nonneg_smul ht.le] at hnn
      have horth : ⟪t • d, F x⟫ = 0 := by
        have hz' : ⟪d, -F x⟫ = 0 := hdC.2
        rw [inner_neg_right, neg_eq_zero] at hz'
        rw [real_inner_smul_left, hz', mul_zero]
      have htne : t • d ≠ 0 := smul_ne_zero ht.ne' hn
      have hh := h (t • d) htK horth htne hv
      rw [hF.map_nonneg_smul ht.le, real_inner_smul_left, real_inner_smul_right, ho,
        mul_zero, mul_zero] at hh
      exact (lt_irrefl 0) hh
  refine ⟨htest, ?_, ?_⟩
  · intro h
    have hid : HasBouligandDerivativeAt (id : E → E) id x :=
      (ContinuousLinearMap.id ℝ E).hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
    have hproj := (hK.hasStrongBouligandDerivativeAt_bestApprox hne z).1
    rw [hCeq] at hproj
    have hd' : HasBouligandDerivativeAt (variationalInequalityNaturalMap K F)
        (fun d => d - bestApprox C (d - D d)) x :=
      hid.sub (HasBouligandDerivativeAt.comp (f := fun y => y - F y) (x := x)
        hproj (hid.sub hF))
    have h0 := (isVariationalInequalitySolution_iff_naturalMap_eq_zero
      hne hK.isClosed hK.convex).mp hx
    obtain ⟨V, hV, hIso⟩ := proposition_3_3_21 h0 hd' fun d hd => h d ((hP d).mpr hd)
    refine ⟨V, hV, ?_⟩
    have hset : solutionSet K F = {y | variationalInequalityNaturalMap K F y = 0} := by
      ext y
      exact isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex
    rwa [hset]
  · intro hAffine hIso
    apply htest.mpr
    intro d hd horth hdne hb
    by_contra! hn
    obtain ⟨V, hV, hVeq⟩ := hIso
    let y (t : ℝ) := x + t • d
    have hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hC : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [y, zero_smul, add_zero] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, hty, ht⟩ := ((hy.eventually hV).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    have htyK : y t ∈ K := by
      have hs := hK.convex.segment_subset hxK hd
      rw [segment_eq_image'] at hs
      apply hs
      refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
      simp [y]
    have htd : y t - x = t • d := by dsimp only [y]; abel
    have htF : F (y t) = F x + t • D d := by
      rw [hAffine, htd, hF.map_nonneg_smul ht.1.le]
    have hsty : IsVariationalInequalitySolution F 0 0 K (y t) := by
      refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨htyK, fun w hw => ?_⟩
      have he (v : E) :
          ⟪F x + t • D d, v⟫ = (1 - t) * ⟪F x, v⟫ + t * ⟪F x + D d, v⟫ := by
        rw [inner_add_left, real_inner_smul_left, inner_add_left]
        ring
      have h₁ : 0 ≤ ⟪F x + t • D d, w - x⟫ := by
        rw [he]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hxF w hw))
          (mul_nonneg ht.1.le (hb w hw))
      have h₂ : ⟪F x + t • D d, t • d⟫ ≤ 0 := by
        have ho : ⟪F x, d⟫ = 0 := (real_inner_comm _ _).trans horth
        have hnp : ⟪D d, d⟫ ≤ 0 := (real_inner_comm _ _).trans_le hn
        rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, ho, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (mul_nonpos_of_nonneg_of_nonpos ht.1.le hnp)
      rw [htF, show w - y t = (w - x) - t • d by dsimp only [y]; abel, inner_sub_right]
      exact sub_nonneg.mpr (h₂.trans h₁)
    have htyx : y t = x := mem_singleton_iff.mp (hVeq ▸ (show y t ∈ solutionSet K F ∩ V
      from ⟨hsty, hty⟩))
    exact hdne ((smul_eq_zero.mp (htd.symm.trans (sub_eq_zero.mpr htyx))).resolve_left ht.1.ne')

/-- **Corollary 3.3.8** of [facchinei2003finite]. An affine VI solution
is isolated exactly when the critical cone and its linear field form an
R₀ pair. -/
theorem corollary_3_3_8 {K : Set E} {q x : E} {M : Matrix (Fin n) (Fin n) ℝ}
    (hK : Polyhedral K) (hx : IsVariationalInequalitySolution
      (fun y => q + M.toEuclideanLin y) 0 0 K x) :
    FacchineiPang.Chapter02.isRZeroPair (viCriticalCone K (fun y => q + M.toEuclideanLin y) x) M ↔
      definition_3_3_1 K (fun y => q + M.toEuclideanLin y) x := by
  let A := M.toEuclideanLin
  let T := A.toContinuousLinearMap
  let F (y : E) := q + A y
  let C := viCriticalCone K F x
  have hF : HasBouligandDerivativeAt F A x :=
    (T.hasStrictFDerivAt.const_add q).hasStrongBouligandDerivativeAt.1
  have hAffine (y : E) : F y = F x + A (y - x) := by
    simp only [F, map_sub]
    abel
  obtain ⟨_, hForward, hBack⟩ := proposition_3_3_7 hK hx hF
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hp : bestApprox K (x - F x) = x :=
    (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
      ⟨x, hxK⟩ hK.isClosed hK.convex).mp hx)).symm
  obtain ⟨S, hS, hcl⟩ := hK.exists_closed_projectionCriticalCone ⟨x, hxK⟩ (x - F x)
  have hCeq : C = (S : Set E) := by
    rw [projectionCriticalCone, hp, sub_sub_cancel_left] at hS
    exact hS
  change AffineVI.IsRZero C A ↔ definition_3_3_1 K F x
  have hR : AffineVI.IsRZero C A ↔ ∀ d, Complementarity.IsSolution C A d → d = 0 := by
    rw [hCeq, AffineVI.IsRZero, AffineVI.kernel_eq_cpKernel S hcl]
    constructor
    · intro he d hd
      exact mem_singleton_iff.mp (he ▸ (show d ∈ AffineVI.cpKernel S A from hd))
    · intro he
      refine Subset.antisymm (fun d hd => mem_singleton_iff.mpr (he d hd)) ?_
      refine singleton_subset_iff.mpr (Complementarity.isSolution_iff.mpr ⟨S.zero_mem, ?_, ?_⟩)
      · rw [map_zero]
        exact (PointedCone.dual (innerₗ E) (S : Set E)).zero_mem
      · exact inner_zero_left _
  exact hR.trans ⟨hForward, hBack hAffine⟩

end FacchineiPang.Chapter03
