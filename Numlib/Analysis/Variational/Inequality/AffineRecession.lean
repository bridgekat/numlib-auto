/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Maps.Proper.Basic
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Recession of affine variational inequalities

Scaled limits of affine VI solutions satisfy the homogeneous VI on the feasible
recession cone. An exact solution ray satisfies two additional conditions at its
base point: orthogonality to the affine field and minimality for a linear functional.
-/

open AffineSpace Bornology ConvexAnalysis Filter Set
open scoped Topology

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q d : V}

/-- Every direction of a ray in a set belongs to its asymptotic cone. -/
private theorem rayDirections_subset_asymptoticCone : rayDirections K ⊆ asymptoticCone ℝ K := by
  rintro d ⟨x, hx⟩
  have hsmul : Tendsto (fun t : ℝ => t • d) atTop (asymptoticNhds ℝ V d) :=
    tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d
  have hlim : Tendsto (fun t : ℝ => t • d + x) atTop (asymptoticNhds ℝ V d) := by
    simpa only [vadd_eq_add] using hsmul.asymptoticNhds_vadd_const x
  have h : ∀ᶠ t : ℝ in atTop, t • d + x ∈ K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [add_comm] using hx t ht
  exact hlim.frequently h.frequently

/-- For a closed convex feasible set, every asymptotic direction of the affine VI solution
set solves the homogeneous VI on the feasible ray directions. -/
theorem asymptoticCone_solutions_subset_kernel [FiniteDimensional ℝ V]
    (hK : Convex ℝ K) (hcl : IsClosed K) :
    asymptoticCone ℝ {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} ⊆
      kernel K A := by
  intro d hd
  let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
  have hsub : S ⊆ K := by
    intro x hx
    change IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x at hx
    exact (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hKd := asymptoticCone_mono hsub hd
  have hKne : K.Nonempty := (mem_asymptoticCone_iff.mp hKd).exists
  rw [← recessionCone_eq_asymptoticCone hK hcl hKne] at hKd
  have hd' : ∃ᶠ p : ℝ × V in atTop ×ˢ 𝓝 d, 0 < p.1 ∧ p.1 • p.2 ∈ S := by
    have h := mem_asymptoticCone_iff.mp hd
    rw [asymptoticNhds_eq_smul, ← map₂_smul, ← map_prod_eq_map₂, frequently_map] at h
    exact (tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))).and_frequently h
  have hinv : Tendsto (fun p : ℝ × V => p.1⁻¹) (atTop ×ˢ 𝓝 d) (𝓝 (0 : ℝ)) :=
    tendsto_fst.inv_tendsto_atTop
  have hsnd : Tendsto (fun p : ℝ × V => p.2) (atTop ×ˢ 𝓝 d) (𝓝 d) := tendsto_snd
  let f (p : ℝ × V) := p.1⁻¹ • q + A p.2
  have hlim : Tendsto f (atTop ×ˢ 𝓝 d) (𝓝 (A d)) := by
    simpa only [f, zero_smul, zero_add, Function.comp_apply] using
      (hinv.smul_const q).add ((A.continuous_of_finiteDimensional.tendsto d).comp hsnd)
  have hscale (p : ℝ × V) (hp : 0 < p.1) : p.1⁻¹ • (q + A (p.1 • p.2)) = f p := by
    simp only [smul_add, map_smul, inv_smul_smul₀ hp.ne', f]
  have hp (y : V) (hy : y ∈ recessionCone K) : 0 ≤ inner ℝ (A d) y := by
    apply ge_of_tendsto_of_frequently (hlim.inner tendsto_const_nhds)
    apply hd'.mono
    rintro p ⟨ht, hs⟩
    change IsVariationalInequalitySolution (fun y => q + A y) 0 0 K (p.1 • p.2) at hs
    obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hs
    have htst := hxvi (p.1 • p.2 + y) (add_mem_of_mem_recessionCone hy hxK)
    rw [add_sub_cancel_left] at htst
    rw [← hscale p ht, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr ht.le) htst
  have hz' : 0 ≤ inner ℝ (A d) (-d) := by
    obtain ⟨y, hy⟩ := hKne
    have hlimy : Tendsto (fun p : ℝ × V => p.1⁻¹ • y - p.2)
        (atTop ×ˢ 𝓝 d) (𝓝 (-d)) := by
      simpa only [zero_smul, zero_sub] using
        (hinv.smul_const y).sub hsnd
    apply ge_of_tendsto_of_frequently (hlim.inner hlimy)
    apply hd'.mono
    rintro p ⟨ht, hs⟩
    change IsVariationalInequalitySolution (fun y => q + A y) 0 0 K (p.1 • p.2) at hs
    have htst := (isVariationalInequalitySolution_zero_zero_iff.mp hs).2 y hy
    have heq : p.1⁻¹ • y - p.2 = p.1⁻¹ • (y - p.1 • p.2) := by
      rw [smul_sub, inv_smul_smul₀ ht.ne']
    rw [heq, ← hscale p ht, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (inv_nonneg.mpr ht.le) htst)
  rw [inner_neg_right, neg_nonneg] at hz'
  have hz := le_antisymm hz' (hp d hKd)
  change IsVariationalInequalitySolution A 0 0 (rayDirections K) d
  rw [rayDirections_eq_recessionCone hK hcl hKne, isVariationalInequalitySolution_zero_zero_iff]
  exact ⟨hKd, fun y hy => by simpa only [inner_sub_right, hz, sub_zero] using hp y hy⟩

/-- Directions of rays contained in affine VI solution sets belong to the homogeneous kernel. -/
theorem iUnion_rayDirections_solutions_subset_kernel [FiniteDimensional ℝ V]
    (hK : Convex ℝ K) (hcl : IsClosed K) (A : V →ₗ[ℝ] V) :
    (⋃ q : V, rayDirections {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}) ⊆
      kernel K A := by
  intro d hd
  obtain ⟨q, hq⟩ := mem_iUnion.mp hd
  exact asymptoticCone_solutions_subset_kernel hK hcl (rayDirections_subset_asymptoticCone hq)

/-- In finite dimension a trivial affine VI kernel gives bounded solution sets for every shift. -/
theorem isBounded_solutions_of_isRZero [FiniteDimensional ℝ V]
    (hK : Convex ℝ K) (hcl : IsClosed K) (hR : IsRZero K A) :
    IsBounded {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} :=
  isBounded_iff_asymptoticCone_subset_singleton.mpr
    (hR ▸ asymptoticCone_solutions_subset_kernel hK hcl)

private theorem slope_nonneg {a b : ℝ} (h : ∀ t ≥ 0, 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra! hb
  let t := (max a 0 + 1) / (-b)
  have hd : 0 < -b := neg_pos.mpr hb
  have hn : 0 ≤ max a 0 + 1 := by positivity
  have ht : 0 ≤ t := div_nonneg hn hd.le
  have heq : t * (-b) = max a 0 + 1 := div_mul_cancel₀ _ hd.ne'
  linarith only [h t ht, heq, le_max_left a 0]

private theorem pairing_ray (q : V) (A : V →ₗ[ℝ] V) {x d : V}
    (h₁ : inner ℝ (q + A x) d = 0) (h₂ : inner ℝ (A d) d = 0) (y : V) (t : ℝ) :
    inner ℝ (q + A (x + t • d)) (y - (x + t • d)) =
      inner ℝ (q + A x) (y - x) + t * inner ℝ (A d) (y - x) := by
  rw [map_add, map_smul, ← add_assoc, show y - (x + t • d) = y - x - t • d by abel,
    inner_sub_right, inner_add_left (q + A x), inner_add_left (q + A x),
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    h₁, h₂]
  ring

/-- A direction of the affine VI solution set is a kernel direction with a base solution
orthogonal to the field in that direction and minimizing the corresponding linear functional. -/
theorem mem_rayDirections_solutions_iff [FiniteDimensional ℝ V]
    (hK : Convex ℝ K) (hcl : IsClosed K) :
    d ∈ rayDirections {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} ↔
      ∃ x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x ∧
        d ∈ kernel K A ∧ inner ℝ (q + A x) d = 0 ∧
        ∀ y ∈ K, inner ℝ (A d) x ≤ inner ℝ (A d) y := by
  have hkernel (hx : K.Nonempty) (hd : d ∈ kernel K A) :
      d ∈ recessionCone K ∧ inner ℝ (A d) d = 0 := by
    change IsVariationalInequalitySolution A 0 0 (rayDirections K) d at hd
    rw [rayDirections_eq_recessionCone hK hcl hx,
      isVariationalInequalitySolution_zero_zero_iff] at hd
    have hzero := hd.2 0 (zero_mem_recessionCone K)
    rw [zero_sub, inner_neg_right, neg_nonneg] at hzero
    have htwo := hd.2 (d + d) (add_mem_recessionCone hd.1 hd.1)
    rw [add_sub_cancel_right] at htwo
    exact ⟨hd.1, le_antisymm hzero htwo⟩
  constructor
  · intro hd
    have hdK := asymptoticCone_solutions_subset_kernel hK hcl
      (rayDirections_subset_asymptoticCone hd)
    obtain ⟨x, hx⟩ := hd
    have hx0 := hx 0 le_rfl
    simp only [zero_smul, add_zero, mem_ofPred_eq] at hx0
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx0).1
    obtain ⟨hdrec, hdquad⟩ := hkernel ⟨x, hxK⟩ hdK
    have hpos := (isVariationalInequalitySolution_zero_zero_iff.mp hx0).2
      (x + d) (add_mem_of_mem_recessionCone hdrec hxK)
    rw [add_sub_cancel_left] at hpos
    have hx1 := hx 1 zero_le_one
    simp only [one_smul, mem_ofPred_eq] at hx1
    have hneg := (isVariationalInequalitySolution_zero_zero_iff.mp hx1).2 x hxK
    rw [sub_add_cancel_left, inner_neg_right, neg_nonneg, map_add, ← add_assoc,
      inner_add_left, hdquad, add_zero] at hneg
    have hz := le_antisymm hneg hpos
    refine ⟨x, hx0, hdK, hz, fun y hy => ?_⟩
    rw [← sub_nonneg, ← inner_sub_right]
    apply slope_nonneg (a := inner ℝ (q + A x) (y - x))
    intro t ht
    have hxt : IsVariationalInequalitySolution (fun y => q + A y) 0 0 K (x + t • d) := hx t ht
    have h := (isVariationalInequalitySolution_zero_zero_iff.mp hxt).2 y hy
    rwa [pairing_ray q A hz hdquad] at h
  · rintro ⟨x, hx, hd, hz, hmin⟩
    obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
    obtain ⟨hdrec, hdquad⟩ := hkernel ⟨x, hxK⟩ hd
    refine ⟨x, fun t ht => ?_⟩
    change IsVariationalInequalitySolution (fun y => q + A y) 0 0 K (x + t • d)
    refine isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨add_smul_mem_of_mem_recessionCone hdrec hxK ht, fun y hy => ?_⟩
    rw [pairing_ray q A hz hdquad]
    exact add_nonneg (hxvi y hy)
      (mul_nonneg ht (by simpa only [inner_sub_right, sub_nonneg] using hmin y hy))

private theorem isSolution_smul_shift (K : PointedCone ℝ V)
    {x : V} {t : ℝ} (ht : 0 ≤ t)
    (hx : Complementarity.IsSolution (K : Set V) (fun y => q + A y) x) :
    Complementarity.IsSolution (K : Set V) (fun y => t • q + A y) (t • x) := by
  obtain ⟨hxK, hd, hz⟩ := Complementarity.isSolution_iff.mp hx
  have heq : t • q + A (t • x) = t • (q + A x) := by rw [map_smul, smul_add]
  refine Complementarity.isSolution_iff.mpr ⟨K.smul_mem ht hxK, ?_, ?_⟩
  · rw [heq]
    exact (PointedCone.dual (innerₗ V) (K : Set V)).smul_mem ht hd
  · rw [heq, real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero]

/-- On a closed convex cone the union of solution ray directions equals the affine VI kernel. -/
theorem iUnion_rayDirections_solutions_eq_kernel [FiniteDimensional ℝ V] (K : PointedCone ℝ V)
    (hcl : IsClosed (K : Set V)) (A : V →ₗ[ℝ] V) :
    (⋃ q : V, rayDirections {x | IsVariationalInequalitySolution
      (fun y => q + A y) 0 0 (K : Set V) x}) = kernel (K : Set V) A := by
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  refine subset_antisymm (iUnion_rayDirections_solutions_subset_kernel hK hcl A) ?_
  intro d hd
  rw [kernel_eq_cpKernel K hcl] at hd
  have hcp : Complementarity.IsSolution (K : Set V) (fun y => (0 : V) + A y) d := by
    simpa only [zero_add] using (show Complementarity.IsSolution (K : Set V) A d from hd)
  refine mem_iUnion.mpr ⟨0, 0, fun t ht => ?_⟩
  have h := isSolution_smul_shift K ht hcp
  simp only [smul_zero] at h
  rw [zero_add]
  exact (Complementarity.isVariationalInequalitySolution_iff
    (isCone_coe_pointedCone K) K.zero_mem).mpr h

/-- For a closed convex cone, a trivial kernel is equivalent to a uniform bound on the
ratio of the solution norm to the constant field term's norm. -/
theorem isRZero_iff_exists_norm_bound [FiniteDimensional ℝ V] (K : PointedCone ℝ V)
    (hcl : IsClosed (K : Set V)) (A : V →ₗ[ℝ] V) :
    IsRZero (K : Set V) A ↔
      ∃ c > (0 : ℝ), ∀ q x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 (K : Set V) x →
        ‖x‖ ≤ c * ‖q‖ := by
  have hVI {F : V → V} {x : V} :
      IsVariationalInequalitySolution F 0 0 (K : Set V) x ↔
        Complementarity.IsSolution (K : Set V) F x :=
    Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone K) K.zero_mem
  change kernel (K : Set V) A = {0} ↔ _
  rw [kernel_eq_cpKernel K hcl]
  constructor
  · intro hR
    let U := Metric.sphere (0 : V) 1
    let P : Set (V × U) := {p | IsVariationalInequalitySolution
      (fun y => p.1 + A y) 0 0 (K : Set V) (p.2 : V)}
    let Q := Prod.fst '' P
    have hcont : Continuous (fun p : V × U => p.1 + A (p.2 : V)) :=
      continuous_fst.add (A.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_snd))
    have hP : IsClosed P := by
      have heq : P = {p | (p.2 : V) ∈ (K : Set V)} ∩
          ⋂ y : K, {p : V × U | 0 ≤ inner ℝ (p.1 + A (p.2 : V)) ((y : V) - (p.2 : V))} := by
        ext p
        simp only [P, mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_iff,
          mem_inter_iff, mem_iInter, Subtype.forall]
        rfl
      rw [heq]
      exact (hcl.preimage (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_iInter fun y => isClosed_le continuous_const
          (hcont.inner (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))
    have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hQ : IsClosed Q := isClosedMap_fst_of_compactSpace _ hP
    have hQ0 : (0 : V) ∉ Q := by
      rintro ⟨⟨q', d⟩, hd, hq'⟩
      change q' = 0 at hq'
      subst q'
      have hz : (d : V) ∈ cpKernel (K : Set V) A := by
        have hdVI : IsVariationalInequalitySolution (fun y => (0 : V) + A y) 0 0
            (K : Set V) (d : V) := hd
        exact hVI.mp (by simpa only [zero_add] using hdVI)
      rw [hR] at hz
      have hnorm := mem_sphere_zero_iff_norm.mp d.property
      rw [mem_singleton_iff.mp hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hQ.isOpen_compl.mem_nhds hQ0)
    refine ⟨ε⁻¹, inv_pos.mpr hε, fun q x hx => ?_⟩
    by_cases hzero : x = 0
    · simp [hzero, mul_nonneg (inv_nonneg.mpr hε.le)]
    have hxp := norm_pos_iff.mpr hzero
    let t := ‖x‖⁻¹
    have ht : 0 < t := inv_pos.mpr hxp
    have htx : t • x ∈ U := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact inv_mul_cancel₀ hxp.ne'
    have hqQ : t • q ∈ Q := by
      refine ⟨(t • q, ⟨t • x, htx⟩), ?_, rfl⟩
      change IsVariationalInequalitySolution (fun y => t • q + A y) 0 0 (K : Set V) (t • x)
      exact hVI.mpr (isSolution_smul_shift K ht.le (hVI.mp hx))
    have hnorm : ε ≤ ‖t • q‖ := by
      refine le_of_not_gt fun h => hball ?_ hqQ
      exact mem_ball_zero_iff.mpr h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hnorm
    change ε ≤ ‖x‖⁻¹ * ‖q‖ at hnorm
    rw [← div_eq_inv_mul] at hnorm
    have hmul := (le_div_iff₀ hxp).mp hnorm
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hmul)
  · rintro ⟨c, _, h⟩
    refine subset_antisymm (fun x hx => mem_singleton_iff.mpr ?_) ?_
    · have hs : Complementarity.IsSolution (K : Set V) A x := hx
      have hVIx := (hVI (F := A)).mpr hs
      have hnorm := h 0 x (by simpa only [zero_add] using hVIx)
      simpa using hnorm
    · rw [singleton_subset_iff]
      exact Complementarity.isSolution_iff.mpr ⟨K.zero_mem, by simp, by simp⟩

end AffineVI
