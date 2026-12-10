/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Piecewise
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Affine
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds

/-!
# Affine complementarity solutions from vanishing output
-/

open Set Filter Bornology Metric ConvexAnalysis Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem tendsto_coordMin_zero_of_tendsto_coordProduct_zero {p : ℕ → E}
    (hp : ∀ k, p k ∈ D)
    (ht : Tendsto (fun k => coordProduct (p k).1 (p k).2.1) atTop (𝓝 0)) :
    Tendsto (fun k => coordMin (p k).1 (p k).2.1) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k => Real.sqrt ‖coordProduct (p k).1 (p k).2.1‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto ‖(0 : V)‖).comp ht.norm
  have hi (i : ι) : Tendsto (fun k => min ((p k).1 i) ((p k).2.1 i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => le_min ((hp k).1 i) ((hp k).2.1 i)) _ hsqrt
    intro k
    apply Real.le_sqrt_of_sq_le
    refine (le_trans ?_ ((le_abs_self _).trans (PiLp.norm_apply_le
      (coordProduct (p k).1 (p k).2.1) i)))
    exact (pow_two _).trans_le (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min ((hp k).1 i) ((hp k).2.1 i)) ((hp k).1 i))
  have ht' : Tendsto (fun k i => min ((p k).1 i) ((p k).2.1 i)) atTop (𝓝 (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr hi
  exact ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto (0 : ι → ℝ)).comp ht'

omit [FiniteDimensional ℝ Z] in
private theorem piecewisePolyhedral_complementaryDomain :
    PiecewisePolyhedral {p : E | p ∈ D ∧ coordProduct p.1 p.2.1 = 0} := by
  classical
  let L (i : ι) : E →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp (LinearMap.fst ℝ V (V × Z))
  let R (i : ι) : E →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp
    ((LinearMap.fst ℝ V Z).comp (LinearMap.snd ℝ V (V × Z)))
  let K (s : Finset ι) : Set E := ⋂ i, {p | -L i p ≤ 0} ∩ {p | -R i p ≤ 0} ∩
    (if i ∈ s then L i ⁻¹' {0} else R i ⁻¹' {0})
  have hK (s : Finset ι) : Polyhedral (K s) := by
    apply polyhedral_iInter
    intro i
    apply ((polyhedral_halfSpace (-L i) 0).inter (polyhedral_halfSpace (-R i) 0)).inter
    split_ifs <;> exact (polyhedral_singleton (0 : ℝ)).comap _
  have hcov : {p : E | p ∈ D ∧ coordProduct p.1 p.2.1 = 0} = ⋃ s, K s := by
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      let s := Finset.univ.filter fun i => p.1 i = 0
      refine mem_iUnion.mpr ⟨s, mem_iInter.mpr fun i => ?_⟩
      refine ⟨⟨neg_nonpos.mpr (hp.1 i), neg_nonpos.mpr (hp.2.1 i)⟩, ?_⟩
      have hzi : p.1 i * p.2.1 i = 0 := congrArg (fun v : V => v i) hz
      by_cases h : p.1 i = 0
      · have hs : i ∈ s := by simp [s, h]
        simpa [hs, L] using h
      · have hs : i ∉ s := by simp [s, h]
        simpa [hs, R] using
          (mul_eq_zero.mp hzi).resolve_left h
    · intro hp
      obtain ⟨s, hs⟩ := mem_iUnion.mp hp
      have hsi (i : ι) := mem_iInter.mp hs i
      refine ⟨⟨fun i => neg_nonpos.mp (hsi i).1.1, fun i => neg_nonpos.mp (hsi i).1.2,
        mem_univ _⟩, ?_⟩
      ext i
      change p.1 i * p.2.1 i = 0
      have hh := (hsi i).2
      by_cases hs : i ∈ s
      · exact mul_eq_zero.mpr (Or.inl (by simpa [hs, L]
          using hh))
      · exact mul_eq_zero.mpr (Or.inr (by simpa [hs, R]
          using hh))
  rw [hcov]
  exact piecewisePolyhedral_iUnion hK

/-- The affine existence implication in Theorem 11.5.2(c) of
[facchinei2003finite]. If the two residuals tend to zero on a nonnegative
sequence, the affine mixed complementarity problem has a solution. -/
theorem theorem_11_5_2_c_exists_of_affine_of_tendsto
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) {p : ℕ → E}
    (hp : ∀ k, p k ∈ D)
    (hprod : Tendsto (fun k => coordProduct (p k).1 (p k).2.1) atTop (𝓝 0))
    (hres : Tendsto (fun k => affineField q A B C (p k)) atTop (𝓝 0)) :
    ∃ p : E, p ∈ D ∧ coordProduct p.1 p.2.1 = 0 ∧ affineField q A B C p = 0 := by
  let L := affineLinearPart A B C
  let m (k : ℕ) := coordMin (p k).1 (p k).2.1
  let v (k : ℕ) : E := (m k, m k, 0)
  let K : Set E := {p | p ∈ D ∧ coordProduct p.1 p.2.1 = 0}
  have hvm : Tendsto v atTop (𝓝 0) := by
    have hm : Tendsto m atTop (𝓝 0) := tendsto_coordMin_zero_of_tendsto_coordProduct_zero hp hprod
    exact hm.prodMk_nhds (hm.prodMk_nhds tendsto_const_nhds)
  have hlin : Tendsto (fun k => L (p k)) atTop (𝓝 (-q)) := by
    have h := hres.sub (tendsto_const_nhds (x := q))
    simpa only [affineField, L, add_sub_cancel_left, zero_sub] using h
  have hv : ∀ k, p k - v k ∈ K := by
    intro k
    refine ⟨⟨fun i => sub_nonneg.mpr (min_le_left _ _), fun i => sub_nonneg.mpr (min_le_right _ _),
      mem_univ _⟩, ?_⟩
    ext i
    change ((p k).1 i - min ((p k).1 i) ((p k).2.1 i)) *
      ((p k).2.1 i - min ((p k).1 i) ((p k).2.1 i)) = 0
    by_cases h : (p k).1 i ≤ (p k).2.1 i
    · rw [min_eq_left h, sub_self, zero_mul]
    · rw [min_eq_right (le_of_not_ge h), sub_self, mul_zero]
  have hlim : Tendsto (fun k => L (p k - v k)) atTop (𝓝 (-q)) := by
    have hz := (L.continuous_of_finiteDimensional.tendsto 0).comp hvm
    simpa only [Function.comp_def, map_sub, map_zero, sub_zero] using hlin.sub hz
  have hcl : IsClosed (L '' K) := (piecewisePolyhedral_complementaryDomain.image L).isClosed
  obtain ⟨x, hx, heq⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun k => ⟨_, hv k, rfl⟩)
  exact ⟨x, hx.1, hx.2, by change q + L x = 0; rw [heq, add_neg_cancel]⟩

omit [FiniteDimensional ℝ W] in
/-- The one-sided level-set bound from Proposition 11.5.3(a) of
[facchinei2003finite]. Every nonnegative zero-field trajectory with
bounded coordinate products therefore has bounded iterates. -/
theorem proposition_11_5_3_a_oneSided
    (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W)
    (hmon : ∀ p : E, affineLinearPart A B C p = 0 → 0 ≤ ⟪p.1, p.2.1⟫)
    (hC : Function.Injective C)
    {a : E} (ha : a ∈ interior D) (hzero : affineField q A B C a = 0) (η : ℝ) :
    IsBounded {p ∈ D | affineField q A B C p = 0 ∧ ∀ i, p.1 i * p.2.1 i ≤ η} := by
  obtain ⟨δ, hδ, hδab⟩ := exists_pos_le_coordinates
    (mem_interior_domain_iff.mp ha).1 (mem_interior_domain_iff.mp ha).2
  let r := Fintype.card ι * η + ⟪a.1, a.2.1⟫
  let R := ‖(WithLp.toLp 2 (fun _ : ι => r / δ) : V)‖
  let L := affineLinearPart A B C
  let T (u : V × V) : W := q + L (u.1, u.2, 0)
  have hT : Continuous T := by
    have hc : Continuous (fun u : V × V => (u.1, u.2, (0 : Z))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact continuous_const.add (L.continuous_of_finiteDimensional.comp hc)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : V × V) R).image hT).isBounded.exists_norm_le
  obtain ⟨γ, hγ, hγC⟩ := exists_pos_mul_norm_le_norm_of_homogeneous
    C.continuous_of_finiteDimensional (fun t _ w => map_smul C t w)
    (fun w hw hz => hw (hC (hz.trans C.map_zero.symm)))
  refine isBounded_iff_forall_norm_le.mpr ⟨max R (M / γ), fun p hp => ?_⟩
  have hL : L (p - a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (add_left_cancel (hp.2.1.trans hzero.symm))
  have hpair := hmon (p - a) hL
  change 0 ≤ ⟪p.1 - a.1, p.2.1 - a.2.1⟫ at hpair
  have hprod : ⟪p.1, p.2.1⟫ ≤ Fintype.card ι * η :=
    inner_le_card_mul_of_coordProduct_le hp.2.2
  have hpair' : ‖(p.1, p.2.1)‖ ≤ R := by
    apply norm_pair_le_of_nonneg_cross_bound hp.1.1 hp.1.2.1 hδ
       (fun i => (hδab i).2) (fun i => (hδab i).1)
    simp only [inner_sub_left, inner_sub_right] at hpair
    rw [real_inner_comm a.1 p.2.1]
    dsimp [r]
    linarith only [hpair, hprod]
  have hTM : ‖T (p.1, p.2.1)‖ ≤ M := hM _
    ⟨(p.1, p.2.1), mem_closedBall_zero_iff.mpr hpair', rfl⟩
  have he : T (p.1, p.2.1) + C p.2.2 = 0 := by
    change q + affineLinearPart A B C (p.1, p.2.1, 0) + C p.2.2 = 0
    simpa only [affineField, affineLinearPart_apply, map_zero, add_zero, add_assoc] using hp.2.1
  have hzM : ‖C p.2.2‖ ≤ M := by
    rw [eq_neg_of_add_eq_zero_right he, norm_neg]
    exact hTM
  have hz : ‖p.2.2‖ ≤ M / γ := (le_div_iff₀ hγ).mpr (by
    rw [mul_comm]
    exact (hγC _).trans hzM)
  exact max_le (((le_max_left _ _).trans hpair').trans (le_max_left _ _))
    (max_le (((le_max_right _ _).trans hpair').trans (le_max_left _ _))
      (hz.trans (le_max_right _ _)))

end FacchineiPang.Chapter11
