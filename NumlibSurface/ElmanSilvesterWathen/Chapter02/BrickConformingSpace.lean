/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Interval.Set.Union
import Numlib.Analysis.Sobolev.AxisBoxExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter02.BrickPhysicalStiffness

/-!
# Conforming trilinear spaces and weak assembly on cubes

The free trilinear hats of [elman2014finite, §1.3.4] belong to the
homogeneous Sobolev energy space and form a nodal basis. Uniform dyadic
refinement expands each coarse basis function by the trilinear
prolongation coefficients. Partitioning the physical volume and
restricting the weak derivatives to cell interiors identifies the
Dirichlet form, mass and load with the element assemblies.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 MeasureTheory Set TopologicalSpace EuclideanSpace SobolevMultiIndex
open scoped ENNReal Function Matrix InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "B" => (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))

/-- The open interior of the uniform brick grid. -/
def poissonUniformBrickDomain (n : ℕ) (h : ℝ) : Opens V :=
  ⟨⋂ k : Fin 3, (fun x : V => x k) ⁻¹' Ioo 0 (((n : ℝ) + 1) * h),
    isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)⟩

private theorem poissonBrickDomain_isBounded (n : ℕ) (h : ℝ) :
    Bornology.IsBounded (poissonUniformBrickDomain n h : Set V) := by
  let s : Set V := WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 3 => Icc 0 (((n : ℝ) + 1) * h))
  have hs : IsCompact (s : Set V) :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  apply hs.isBounded.subset
  intro x hx
  change x ∈ ⋂ k : Fin 3, (fun x : V => x k) ⁻¹' Ioo 0 (((n : ℝ) + 1) * h) at hx
  exact Set.mem_pi.mpr fun k _ => ⟨(Set.mem_iInter.mp hx k).1.le, (Set.mem_iInter.mp hx k).2.le⟩

private theorem poissonBrickDomain_mem_frontier_coordinate {n : ℕ} {h : ℝ} {x : V}
    (hx : x ∈ frontier (poissonUniformBrickDomain n h : Set V)) :
    ∃ k : Fin 3, x k = 0 ∨ x k = (((n : ℝ) + 1) * h) := by
  let D := poissonUniformBrickDomain n h
  let r := ((n : ℝ) + 1) * h
  change x ∈ closure (D : Set V) ∧ x ∉ interior (D : Set V) at hx
  have hmem (k : Fin 3) : x k ∈ Icc 0 r := by
    have hc : IsClosed ((fun y : V => y k) ⁻¹' Icc 0 r) :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)
    apply closure_minimal (t := (fun y : V => y k) ⁻¹' Icc 0 r) _ hc hx.1
    intro y hy
    have h : y k ∈ Ioo 0 r := Set.mem_iInter.mp hy k
    exact ⟨h.1.le, h.2.le⟩
  rw [D.isOpen.interior_eq] at hx
  have hn : ¬∀ k : Fin 3, x k ∈ Ioo 0 r := fun hh => hx.2 (Set.mem_iInter.mpr hh)
  obtain ⟨k, hk⟩ := not_forall.mp hn
  have h := hmem k
  refine ⟨k, ?_⟩
  by_cases hz : x k = 0
  · exact Or.inl hz
  · exact Or.inr (le_antisymm h.2
      (le_of_not_gt fun hlt => hk ⟨lt_of_le_of_ne h.1 (Ne.symm hz), hlt⟩))

private theorem brickAxisTent_memSobolev (n : ℕ) (h : ℝ) (k : Fin 3) (i : ℕ) :
    MemSobolevMultiIndex B (fun x : V => max 0 (1 - |x k / h - ((i : ℝ) + 1)|))
      1 2 (poissonUniformBrickDomain n h) volume := by
  let D := poissonUniformBrickDomain n h
  let t (x : V) := x k / h - ((i : ℝ) + 1)
  have ht : ContDiff ℝ 1 t := by
    dsimp only [t]
    fun_prop
  have hd := poissonBrickDomain_isBounded n h
  have hw := (ht.contDiffOn.contDiffOnClosure D.isOpen).memSobolevMultiIndex_of_isBounded D hd 2
  have hconst : ContDiff ℝ 1 (fun _ : V => (1 : ℝ)) := contDiff_const
  have hone :=
    (hconst.contDiffOn.contDiffOnClosure D.isOpen).memSobolevMultiIndex_of_isBounded D hd 2
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have ha := (hw.posPart hp).add (hw.neg.posPart hp)
  have hz := (hone.sub ha).posPart hp
  refine hz.congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change max (1 - (max (t x) 0 + max (-t x) 0)) 0 = max 0 (1 - |t x|)
  rw [max_comm]
  by_cases hx : 0 ≤ t x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · have hneg := le_of_not_ge hx
    rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_add, abs_of_nonpos hneg]

private theorem brickAxisTent_norm_le (h : ℝ) (k : Fin 3) (i : ℕ) (x : V) :
    ‖max 0 (1 - |x k / h - ((i : ℝ) + 1)|)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg _))

private theorem brickAxisTent_endpoint {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin n) {t : ℝ}
    (ht : t = 0 ∨ t = (((n : ℝ) + 1) * h)) :
    max 0 (1 - |t / h - (((i : ℕ) : ℝ) + 1)|) = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  rcases ht with rfl | rfl
  · rw [zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · rw [mul_div_cancel_right₀ _ hh.ne']
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact le_trans (by linarith only [hi]) (le_abs_self _)

/-- The free trilinear hats are continuous across all cell faces. -/
theorem poissonBrickQ1NodalHat_continuous (n : ℕ) (h : ℝ)
    (i : Fin n × Fin n × Fin n) : Continuous (poissonBrickQ1NodalHat n h i) := by
  let f (k : Fin 3) (j : ℕ) (x : V) := max 0 (1 - |x k / h - ((j : ℝ) + 1)|)
  change Continuous (fun x => f 0 i.1 x * (f 1 i.2.1 x * f 2 i.2.2 x))
  have hc (k : Fin 3) (j : ℕ) : Continuous (f k j) := by dsimp only [f]; fun_prop
  exact (hc 0 _).mul ((hc 1 _).mul (hc 2 _))

/-- A free uniform cubic trilinear hat has a representative in the
homogeneous Sobolev energy space. -/
theorem poissonBrickQ1NodalHat_exists_mem_zero (n : ℕ) {h : ℝ} (hh : 0 < h)
    (i : Fin n × Fin n × Fin n) :
    ∃ u : SobolevEuclidean 3 1 2 (poissonUniformBrickDomain n h),
      u ∈ SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h) ∧
      SobolevMultiIndex.fn u =ᵐ[volume.restrict (poissonUniformBrickDomain n h : Set V)]
        poissonBrickQ1NodalHat n h i := by
  let D := poissonUniformBrickDomain n h
  let f (k : Fin 3) (j : ℕ) (x : V) := max 0 (1 - |x k / h - ((j : ℝ) + 1)|)
  let g := poissonBrickQ1NodalHat n h i
  have hf (k : Fin 3) (j : ℕ) : MemSobolevMultiIndex B (f k j) 1 2 D volume :=
    brickAxisTent_memSobolev n h k j
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hb (k : Fin 3) (j : ℕ) : ∀ᵐ x ∂volume.restrict (D : Set V), ‖f k j x‖ ≤ 1 :=
    Filter.Eventually.of_forall (brickAxisTent_norm_le h k j)
  obtain ⟨h23, hb23⟩ := (hf 1 i.2.1).mul_of_ae_norm_le hp (hf 2 i.2.2) (hb 1 i.2.1) (hb 2 i.2.2)
  have hg : MemSobolevMultiIndex B g 1 2 D volume :=
    ((hf 0 i.1).mul_of_ae_norm_le hp h23 (hb 0 i.1) (by simpa only [mul_one] using hb23)).1
  obtain ⟨u, hu⟩ := hg.exists_sobolevMultiIndex
  refine ⟨u, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top u hu ?_ ?_, hu⟩
  · exact (poissonBrickQ1NodalHat_continuous n h i).continuousOn
  · intro x hx
    obtain ⟨k, hk⟩ := poissonBrickDomain_mem_frontier_coordinate hx
    change f 0 i.1 x * (f 1 i.2.1 x * f 2 i.2.2 x) = 0
    fin_cases k
    · simp only [show f 0 i.1 x = 0 from brickAxisTent_endpoint hh i.1 hk, zero_mul]
    · simp only [show f 1 i.2.1 x = 0 from brickAxisTent_endpoint hh i.2.1 hk, zero_mul, mul_zero]
    · simp only [show f 2 i.2.2 x = 0 from brickAxisTent_endpoint hh i.2.2 hk, mul_zero]

private theorem brickAxisTent_at_vertex {n : ℕ} {h : ℝ} (hh : 0 < h) (i j : Fin n) :
    max 0 (1 - |((((j : ℕ) : ℝ) + 1) * h) / h - (((i : ℕ) : ℝ) + 1)|) =
      if i = j then 1 else 0 := by
  rw [mul_div_cancel_right₀ _ hh.ne']
  by_cases he : i = j
  · subst j
    simp
  · rw [ite_eq_right he]
    apply max_eq_left
    apply sub_nonpos.mpr
    have hi : (i : ℕ) ≠ (j : ℕ) := fun hh => he (Fin.ext hh)
    have hor : (i : ℕ) + 1 ≤ j ∨ (j : ℕ) + 1 ≤ i := by omega
    rcases hor with h | h
    · have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith only [h']) (le_abs_self _)
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith only [h']) (neg_le_abs _)

/-- The free global trilinear hats distinguish the interior vertices. -/
theorem poissonBrickQ1NodalHat_at_vertex (n : ℕ) {h : ℝ} (hh : 0 < h)
    (i j : Fin n × Fin n × Fin n) :
    poissonBrickQ1NodalHat n h i (poissonBrickInteriorVertex n h j) = if i = j then 1 else 0 := by
  let f (a b : Fin n) := max 0 (1 - |((((b : ℕ) : ℝ) + 1) * h) / h - (((a : ℕ) : ℝ) + 1)|)
  change f i.1 j.1 * (f i.2.1 j.2.1 * f i.2.2 j.2.2) = _
  have hf (a b : Fin n) : f a b = if a = b then 1 else 0 := brickAxisTent_at_vertex hh a b
  simp only [hf, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Each free grid vertex is strictly inside the physical cube. -/
theorem poissonBrickInteriorVertex_mem_domain (n : ℕ) {h : ℝ} (hh : 0 < h)
    (i : Fin n × Fin n × Fin n) :
    poissonBrickInteriorVertex n h i ∈ (poissonUniformBrickDomain n h : Set V) := by
  have haxis (j : Fin n) :
      ((((j : ℕ) : ℝ) + 1) * h) ∈ Ioo 0 (((n : ℝ) + 1) * h) :=
    ⟨mul_pos (by positivity) hh,
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ j.isLt) hh⟩
  apply Set.mem_iInter.mpr
  intro k
  fin_cases k
  · exact haxis i.1
  · exact haxis i.2.1
  · exact haxis i.2.2

/-- The homogeneous Sobolev vector represented by a free trilinear hat. -/
def poissonBrickQ1BasisVector (n : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin n × Fin n × Fin n) :
    SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h) :=
  let hrep := poissonBrickQ1NodalHat_exists_mem_zero n hh i
  ⟨hrep.choose, hrep.choose_spec.1⟩

/-- The Sobolev vector agrees almost everywhere with its physical nodal hat. -/
theorem poissonBrickQ1BasisVector_ae_eq (n : ℕ) {h : ℝ} (hh : 0 < h)
    (i : Fin n × Fin n × Fin n) :
    SobolevMultiIndex.fn (poissonBrickQ1BasisVector n hh i).val =ᵐ[
      volume.restrict (poissonUniformBrickDomain n h : Set V)] poissonBrickQ1NodalHat n h i :=
  (poissonBrickQ1NodalHat_exists_mem_zero n hh i).choose_spec.2

/-- A finite homogeneous Sobolev basis combination is represented by
the same combination of physical hats. -/
theorem poissonBrickQ1BasisVector_sum_rep (n : ℕ) {h : ℝ} (hh : 0 < h)
    (a : Fin n × Fin n × Fin n → ℝ) (s : Finset (Fin n × Fin n × Fin n)) :
    SobolevMultiIndex.fn ((∑ i ∈ s, a i • poissonBrickQ1BasisVector n hh i).val) =ᵐ[
      volume.restrict (poissonUniformBrickDomain n h : Set V)]
      (fun x => ∑ i ∈ s, a i * poissonBrickQ1NodalHat n h i x) := by
  let D := poissonUniformBrickDomain n h
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change SobolevMultiIndex.fn (0 : SobolevEuclidean 3 1 2 D) =ᵐ[
        volume.restrict (D : Set V)] 0
      exact SobolevMultiIndex.fn_zero
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hf : SobolevMultiIndex.fn (a i • (poissonBrickQ1BasisVector n hh i).val) =ᵐ[
          volume.restrict (D : Set V)] (fun x => a i * poissonBrickQ1NodalHat n h i x) :=
        (SobolevMultiIndex.fn_smul _ _).trans
          ((poissonBrickQ1BasisVector_ae_eq n hh i).const_smul (a i))
      exact (SobolevMultiIndex.fn_add _ _).trans (hf.add ih)

/-- The free trilinear Sobolev basis vectors are linearly independent. -/
theorem poissonBrickQ1BasisVector_linearIndependent (n : ℕ) {h : ℝ} (hh : 0 < h) :
    LinearIndependent ℝ (poissonBrickQ1BasisVector n hh) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
  let D := poissonUniformBrickDomain n h
  let S : Finset (Fin n × Fin n × Fin n) := Finset.univ
  let g (x : V) := ∑ i ∈ S, a i * poissonBrickQ1NodalHat n h i x
  have hzero : g =ᵐ[volume.restrict (D : Set V)] 0 := by
    have he := poissonBrickQ1BasisVector_sum_rep n hh a S
    change _ =ᵐ[volume.restrict (D : Set V)] g at he
    rw [show (∑ i ∈ S, a i • poissonBrickQ1BasisVector n hh i) = 0 from ha] at he
    exact he.symm.trans SobolevMultiIndex.fn_zero
  have hcont : Continuous g :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (poissonBrickQ1NodalHat_continuous n h i)
  have he := hcont.continuousOn.eqOn_closure_of_ae_eq D.isOpen continuousOn_const hzero
    (subset_closure (poissonBrickInteriorVertex_mem_domain n hh j))
  change (∑ i ∈ S, a i * poissonBrickQ1NodalHat n h i (poissonBrickInteriorVertex n h j)) = 0 at he
  simpa only [poissonBrickQ1NodalHat_at_vertex n hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, S] using he

/-- The conforming uniform cubic $Q_1$ space with homogeneous Dirichlet data. -/
def poissonBrickQ1NodalSpace (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Submodule ℝ (SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h)) :=
  Submodule.span ℝ (Set.range (poissonBrickQ1BasisVector n hh))

/-- The free vertex basis of the conforming uniform cubic $Q_1$ space. -/
def poissonBrickQ1NodalBasis (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Module.Basis (Fin n × Fin n × Fin n) ℝ (poissonBrickQ1NodalSpace n hh) :=
  Module.Basis.span (poissonBrickQ1BasisVector_linearIndependent n hh)

private def brickAxisBox (s : Fin 3 → Set ℝ) : Set V :=
  WithLp.ofLp ⁻¹' Set.univ.pi s

private theorem brickAxisBox_measurable {s : Fin 3 → Set ℝ}
    (hs : ∀ a, MeasurableSet (s a)) : MeasurableSet (brickAxisBox s) := by
  change MeasurableSet (WithLp.ofLp ⁻¹' Set.univ.pi s)
  exact (MeasurableSet.univ_pi hs).preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable

private theorem brickAxisBox_restrict_eq {s t : Fin 3 → Set ℝ}
    (h : ∀ a, (volume : Measure ℝ).restrict (s a) = volume.restrict (t a)) :
    (volume : Measure V).restrict (brickAxisBox s) = volume.restrict (brickAxisBox t) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin 3)
  apply e.measurableEmbedding.map_injective
  change ((volume : Measure V).restrict (e ⁻¹' univ.pi s)).map e =
    (volume.restrict (e ⁻¹' univ.pi t)).map e
  rw [← e.restrict_map, ← e.restrict_map, hp.map_eq]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict (univ.pi s) =
    (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict (univ.pi t)
  simp only [Measure.restrict_pi_pi, h]

private def brickAxisCellIoc {n : ℕ} (h : ℝ) (k : Fin (n + 1)) : Set ℝ :=
  Ioc (((k : ℕ) : ℝ) * h) ((((k : ℕ) : ℝ) + 1) * h)

private theorem brickAxisCellIoc_subset {n : ℕ} {h : ℝ} (hh : 0 < h) (k : Fin (n + 1)) :
    brickAxisCellIoc h k ⊆ Ioc 0 (((n : ℝ) + 1) * h) := by
  intro x hx
  have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
  exact ⟨lt_of_le_of_lt (by positivity : 0 ≤ ((k : ℕ) : ℝ) * h) hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right (add_le_add_left hk 1) hh.le)⟩

private theorem brickAxisCellIoc_covers {n : ℕ} {h x : ℝ}
    (hx : x ∈ Ioc 0 (((n : ℝ) + 1) * h)) : ∃ k : Fin (n + 1), x ∈ brickAxisCellIoc h k := by
  let a (i : ℕ) := (i : ℝ) * h
  have hx' : x ∈ Ioc (a 0) (a (n + 1)) := by simpa [a] using hx
  have hs := Ioc_subset_biUnion_Ioc (n + 1) a hx'
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
  obtain ⟨hc, hmem⟩ := Set.mem_iUnion.mp hk
  refine ⟨⟨k, Finset.mem_range.mp hc⟩, ?_⟩
  simpa [a, brickAxisCellIoc] using hmem

private theorem brickAxisCellIoc_injective_at {n : ℕ} {h x : ℝ} (hh : 0 < h)
    {i j : Fin (n + 1)} (hi : x ∈ brickAxisCellIoc h i)
    (hj : x ∈ brickAxisCellIoc h j) : i = j := by
  have hlt (a b : Fin (n + 1)) (ha : x ∈ brickAxisCellIoc h a) (hb : x ∈ brickAxisCellIoc h b)
      (hab : a < b) : False := by
    have hr : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hab)
    exact (not_lt_of_ge (ha.2.trans (mul_le_mul_of_nonneg_right hr hh.le))) hb.1
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j hi hj h).elim
  · exact h
  · exact (hlt j i hj hi h).elim

/-- Physical volume on the uniform cubic grid is the sum of the volumes
restricted to its individual closed cells. Shared faces carry zero volume. -/
theorem poissonUniformBrickDomain_volume (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (volume : Measure V).restrict ↑(poissonUniformBrickDomain n h) =
      Measure.sum (fun k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
        volume.restrict (poissonBrickQ1Cell (poissonUniformBrickCenter n h k) h)) := by
  let Cell := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
  let axis (k : Cell) : Fin 3 → Fin (n + 1) := ![k.1, k.2.1, k.2.2]
  let halfOpen (k : Cell) := brickAxisBox fun a => brickAxisCellIoc h (axis k a)
  let large := brickAxisBox fun _ => Ioc 0 (((n : ℝ) + 1) * h)
  have hD : (poissonUniformBrickDomain n h : Set V) =
      brickAxisBox (fun _ => Ioo 0 (((n : ℝ) + 1) * h)) := by
    ext x
    change (x ∈ ⋂ k : Fin 3, (fun y : V => y k) ⁻¹' Ioo 0 (((n : ℝ) + 1) * h)) ↔
      x.ofLp ∈ univ.pi (fun _ : Fin 3 => Ioo 0 (((n : ℝ) + 1) * h))
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
  have hU : (⋃ k : Cell, halfOpen k) = large := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_pi.mpr fun a _ =>
        brickAxisCellIoc_subset hh (axis k a) (Set.mem_pi.mp hk a (Set.mem_univ a))
    · intro hx
      obtain ⟨k₀, h₀⟩ := brickAxisCellIoc_covers (n := n) (Set.mem_pi.mp hx 0 (Set.mem_univ 0))
      obtain ⟨k₁, h₁⟩ := brickAxisCellIoc_covers (n := n) (Set.mem_pi.mp hx 1 (Set.mem_univ 1))
      obtain ⟨k₂, h₂⟩ := brickAxisCellIoc_covers (n := n) (Set.mem_pi.mp hx 2 (Set.mem_univ 2))
      refine Set.mem_iUnion.mpr ⟨(k₀, k₁, k₂), Set.mem_pi.mpr fun a _ => ?_⟩
      fin_cases a
      · exact h₀
      · exact h₁
      · exact h₂
  have hd : Pairwise (Disjoint on halfOpen) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun x hx hy => hkl ?_
    have he (a : Fin 3) : axis k a = axis l a :=
      brickAxisCellIoc_injective_at hh (Set.mem_pi.mp hx a (Set.mem_univ a))
        (Set.mem_pi.mp hy a (Set.mem_univ a))
    exact Prod.ext (he 0) (Prod.ext (he 1) (he 2))
  have hc (k : Cell) : (volume : Measure V).restrict (halfOpen k) =
      volume.restrict (poissonBrickQ1Cell (poissonUniformBrickCenter n h k) h) := by
    change _ = volume.restrict (brickAxisBox fun a =>
      Icc (poissonUniformBrickCenter n h k a - h / 2) (poissonUniformBrickCenter n h k a + h / 2))
    apply brickAxisBox_restrict_eq
    intro a
    have ha : poissonUniformBrickCenter n h k a = (((axis k a : ℕ) : ℝ) + 1 / 2) * h := by
      fin_cases a <;> rfl
    rw [ha, show (((axis k a : ℕ) : ℝ) + 1 / 2) * h - h / 2 = (axis k a : ℕ) * h by ring,
      show (((axis k a : ℕ) : ℝ) + 1 / 2) * h + h / 2 = (((axis k a : ℕ) : ℝ) + 1) * h by ring]
    exact restrict_Ioc_eq_restrict_Icc
  calc
    _ = volume.restrict large := by
      rw [hD]
      exact brickAxisBox_restrict_eq (fun _ => restrict_Ioo_eq_restrict_Ioc)
    _ = Measure.sum (fun k : Cell => volume.restrict (halfOpen k)) := by
      rw [← hU, Measure.restrict_iUnion hd
        (fun _ => brickAxisBox_measurable fun _ => measurableSet_Ioc)]
    _ = _ := congrArg Measure.sum (funext hc)

private def brickTent (x : ℝ) : ℝ := max 0 (1 - |x|)

private theorem brickTent_posPart (x : ℝ) :
    brickTent x = max (x + 1) 0 - 2 * max x 0 + max (x - 1) 0 := by
  unfold brickTent
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

private theorem brickTent_refine (x : ℝ) :
    brickTent x = (1 / 2) * brickTent (2 * x + 1) + brickTent (2 * x) +
      (1 / 2) * brickTent (2 * x - 1) := by
  have hp (y : ℝ) : max (2 * y) 0 = 2 * max y 0 := by
    simpa using (mul_max_of_nonneg y 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  have h₀ : 2 * x + 1 + 1 = 2 * (x + 1) := by ring
  have h₁ : 2 * x + 1 - 1 = 2 * x := by ring
  have h₂ : 2 * x - 1 + 1 = 2 * x := by ring
  have h₃ : 2 * x - 1 - 1 = 2 * (x - 1) := by ring
  simp only [brickTent_posPart, h₀, h₁, h₂, h₃, hp]
  ring

private theorem brickAxisHat_refine (n : ℕ) {h : ℝ} (hh : 0 < h) (j : Fin n) (x : ℝ) :
    brickTent (x / h - (((j : ℕ) : ℝ) + 1)) =
      ∑ i : Fin (2 * n + 1), Multigrid.linearInterpolation n i j *
        brickTent (x / (h / 2) - (((i : ℕ) : ℝ) + 1)) := by
  let a : Fin (2 * n + 1) := ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
  let b : Fin (2 * n + 1) := ⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩
  let c : Fin (2 * n + 1) := ⟨2 * (j : ℕ) + 2, by have := j.isLt; omega⟩
  have hp (i : Fin (2 * n + 1)) : Multigrid.linearInterpolation n i j =
      (if i = a then 1 / 2 else 0) + (if i = b then 1 else 0) + (if i = c then 1 / 2 else 0) := by
    rw [Multigrid.linearInterpolation_apply]
    simp only [Fin.ext_iff, a, b, c]
    split_ifs <;> first | omega | norm_num
  simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  let s := x / h - (((j : ℕ) : ℝ) + 1)
  have hd : x / (h / 2) = 2 * (x / h) := by
    field_simp [hh.ne']
  have ha : x / (h / 2) - (((a : ℕ) : ℝ) + 1) = 2 * s + 1 := by
    rw [hd]
    push_cast [a]
    dsimp only [s]
    ring
  have hb : x / (h / 2) - (((b : ℕ) : ℝ) + 1) = 2 * s := by
    rw [hd]
    push_cast [b]
    dsimp only [s]
    ring
  have hc : x / (h / 2) - (((c : ℕ) : ℝ) + 1) = 2 * s - 1 := by
    rw [hd]
    push_cast [c]
    dsimp only [s]
    ring
  rw [ha, hb, hc]
  exact brickTent_refine s

/-- Refining a physical cubic grid preserves each coarse trilinear hat
as the fine nodal combination with its column of prolongation coefficients. -/
theorem poissonBrickQ1NodalHat_refine (n : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Fin n × Fin n × Fin n) (x : V) :
    poissonBrickQ1NodalHat n h j x =
      ∑ i, poissonBrickQ1Prolong n i j * poissonBrickQ1NodalHat (2 * n + 1) (h / 2) i x := by
  let f (k : Fin 3) (j : Fin (2 * n + 1)) := brickTent (x k / (h / 2) - (((j : ℕ) : ℝ) + 1))
  let P := Multigrid.linearInterpolation n
  change brickTent (x 0 / h - (((j.1 : ℕ) : ℝ) + 1)) *
      (brickTent (x 1 / h - (((j.2.1 : ℕ) : ℝ) + 1)) *
        brickTent (x 2 / h - (((j.2.2 : ℕ) : ℝ) + 1))) = _
  rw [brickAxisHat_refine n hh j.1, brickAxisHat_refine n hh j.2.1,
    brickAxisHat_refine n hh j.2.2]
  change (∑ i, P i j.1 * f 0 i) * ((∑ i, P i j.2.1 * f 1 i) * ∑ i, P i j.2.2 * f 2 i) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change P a j.1 * f 0 a * (P b j.2.1 * f 1 b * (P c j.2.2 * f 2 c)) =
    (P a j.1 * (P b j.2.1 * P c j.2.2)) * (f 0 a * (f 1 b * f 2 c))
  ring

/-- Halving the cubic mesh width leaves the same open physical domain. -/
theorem poissonUniformBrickDomain_refine (n : ℕ) (h : ℝ) :
    poissonUniformBrickDomain (2 * n + 1) (h / 2) = poissonUniformBrickDomain n h := by
  have he : ((((2 * n + 1 : ℕ) : ℝ) + 1) * (h / 2)) = ((n : ℝ) + 1) * h := by
    push_cast
    ring
  apply SetLike.coe_injective
  exact congrArg (fun w : ℝ => (⋂ k : Fin 3, (fun x : V => x k) ⁻¹' Ioo 0 w : Set V)) he

private def brickSobolevZeroCongr {D E : Opens V} (h : D = E) :
    SobolevEuclideanZero 3 1 2 D ≃ₗ[ℝ] SobolevEuclideanZero 3 1 2 E := by
  subst E
  exact LinearEquiv.refl ℝ _

private theorem brickSobolevZeroCongr_fn {D E : Opens V} (h : D = E)
    (u : SobolevEuclideanZero 3 1 2 D) :
    SobolevMultiIndex.fn (brickSobolevZeroCongr h u).val = SobolevMultiIndex.fn u.val := by
  subst E
  rfl

/-- Identify the fine homogeneous Sobolev energy space with the same
physical domain expressed in coarse-grid coordinates. -/
def poissonBrickQ1RefineDomain (n : ℕ) (h : ℝ) :
    SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain (2 * n + 1) (h / 2)) ≃ₗ[ℝ]
      SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h) :=
  brickSobolevZeroCongr (poissonUniformBrickDomain_refine n h)

/-- The Sobolev identification preserves the physical representative. -/
theorem poissonBrickQ1RefineDomain_fn (n : ℕ) (h : ℝ)
    (u : SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain (2 * n + 1) (h / 2))) :
    SobolevMultiIndex.fn (poissonBrickQ1RefineDomain n h u).val = SobolevMultiIndex.fn u.val :=
  brickSobolevZeroCongr_fn (poissonUniformBrickDomain_refine n h) u

/-- The coefficient transfer identifies each coarse homogeneous basis
function with its exact expansion in the fine Sobolev basis. -/
theorem poissonBrickQ1BasisVector_refine (n : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Fin n × Fin n × Fin n) :
    poissonBrickQ1BasisVector n hh j =
      poissonBrickQ1RefineDomain n h (∑ i, poissonBrickQ1Prolong n i j •
        poissonBrickQ1BasisVector (2 * n + 1) (half_pos hh) i) := by
  apply Subtype.ext
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  rw [poissonBrickQ1RefineDomain_fn]
  refine (poissonBrickQ1BasisVector_ae_eq n hh j).trans ?_
  have hf := poissonBrickQ1BasisVector_sum_rep (2 * n + 1) (half_pos hh)
    (fun i => poissonBrickQ1Prolong n i j) Finset.univ
  have hμ : (volume : Measure V).restrict (poissonUniformBrickDomain (2 * n + 1) (h / 2) : Set V) =
      volume.restrict (poissonUniformBrickDomain n h : Set V) :=
    congrArg (fun D : Opens V => (volume : Measure V).restrict (D : Set V))
      (poissonUniformBrickDomain_refine n h)
  have hae : ae (volume.restrict (poissonUniformBrickDomain n h : Set V)) ≤
      ae (volume.restrict (poissonUniformBrickDomain (2 * n + 1) (h / 2) : Set V)) := by
    rw [hμ]
  have heq : poissonBrickQ1NodalHat n h j =ᵐ[
      volume.restrict (poissonUniformBrickDomain n h : Set V)] (fun x =>
        ∑ i, poissonBrickQ1Prolong n i j * poissonBrickQ1NodalHat (2 * n + 1) (h / 2) i x) :=
    Filter.Eventually.of_forall (poissonBrickQ1NodalHat_refine n hh j)
  exact heq.trans (hf.filter_mono hae).symm

/-- Each coarse conforming cubic space lies in its dyadic refinement
on the same physical domain. -/
theorem poissonBrickQ1NodalSpace_le_refine (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickQ1NodalSpace n hh ≤
      (poissonBrickQ1NodalSpace (2 * n + 1) (half_pos hh)).map
        (poissonBrickQ1RefineDomain n h).toLinearMap := by
  apply Submodule.span_le.2
  rintro _ ⟨j, rfl⟩
  refine ⟨_, Submodule.sum_mem _ (fun i _ => ?_), (poissonBrickQ1BasisVector_refine n hh j).symm⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem integral_two_nodal_combinations {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure V} (a : ι → ℝ) (b : κ → ℝ) (f : ι → V → ℝ) (g : κ → V → ℝ)
    (hint : ∀ p q, Integrable (fun x => f p x * g q x) μ) :
    (∫ x, (∑ p, a p * f p x) * (∑ q, b q * g q x) ∂μ) =
      ∑ p, ∑ q, a p * (∫ x, f p x * g q x ∂μ) * b q := by
  have he (x : V) : (∑ p, a p * f p x) * (∑ q, b q * g q x) =
      ∑ p, ∑ q, a p * (f p x * g q x) * b q := by
    rw [Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hi (p : ι) (q : κ) : Integrable (fun x => a p * (f p x * g q x) * b q) μ :=
    ((hint p q).const_mul _).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  simp only [integral_mul_const, integral_const_mul]

private theorem brickCell_compact (c : V) (h : ℝ) : IsCompact (poissonBrickQ1Cell c h) :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem poissonBrickQ1Shape_contDiff (c : V) (h : ℝ) (p : Fin 2 × Fin 2 × Fin 2) :
    ContDiff ℝ 1 (poissonBrickQ1Shape c h p) := by
  have hf (i : Fin 2) (a : ℝ) : ContDiff ℝ 1 (rectangleAxisHat i a h) := by
    change ContDiff ℝ 1 (fun t : ℝ =>
      (if i = 0 then 1 else 0) + rectangleAxisSlope i * ((t - (a - h / 2)) / h))
    fun_prop
  have hproj (k : Fin 3) : ContDiff ℝ 1 (fun x : V => x k) :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff
  exact ((hf p.1 (c 0)).comp (hproj 0)).mul
    (((hf p.2.1 (c 1)).comp (hproj 1)).mul ((hf p.2.2 (c 2)).comp (hproj 2)))

private theorem brickCell_restrict_le_domain (n : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    (volume : Measure V).restrict (poissonBrickQ1Cell (poissonUniformBrickCenter n h k) h) ≤
      volume.restrict (poissonUniformBrickDomain n h : Set V) := by
  rw [poissonUniformBrickDomain_volume n hh]
  exact Measure.le_sum (fun l : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
    (volume : Measure V).restrict (poissonBrickQ1Cell (poissonUniformBrickCenter n h l) h)) k

/-- The mass matrix of the conforming cubic Sobolev basis under the
physical $L^2$ pairing. -/
def poissonBrickWeakMass (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  fun i j => inner ℝ
    (SobolevMultiIndex.fnL ℝ B 1 2 _ volume (poissonBrickQ1BasisVector n hh i).val)
    (SobolevMultiIndex.fnL ℝ B 1 2 _ volume (poissonBrickQ1BasisVector n hh j).val)

/-- The physical consistent mass assembly is the exact weak mass matrix
of the homogeneous cubic nodal basis. -/
theorem poissonBrickWeakMass_eq (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickWeakMass n hh = poissonBrickPhysicalMass n h := by
  classical
  ext i j
  let D := poissonUniformBrickDomain n h
  let u := (poissonBrickQ1BasisVector n hh i).val
  let v := (poissonBrickQ1BasisVector n hh j).val
  let f := SobolevMultiIndex.fnL ℝ B 1 2 D volume
  have hint : Integrable (fun x => SobolevMultiIndex.fn u x * SobolevMultiIndex.fn v x)
      (volume.restrict (D : Set V)) := (L2.integrable_inner (𝕜 := ℝ) (f u) (f v)).congr
    (Filter.Eventually.of_forall fun x => by simp [f, RCLike.inner_apply, mul_comm])
  unfold poissonBrickWeakMass poissonBrickPhysicalMass
  simp only [Matrix.sum_apply]
  rw [L2.inner_eq_integral_mul]
  change (∫ x, SobolevMultiIndex.fn u x * SobolevMultiIndex.fn v x
    ∂volume.restrict (D : Set V)) = _
  rw [show volume.restrict (D : Set V) = _ from poissonUniformBrickDomain_volume n hh,
    integral_sum_measure (by rwa [← poissonUniformBrickDomain_volume n hh]), tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c := poissonUniformBrickCenter n h k
  let U := poissonBrickQ1Cell c h
  let S := poissonBrickCellScatter n k
  have hU : MeasurableSet U := (brickCell_compact c h).measurableSet
  have hle := brickCell_restrict_le_domain n hh k
  have hu := (poissonBrickQ1BasisVector_ae_eq n hh i).filter_mono (ae_mono hle)
  have hv := (poissonBrickQ1BasisVector_ae_eq n hh j).filter_mono (ae_mono hle)
  calc
    _ = ∫ x in U, (∑ p, S i p * poissonBrickQ1Shape c h p x) *
          (∑ q, S j q * poissonBrickQ1Shape c h q x) := by
      apply integral_congr_ae
      filter_upwards [hu, hv, ae_restrict_mem hU] with x hux hvx hx
      rw [hux, hvx, poissonBrickQ1NodalHat_on_cell hh k i hx,
        poissonBrickQ1NodalHat_on_cell hh k j hx]
    _ = ∑ p, ∑ q, S i p * poissonBrickQ1ElementMass c h p q * S j q := by
      apply integral_two_nodal_combinations
      intro p q
      exact ((poissonBrickQ1Shape_contDiff c h p).continuous.mul
        (poissonBrickQ1Shape_contDiff c h q).continuous).continuousOn.integrableOn_compact
          (brickCell_compact c h)
    _ = _ := by
      change _ = (S * poissonBrickQ1ElementMass c h * Sᵀ) i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm

/-- The open interior of a physical coordinate cube. -/
def poissonBrickQ1Interior (c : V) (h : ℝ) : Opens V :=
  EuclideanSpace.axisBox (fun a => c a - h / 2) (fun a => c a + h / 2)

private theorem poissonBrickQ1Interior_set (c : V) (h : ℝ) :
    (poissonBrickQ1Interior c h : Set V) =
      brickAxisBox (fun a => Ioo (c a - h / 2) (c a + h / 2)) := by
  ext x
  change (x ∈ ⋂ a : Fin 3, (fun y : V => y a) ⁻¹' Ioo (c a - h / 2) (c a + h / 2)) ↔
    x.ofLp ∈ univ.pi (fun a : Fin 3 => Ioo (c a - h / 2) (c a + h / 2))
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]

/-- The closed cube and its interior have the same restricted volume. -/
theorem poissonBrickQ1Interior_restrict_eq (c : V) (h : ℝ) :
    (volume : Measure V).restrict (poissonBrickQ1Interior c h : Set V) =
      volume.restrict (poissonBrickQ1Cell c h) := by
  rw [poissonBrickQ1Interior_set]
  exact brickAxisBox_restrict_eq (fun _ => restrict_Ioo_eq_restrict_Icc)

/-- Each open grid cell lies in the open uniform cubic domain. -/
theorem poissonBrickQ1Interior_le_domain (n : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    poissonBrickQ1Interior (poissonUniformBrickCenter n h k) h ≤ poissonUniformBrickDomain n h := by
  let c := poissonUniformBrickCenter n h k
  intro x hx
  have haxis (j : Fin (n + 1)) (t : ℝ)
      (ht : t ∈ Ioo ((((j : ℕ) : ℝ) + 1 / 2) * h - h / 2)
        ((((j : ℕ) : ℝ) + 1 / 2) * h + h / 2)) :
      t ∈ Ioo 0 (((n : ℝ) + 1) * h) := by
    have hj : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    have hlo : 0 ≤ (((j : ℕ) : ℝ) + 1 / 2) * h - h / 2 := by
      calc
        _ ≤ ((j : ℕ) : ℝ) * h := by positivity
        _ = _ := by ring
    have hhi : (((j : ℕ) : ℝ) + 1 / 2) * h + h / 2 ≤ (((n : ℝ) + 1) * h) := by
      nlinarith only [mul_le_mul_of_nonneg_right hj hh.le]
    exact ⟨hlo.trans_lt ht.1, ht.2.trans_le hhi⟩
  change x ∈ ⋂ a : Fin 3, (fun y : V => y a) ⁻¹' Ioo (c a - h / 2) (c a + h / 2) at hx
  apply Set.mem_iInter.mpr
  intro a
  have hx' := Set.mem_iInter.mp hx a
  fin_cases a
  · exact haxis k.1 (x 0) hx'
  · exact haxis k.2.1 (x 1) hx'
  · exact haxis k.2.2 (x 2) hx'

/-- The physical volume of the grid also decomposes over the open cells. -/
theorem poissonUniformBrickDomain_open_volume (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (volume : Measure V).restrict ↑(poissonUniformBrickDomain n h) =
      Measure.sum (fun k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
        volume.restrict ↑(poissonBrickQ1Interior (poissonUniformBrickCenter n h k) h)) := by
  refine (poissonUniformBrickDomain_volume n hh).trans (congrArg Measure.sum ?_)
  funext k
  exact (poissonBrickQ1Interior_restrict_eq (poissonUniformBrickCenter n h k) h).symm

private theorem brickWeakDeriv_ae_on_cell (n : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (i : Fin n × Fin n × Fin n) (a : Fin 3) :
    let c := poissonUniformBrickCenter n h k
    SobolevMultiIndex.weakDeriv (poissonBrickQ1BasisVector n hh i).val (MultiIndexLE.single a) =ᵐ[
      volume.restrict (poissonBrickQ1Cell c h)] (fun x =>
        ∑ p, poissonBrickCellScatter n k i p *
          fderiv ℝ (poissonBrickQ1Shape c h p) x (EuclideanSpace.single a 1)) := by
  intro c
  let U := poissonBrickQ1Interior c h
  let S := poissonBrickCellScatter n k
  let u := (poissonBrickQ1BasisVector n hh i).val
  let ψ (x : V) := ∑ p, S i p * poissonBrickQ1Shape c h p x
  have hle : U ≤ poissonUniformBrickDomain n h := poissonBrickQ1Interior_le_domain n hh k
  have hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (U : Set V)] ψ := by
    have hi := (poissonBrickQ1BasisVector_ae_eq n hh i).filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 hle) le_rfl))
    refine hi.trans ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hx' : x ∈ poissonBrickQ1Cell c h := by
      have hmem := Set.mem_pi.mp (show x ∈ brickAxisBox (fun a =>
          Ioo (c a - h / 2) (c a + h / 2)) from (poissonBrickQ1Interior_set c h) ▸ hx)
      exact Set.mem_pi.mpr fun a ha => Ioo_subset_Icc_self (hmem a ha)
    exact poissonBrickQ1NodalHat_on_cell hh k i hx'
  have hw : HasWeakIteratedLineDerivOn ![EuclideanSpace.single a (1 : ℝ)] (SobolevMultiIndex.fn u)
      (SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)) U volume := by
    have hlocal := (SobolevMultiIndex.hasWeakIteratedLineDerivOn u (MultiIndexLE.single a)).mono hle
    have hd := hlocal.of_perm (multiIndexTuple_single_perm (B : Fin 3 → V) a)
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hd
  have hψ : ContDiff ℝ 1 ψ :=
    ContDiff.sum fun p _ => contDiff_const.mul (poissonBrickQ1Shape_contDiff c h p)
  have hclass : HasWeakIteratedLineDerivOn ![EuclideanSpace.single a (1 : ℝ)] ψ
      (fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1)) U volume := by
    have hd := (hψ.hasWeakFDerivOn (Ω := U) (μ := volume)).lineDeriv
      ![EuclideanSpace.single a (1 : ℝ)]
    simpa only [continuousMultilinearCurryFin1_symm_apply, Matrix.cons_val_zero] using hd
  have huniq := (ae_restrict_iff' U.isOpen.measurableSet).2
    ((hw.congr_ae hu (Filter.EventuallyEq.rfl)).ae_eq hclass)
  rw [← poissonBrickQ1Interior_restrict_eq]
  filter_upwards [huniq] with x hx
  rw [hx]
  change fderiv ℝ (fun y => ∑ p, S i p * poissonBrickQ1Shape c h p y) x _ = _
  rw [fderiv_fun_sum (fun p _ => (contDiff_const.mul
    (poissonBrickQ1Shape_contDiff c h p)).differentiable (by norm_num) x)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fderiv_const_mul ((poissonBrickQ1Shape_contDiff c h p).differentiable (by norm_num) x),
    smul_apply, smul_eq_mul]

/-- The Poisson Dirichlet form on the actual conforming cubic Sobolev hats. -/
def poissonBrickWeakStiffness (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  fun i j => Elliptic.dirichletForm (poissonUniformBrickDomain n h)
    (poissonBrickQ1BasisVector n hh i).val (poissonBrickQ1BasisVector n hh j).val

/-- The weak gradient Gram matrix is obtained by assembling the physical
trilinear stiffness contributions of the cubic cells. -/
theorem poissonBrickWeakStiffness_eq (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickWeakStiffness n hh = poissonBrickPhysicalStiffness n h := by
  classical
  ext i j
  let D := poissonUniformBrickDomain n h
  let u := (poissonBrickQ1BasisVector n hh i).val
  let v := (poissonBrickQ1BasisVector n hh j).val
  let wu (a : Fin 3) := SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)
  let wv (a : Fin 3) := SobolevMultiIndex.weakDeriv v (MultiIndexLE.single a)
  let g (x : V) := ∑ a : Fin 3, wu a x * wv a x
  have hg : Integrable g (volume.restrict (D : Set V)) := by
    apply integrable_finsetSum Finset.univ
    intro a _
    exact (L2.integrable_inner (𝕜 := ℝ) (wu a) (wv a)).congr
      (Filter.Eventually.of_forall fun x => by simp [RCLike.inner_apply, mul_comm])
  change Elliptic.dirichletForm D u v = poissonBrickPhysicalStiffness n h i j
  rw [Elliptic.dirichletForm_apply]
  change (∫ x, g x ∂volume.restrict (D : Set V)) = _
  rw [poissonUniformBrickDomain_volume n hh, integral_sum_measure
    (by rwa [← poissonUniformBrickDomain_volume n hh]), tsum_fintype]
  unfold poissonBrickPhysicalStiffness
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c := poissonUniformBrickCenter n h k
  let U := poissonBrickQ1Cell c h
  let S := poissonBrickCellScatter n k
  let d (p : Fin 2 × Fin 2 × Fin 2) (a : Fin 3) (x : V) :=
    fderiv ℝ (poissonBrickQ1Shape c h p) x (EuclideanSpace.single a 1)
  let f (r : Fin n × Fin n × Fin n) (a : Fin 3) (x : V) := ∑ p, S r p * d p a x
  have hc (p : Fin 2 × Fin 2 × Fin 2) (a : Fin 3) : Continuous (d p a) :=
    ((poissonBrickQ1Shape_contDiff c h p).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfc (r : Fin n × Fin n × Fin n) (a : Fin 3) : Continuous (f r a) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (hc p a)
  have hInt (p q : Fin 2 × Fin 2 × Fin 2) (a : Fin 3) :
      IntegrableOn (fun x => d p a x * d q a x) U :=
    ((hc p a).mul (hc q a)).continuousOn.integrableOn_compact (brickCell_compact c h)
  have hu : ∀ᵐ x ∂volume.restrict U, ∀ a : Fin 3, wu a x = f i a x :=
    ae_all_iff.2 (fun a => brickWeakDeriv_ae_on_cell n hh k i a)
  have hv : ∀ᵐ x ∂volume.restrict U, ∀ a : Fin 3, wv a x = f j a x :=
    ae_all_iff.2 (fun a => brickWeakDeriv_ae_on_cell n hh k j a)
  calc
    _ = ∫ x in U, ∑ a : Fin 3, f i a x * f j a x := by
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hux hvx
      exact Finset.sum_congr rfl fun a _ => by rw [hux a, hvx a]
    _ = ∑ a : Fin 3, ∑ p, ∑ q, S i p * (∫ x in U, d p a x * d q a x) * S j q := by
      calc
        _ = ∑ a : Fin 3, ∫ x in U, f i a x * f j a x :=
          integral_finsetSum (f := fun a x => f i a x * f j a x) Finset.univ (fun a _ =>
            ((hfc i a).mul (hfc j a)).continuousOn.integrableOn_compact (brickCell_compact c h))
        _ = _ := Finset.sum_congr rfl fun a _ =>
          integral_two_nodal_combinations (S i) (S j) (fun p => d p a) (fun q => d q a)
            (fun p q => hInt p q a)
    _ = ∑ p, ∑ q, S i p * poissonBrickQ1ElementStiffness c h p q * S j q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change _ = S i p * (∫ x in U, ∑ a : Fin 3, d p a x * d q a x) * S j q
      rw [integral_finsetSum _ (fun a _ => hInt p q a), Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      change _ = (S * poissonBrickQ1ElementStiffness c h * Sᵀ) i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm

/-- The cubic stencil represents the actual homogeneous Galerkin stiffness. -/
theorem poissonBrickWeakStiffness_eq_stencil (n : ℕ) {h : ℝ} (hh : 0 < h) :
    poissonBrickWeakStiffness n hh = poissonBrickQ1Stencil n h :=
  (poissonBrickWeakStiffness_eq n hh).trans (poissonBrickPhysicalStiffness_eq n hh)

/-- Every square-integrable physical source has the assembled cubic weak
load given by its integrals against the conforming nodal basis. -/
theorem poissonBrickWeakLoad_eq (n : ℕ) {h : ℝ} (hh : 0 < h)
    (f : Lp ℝ 2 (volume.restrict (poissonUniformBrickDomain n h : Set V))) :
    (fun i => Elliptic.load (poissonUniformBrickDomain n h) f
      (poissonBrickQ1BasisVector n hh i).val) =
      poissonBrickPhysicalLoad n h (fun x => f x) := by
  classical
  funext i
  let D := poissonUniformBrickDomain n h
  let u := (poissonBrickQ1BasisVector n hh i).val
  let g (x : V) := f x * SobolevMultiIndex.fn u x
  have hint : Integrable g (volume.restrict (D : Set V)) :=
    (Lp.memLp f).integrable_mul (SobolevMultiIndex.memLp u)
  change Elliptic.load D f u = _
  rw [Elliptic.load_apply]
  change (∫ x, g x ∂volume.restrict (D : Set V)) = _
  conv_lhs =>
    rw [poissonUniformBrickDomain_volume n hh, integral_sum_measure
      (by rwa [← poissonUniformBrickDomain_volume n hh]), tsum_fintype]
  unfold poissonBrickPhysicalLoad
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c := poissonUniformBrickCenter n h k
  let U := poissonBrickQ1Cell c h
  let S := poissonBrickCellScatter n k
  have hUc : IsCompact U := brickCell_compact c h
  have hle := brickCell_restrict_le_domain n hh k
  have hf : MemLp (fun x => f x) 2 (volume.restrict U) := (Lp.memLp f).mono_measure hle
  have hv := (poissonBrickQ1BasisVector_ae_eq n hh i).filter_mono (ae_mono hle)
  have hp (p : Fin 2 × Fin 2 × Fin 2) :
      IntegrableOn (fun x => f x * poissonBrickQ1Shape c h p x) U := by
    have hL : MemLp (poissonBrickQ1Shape c h p) 2 (volume.restrict U) :=
      (poissonBrickQ1Shape_contDiff c h p).continuous.memLp_restrict_of_isCompact_closure
        (by rw [hUc.isClosed.closure_eq]; exact hUc)
    exact hf.integrable_mul hL
  calc
    _ = ∫ x in U, ∑ p, S i p * (f x * poissonBrickQ1Shape c h p x) := by
      apply integral_congr_ae
      filter_upwards [hv, ae_restrict_mem hUc.measurableSet] with x hvx hx
      change f x * SobolevMultiIndex.fn u x = _
      rw [hvx, poissonBrickQ1NodalHat_on_cell hh k i hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => (hp p).const_mul _)]
      simp only [Matrix.mulVec, dotProduct, integral_const_mul]
      rfl

end
end ElmanSilvesterWathen.Chapter02
