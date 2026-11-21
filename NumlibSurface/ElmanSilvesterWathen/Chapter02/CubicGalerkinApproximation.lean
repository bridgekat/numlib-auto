/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicInterpolation

/-! # Global interpolation and Galerkin approximation on the uniform cubic mesh -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Approximation SobolevMultiIndex EuclideanSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "Corner" => (Fin 2 × Fin 2 × Fin 2)

/-- The physical conforming interpolant with the prescribed values at the
free vertices of the uniform cubic grid. -/
def poissonBrickQ1GlobalInterpolate (n : ℕ) (h : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∑ i, u (poissonBrickInteriorVertex n h i) * poissonBrickQ1NodalHat n h i x

private def brickCellVertexCoordinate (n : ℕ)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner) : Fin 3 → ℕ :=
  ![(k.1 : ℕ) + (p.1 : ℕ), (k.2.1 : ℕ) + (p.2.1 : ℕ), (k.2.2 : ℕ) + (p.2.2 : ℕ)]

private theorem brickCellVertexCoordinate_le (n : ℕ)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner) (a : Fin 3) :
    brickCellVertexCoordinate n k p a ≤ n + 1 := by
  have h (i : Fin (n + 1)) (j : Fin 2) : (i : ℕ) + (j : ℕ) ≤ n + 1 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  fin_cases a
  · exact h k.1 p.1
  · exact h k.2.1 p.2.1
  · exact h k.2.2 p.2.2

private theorem brickCellVertexCoordinate_apply (n : ℕ) (h : ℝ)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner) (a : Fin 3) :
    poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p a =
      (brickCellVertexCoordinate n k p a : ℝ) * h := by
  have hpos (i : Fin (n + 1)) (j : Fin 2) :
      (((i : ℕ) : ℝ) + 1 / 2) * h - h / 2 + (j : ℕ) * h =
        (((i : ℕ) + (j : ℕ) : ℕ) : ℝ) * h := by
    push_cast
    ring
  fin_cases a
  · exact hpos k.1 p.1
  · exact hpos k.2.1 p.2.1
  · exact hpos k.2.2 p.2.2

private theorem brickCellVertex_mem_closure (n : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner) :
    poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p ∈
      closure (poissonUniformBrickDomain n h : Set V) := by
  have hm : ∀ i : Fin 3, (0 : ℝ) < ((n : ℝ) + 1) * h := fun _ => by positivity
  change _ ∈ closure (↑(EuclideanSpace.axisBox (d := 3)
    (fun _ => 0) (fun _ => ((n : ℝ) + 1) * h)) : Set V)
  apply (EuclideanSpace.mem_closure_axisBox_iff _ _ hm).2
  intro a
  rw [brickCellVertexCoordinate_apply]
  have hupper : (brickCellVertexCoordinate n k p a : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast brickCellVertexCoordinate_le n k p a
  exact ⟨by positivity, mul_le_mul_of_nonneg_right hupper hh.le⟩

private theorem brickCellVertex_is_interior (n : ℕ) {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner)
    (hx : poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p ∈
      poissonUniformBrickDomain n h) :
    ∃ i : Fin n × Fin n × Fin n, poissonBrickInteriorVertex n h i =
      poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p := by
  let a := brickCellVertexCoordinate n k p
  have hmem := EuclideanSpace.mem_axisBox.1 (show
    poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p ∈
      EuclideanSpace.axisBox (fun _ => 0) (fun _ => ((n : ℝ) + 1) * h) from hx)
  have h₀ (r : Fin 3) : 0 < a r := by
    have hr := (hmem r).1
    rw [brickCellVertexCoordinate_apply] at hr
    exact_mod_cast (pos_of_mul_pos_left hr hh.le)
  have h₁ (r : Fin 3) : a r < n + 1 := by
    have hr := (hmem r).2
    rw [brickCellVertexCoordinate_apply] at hr
    exact_mod_cast (lt_of_mul_lt_mul_right hr hh.le)
  let i (r : Fin 3) : Fin n := ⟨a r - 1, by have := h₀ r; have := h₁ r; omega⟩
  have hi (r : Fin 3) : ((i r : ℕ) : ℝ) + 1 = a r := by
    exact_mod_cast (Nat.sub_add_cancel (h₀ r))
  refine ⟨(i 0, i 1, i 2), ?_⟩
  ext r
  rw [brickCellVertexCoordinate_apply]
  fin_cases r
  · exact congrArg (· * h) (hi 0)
  · exact congrArg (· * h) (hi 1)
  · exact congrArg (· * h) (hi 2)

private theorem brickInteriorVertex_inj (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (poissonBrickInteriorVertex n h) := by
  intro i j hij
  have hcoord (a : Fin 3) := congrArg (fun x : V => x a) hij
  have hidx (a b : Fin n) (he : ((((a : ℕ) : ℝ) + 1) * h) = ((((b : ℕ) : ℝ) + 1) * h)) :
      a = b := by
    apply Fin.ext
    have hr := (mul_left_inj' hh.ne').1 he
    exact_mod_cast (show ((a : ℕ) : ℝ) = (b : ℕ) by linarith only [hr])
  exact Prod.ext (hidx i.1 j.1 (hcoord 0)) (Prod.ext
    (hidx i.2.1 j.2.1 (hcoord 1)) (hidx i.2.2 j.2.2 (hcoord 2)))

private theorem brickGlobalInterpolate_cell_value (n : ℕ) {h : ℝ} (hh : 0 < h) (u : V → ℝ)
    (hu : EqOn u 0 (frontier (poissonUniformBrickDomain n h : Set V)))
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (p : Corner) :
    (∑ i, u (poissonBrickInteriorVertex n h i) * poissonBrickCellScatter n k i p) =
      u (poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p) := by
  let x := poissonBrickQ1Vertex (poissonUniformBrickCenter n h k) h p
  by_cases hx : x ∈ poissonUniformBrickDomain n h
  · obtain ⟨i, hi⟩ := brickCellVertex_is_interior n hh k p hx
    have he (j : Fin n × Fin n × Fin n) : x = poissonBrickInteriorVertex n h j ↔ j = i := by
      constructor
      · intro hj
        exact brickInteriorVertex_inj n hh (hj.symm.trans hi.symm)
      · rintro rfl
        exact hi.symm
    simp only [poissonBrickCellScatter_apply hh, show poissonBrickQ1Vertex
      (poissonUniformBrickCenter n h k) h p = x from rfl, he, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi]
  · have hn : x ∉ (poissonUniformBrickDomain n h : Set V) := hx
    have hin : x ∉ interior (poissonUniformBrickDomain n h : Set V) := by
      rwa [(poissonUniformBrickDomain n h).isOpen.interior_eq]
    have hz : u x = 0 := hu ⟨brickCellVertex_mem_closure n hh k p, hin⟩
    have he (j : Fin n × Fin n × Fin n) : x ≠ poissonBrickInteriorVertex n h j := fun he =>
      hx (he.symm ▸ poissonBrickInteriorVertex_mem_domain n hh j)
    simp only [poissonBrickCellScatter_apply hh, show poissonBrickQ1Vertex
      (poissonUniformBrickCenter n h k) h p = x from rfl, he, ite_false, mul_zero,
      Finset.sum_const_zero, hz]

/-- On a physical cell the global conforming interpolant is the local
interpolant of all eight corner values, including the Dirichlet values. -/
theorem poissonBrickQ1GlobalInterpolate_on_cell (n : ℕ) {h : ℝ} (hh : 0 < h) (u : V → ℝ)
    (hu : EqOn u 0 (frontier (poissonUniformBrickDomain n h : Set V)))
    (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) {x : V}
    (hx : x ∈ poissonBrickQ1Cell (poissonUniformBrickCenter n h k) h) :
    poissonBrickQ1GlobalInterpolate n h u x =
      poissonBrickQ1Interpolate (poissonUniformBrickCenter n h k) h u x := by
  let c := poissonUniformBrickCenter n h k
  let S := poissonBrickCellScatter n k
  let A (i : Fin n × Fin n × Fin n) := u (poissonBrickInteriorVertex n h i)
  let b (p : Corner) := poissonBrickQ1Shape c h p x
  unfold poissonBrickQ1GlobalInterpolate
  simp_rw [poissonBrickQ1NodalHat_on_cell hh k _ hx]
  change (∑ i, A i * ∑ p, S i p * b p) = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, poissonBrickQ1Interpolate, nodalInterp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he := brickGlobalInterpolate_cell_value n hh u hu k p
  change ∑ i, A i * S i p = u (poissonBrickQ1Vertex c h p) at he
  rw [he]
  exact mul_comm _ _

/-- The homogeneous Galerkin-space interpolant with the free nodal values
of a given physical function. -/
def poissonBrickQ1GlobalInterpolant (n : ℕ) {h : ℝ} (hh : 0 < h) (v : V → ℝ) :
    poissonBrickQ1NodalSpace n hh :=
  ⟨∑ i, v (poissonBrickInteriorVertex n h i) • poissonBrickQ1BasisVector n hh i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))⟩

/-- The assembled Sobolev interpolant has its continuous physical
representation given by the free nodal sum. -/
theorem poissonBrickQ1GlobalInterpolant_ae_eq (n : ℕ) {h : ℝ} (hh : 0 < h) (v : V → ℝ) :
    fn (poissonBrickQ1GlobalInterpolant n hh v).val.val =ᵐ[
      volume.restrict (poissonUniformBrickDomain n h : Set V)]
      poissonBrickQ1GlobalInterpolate n h v :=
  poissonBrickQ1BasisVector_sum_rep n hh _ Finset.univ

private def brickDerivativeSq (U : Opens V) (m : ℕ) (f : V → ℝ) : ℝ :=
  (sobolevSeminorm f m 2 U volume).toReal ^ 2

private theorem brickDerivativeSq_eq_sum (n : ℕ) {h : ℝ} (hh : 0 < h)
    {m : ℕ} {f : V → ℝ} (hf : MemSobolev f m 2 (poissonUniformBrickDomain n h) volume) :
    brickDerivativeSq (poissonUniformBrickDomain n h) m f =
      ∑ k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1),
        brickDerivativeSq (poissonBrickQ1Interior (poissonUniformBrickCenter n h k) h) m f := by
  let D := poissonUniformBrickDomain n h
  let cell (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    poissonBrickQ1Interior (poissonUniformBrickCenter n h k) h
  have hU (k) : cell k ≤ D := poissonBrickQ1Interior_le_domain n hh k
  have key (U : Opens V) (g : V → V [×m]→L[ℝ] ℝ)
      (hg : MemLp g 2 (volume.restrict (U : Set V))) :
      eLpNorm g 2 (volume.restrict (U : Set V)) ^ ((2 : ℝ≥0∞).toReal) =
        ∫⁻ x in (U : Set V), ‖g x‖ₑ ^ ((2 : ℝ≥0∞).toReal) := by
    have hp : ((2 : ℝ≥0∞).toReal) ≠ 0 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp,
      ENNReal.rpow_one]
  have hs : sobolevSeminorm f m 2 D volume ^ ((2 : ℝ≥0∞).toReal) =
      ∑ k, sobolevSeminorm f m 2 (cell k) volume ^ ((2 : ℝ≥0∞).toReal) := by
    unfold sobolevSeminorm
    rw [key D _ (hf.memLp_weakIteratedFDeriv le_rfl)]
    conv_lhs =>
      rw [poissonUniformBrickDomain_open_volume n hh, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [key (cell k) _ ((hf.mono_set (hU k)).memLp_weakIteratedFDeriv le_rfl)]
    refine setLIntegral_congr_fun_ae (cell k).isOpen.measurableSet ?_
    filter_upwards [((hf.hasWeakIteratedFDerivOn le_rfl).mono (hU k)).weakIteratedFDeriv_ae_eq]
      with x hx hxU
    rw [hx hxU]
  have hS : (sobolevSeminorm f m 2 D volume) ^ (2 : ℕ) =
      ∑ k, (sobolevSeminorm f m 2 (cell k) volume) ^ (2 : ℕ) := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast]
      using hs
  have hr := congrArg ENNReal.toReal hS
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.pow_ne_top
    (hf.mono_set (hU k)).sobolevSeminorm_ne_top)] at hr
  simpa only [brickDerivativeSq, ENNReal.toReal_pow] using hr

private theorem brickInterior_subset_closedCell (c : V) (h : ℝ) :
    (poissonBrickQ1Interior c h : Set V) ⊆ poissonBrickQ1Cell c h := by
  intro x hx
  exact Set.mem_pi.mpr fun a _ => Ioo_subset_Icc_self ((EuclideanSpace.mem_axisBox.1 hx) a)

/-- The physical conforming cubic interpolant has first-order approximation
in the global gradient seminorm, uniformly in the grid and the width. -/
theorem poissonBrickQ1GlobalInterpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : ℝ), 0 < h → ∀ v : V → ℝ,
      MemSobolev v 2 2 (poissonUniformBrickDomain n h) volume →
      ContinuousOn v (closure (poissonUniformBrickDomain n h : Set V)) →
      EqOn v 0 (frontier (poissonUniformBrickDomain n h : Set V)) →
      (sobolevSeminorm (v - poissonBrickQ1GlobalInterpolate n h v) 1 2
        (poissonUniformBrickDomain n h) volume).toReal ≤
        C * h * (sobolevSeminorm v 2 2 (poissonUniformBrickDomain n h) volume).toReal := by
  obtain ⟨C, hC, hloc⟩ := poissonBrickQ1Interpolate_gradient_bound
  refine ⟨C, hC, fun n h hh v hv hcv hv₀ => ?_⟩
  let D := poissonUniformBrickDomain n h
  let w := v - poissonBrickQ1GlobalInterpolate n h v
  let U (k : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    poissonBrickQ1Interior (poissonUniformBrickCenter n h k) h
  let I := (poissonBrickQ1GlobalInterpolant n hh v).val.val
  have hI : MemSobolev (poissonBrickQ1GlobalInterpolate n h v) 1 2 D volume :=
    (memSobolev_fn I).congr_ae (poissonBrickQ1GlobalInterpolant_ae_eq n hh v)
  have hw : MemSobolev w 1 2 D volume := (hv.mono_order (by decide : (1 : ℕ∞) ≤ 2)).sub hI
  change (sobolevSeminorm w 1 2 D volume).toReal ≤ C * h * (sobolevSeminorm v 2 2 D volume).toReal
  apply (sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hC hh.le) ENNReal.toReal_nonneg)).1
  rw [mul_pow]
  change brickDerivativeSq D 1 w ≤ (C * h) ^ 2 * brickDerivativeSq D 2 v
  rw [brickDerivativeSq_eq_sum n hh hw, brickDerivativeSq_eq_sum n hh hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let c := poissonUniformBrickCenter n h k
  have hU : U k ≤ D := poissonBrickQ1Interior_le_domain n hh k
  have hK : MemSobolev v 2 2 (U k) volume := hv.mono_set hU
  have hVc := hcv.mono (closure_mono (SetLike.coe_subset_coe.2 hU))
  have hlocK := hloc c h hh v hK hVc
  have ha : w =ᵐ[volume.restrict (U k : Set V)] v - poissonBrickQ1Interpolate c h v := by
    filter_upwards [ae_restrict_mem (U k).isOpen.measurableSet] with x hx
    have he := poissonBrickQ1GlobalInterpolate_on_cell n hh v hv₀ k
      (brickInterior_subset_closedCell c h hx)
    change v x - poissonBrickQ1GlobalInterpolate n h v x = v x - poissonBrickQ1Interpolate c h v x
    rw [he]
  rw [← sobolevSeminorm_congr_ae (k := 1) ha] at hlocK
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.sobolevSeminorm_ne_top) hlocK
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC hh.le)] at hreal
  change brickDerivativeSq (U k) 1 w ≤ (C * h) ^ 2 * brickDerivativeSq (U k) 2 v
  simpa only [brickDerivativeSq, mul_pow] using
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2)

private theorem sobolevSeminorm_one_eq_gradNorm {d : ℕ} {D : Opens (FlowSpace d)}
    (u : SobolevEuclidean d 1 2 D) :
    (sobolevSeminorm (fn u) 1 2 D volume).toReal = gradNorm u := by
  let E := FlowSpace d
  let μ := volume.restrict (D : Set E)
  let L := continuousMultilinearCurryFin1 ℝ E ℝ
  let w := weakIteratedFDeriv 1 (fn u) D volume
  have hw := ((memSobolev_fn u).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hL := L.continuous.comp_aestronglyMeasurable hw
  have hcoord (i : Fin d) :
      (fun x => L (w x) (EuclideanSpace.single i 1)) =ᵐ[μ]
        weakDeriv u (MultiIndexLE.single i) := by
    let a : Fin 1 → Fin d := fun _ => i
    have hi : (⟨multiIndexCount a, (sum_multiIndexCount a).le⟩ : MultiIndexLE (Fin d) 1) =
        MultiIndexLE.single i := by
      apply Subtype.ext
      funext j
      by_cases h : i = j
      · subst j
        simp [a, multiIndexCount]
      · simp [a, multiIndexCount, h]
    have heq := weakDeriv_multiIndexCount_ae_eq u (by decide : 1 ≤ 1) a
    rw [hi] at heq
    filter_upwards [heq] with x hx
    change continuousMultilinearCurryFin1 ℝ E ℝ (w x) (EuclideanSpace.single i 1) = _
    rw [continuousMultilinearCurryFin1_apply]
    refine (congrArg (w x) ?_).trans hx.symm
    funext j
    fin_cases j
    simp [a, basisFun_toBasis_apply]
  have he := SobolevEuclidean.eLpNorm_eq_gradNorm_of_forall_ae_eq u hL hcoord
  have hnorm : eLpNorm (fun x => L (w x)) 2 μ = eLpNorm w 2 μ :=
    eLpNorm_congr_norm_ae hL hw (.of_forall fun x => L.norm_map (w x))
  rw [hnorm] at he
  rw [sobolevSeminorm, he, ENNReal.toReal_ofReal (gradNorm_nonneg _)]

/-- A homogeneous cubic Galerkin approximation inherits the uniform
first-order gradient estimate when the exact solution has a continuous
$H^2$ representative vanishing on the physical boundary. -/
theorem poissonBrickQ1Galerkin_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (hh : 0 < h) (v : V → ℝ),
      let D := poissonUniformBrickDomain n h
      MemSobolev v 2 2 D volume →
      ContinuousOn v (closure (D : Set V)) → EqOn v 0 (frontier (D : Set V)) →
      ∀ u : SobolevEuclidean 3 1 2 D,
        fn u =ᵐ[volume.restrict (D : Set V)] v →
        ∀ uh : poissonBrickQ1NodalSpace n hh,
          (∀ z : poissonBrickQ1NodalSpace n hh,
            Elliptic.dirichletForm D (u - uh.val.val) z.val.val = 0) →
          gradNorm (u - uh.val.val) ≤ C * h * (sobolevSeminorm v 2 2 D volume).toReal := by
  obtain ⟨C, hC, hI⟩ := poissonBrickQ1GlobalInterpolate_gradient_bound
  refine ⟨C, hC, fun n h hh v => ?_⟩
  intro D hv hcont hz u hu uh horth
  let I := poissonBrickQ1GlobalInterpolant n hh v
  let e := u - uh.val.val
  let q := (uh - I).val.val
  have h0 : Elliptic.dirichletForm D e q = 0 := horth (uh - I)
  have h0' : Elliptic.dirichletForm D q e = 0 := by
    rw [Elliptic.dirichletForm_isHermitian D q e, h0, map_zero]
  have he : u - I.val.val = e + q := by
    change u - I.val.val = (u - uh.val.val) + (uh.val.val - I.val.val)
    abel
  have hp : gradNorm (u - I.val.val) ^ 2 = gradNorm e ^ 2 + gradNorm q ^ 2 := by
    simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
    rw [he]
    simp only [map_add, add_apply, h0, h0', add_zero, zero_add]
    rfl
  have hbest : gradNorm e ≤ gradNorm (u - I.val.val) := by
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (gradNorm_nonneg _)
    rw [hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hrep : fn (u - I.val.val) =ᵐ[volume.restrict (D : Set V)]
      v - poissonBrickQ1GlobalInterpolate n h v :=
    (fn_sub _ _).trans (hu.sub (poissonBrickQ1GlobalInterpolant_ae_eq n hh v))
  apply hbest.trans
  rw [← sobolevSeminorm_one_eq_gradNorm, sobolevSeminorm_congr_ae hrep]
  exact hI n h hh v hv hcont hz

end
end ElmanSilvesterWathen.Chapter02
