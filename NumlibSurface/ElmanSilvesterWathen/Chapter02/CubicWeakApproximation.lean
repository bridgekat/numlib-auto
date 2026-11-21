/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicGalerkinApproximation

/-! # The homogeneous weak Poisson problem on the cubic mesh -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace SobolevMultiIndex

noncomputable section

local notation "V" => FlowSpace 3
local notation "B" => (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))
local notation "P" => ((4 : ℝ≥0) : ℝ≥0∞)

local instance : Fact (1 ≤ P) := ⟨by norm_num⟩

private theorem continuous_zeroBoundary_of_firstOrderLift {D : Opens V}
    (hD : interior (closure (D : Set V)) = D)
    (u : SobolevEuclideanZero 3 1 2 D) (w : SobolevEuclidean 3 1 P D)
    (hw : fn w =ᵐ[volume.restrict (D : Set V)] fn u.val) :
    ∃ v : V → ℝ, Continuous v ∧ fn u.val =ᵐ[volume.restrict (D : Set V)] v ∧
      EqOn v 0 (frontier (D : Set V)) := by
  let μ := volume.restrict (D : Set V)
  let g := (D : Set V).indicator (fn u.val)
  have hmem : MemLp g P (volume : Measure V) :=
    (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).2
      ((SobolevMultiIndex.memLp w).ae_eq hw)
  have hd (i : Fin 3) :
      (weakDeriv u.val (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ]
        weakDeriv w (MultiIndexLE.single i) := by
    have hu := hasWeakIteratedLineDerivOn u.val (MultiIndexLE.single i)
    have hw' := (hasWeakIteratedLineDerivOn w (MultiIndexLE.single i)).congr_ae hw
      (Filter.EventuallyEq.refl _ _)
    exact (ae_restrict_iff' D.isOpen.measurableSet).2 (hu.ae_eq hw')
  have hS : MemSobolevMultiIndex B g 1 P ⊤ volume := by
    refine ⟨by simpa only [Measure.restrict_coe_top] using hmem, fun β hβ => ?_⟩
    rcases MultiIndexLE.eq_zero_or_exists_eq_single ⟨β, hβ⟩ with h0 | ⟨i, hi⟩
    · obtain rfl : β = 0 := congrArg Subtype.val h0
      exact ⟨_, HasWeakIteratedLineDerivOn.of_length_eq_zero (by simp) _
        ((hmem.locallyIntegrable (by norm_num)).locallyIntegrableOn _),
        by simpa only [Measure.restrict_coe_top] using hmem⟩
    · obtain rfl : β = Pi.single i 1 := congrArg Subtype.val hi
      refine ⟨_, (SobolevMultiIndexZero.hasWeakIteratedLineDerivOn_indicator u.property i).of_perm
        (multiIndexTuple_single_perm (B : Fin 3 → V) i).symm, ?_⟩
      rw [Measure.restrict_coe_top]
      exact (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).2
        ((Lp.memLp (weakDeriv w (MultiIndexLE.single i))).ae_eq (hd i).symm)
  obtain ⟨U, hU⟩ := hS.exists_sobolevMultiIndex
  rw [Measure.restrict_coe_top] at hU
  have hp : (3 : ℝ≥0) < 4 := by norm_num
  let v := SobolevEuclidean.contRep hp U
  have he : g =ᵐ[volume] v := hU.symm.trans (SobolevEuclidean.fn_ae_eq_contRep hp U)
  have hv : Continuous v := v.continuous
  refine ⟨v, hv, ?_, ?_⟩
  · exact (indicator_ae_eq_restrict D.isOpen.measurableSet.nullMeasurableSet).symm.trans
      (ae_restrict_of_ae he)
  · let E := (closure (D : Set V))ᶜ
    have hE : IsOpen E := isClosed_closure.isOpen_compl
    have hE0 : v =ᵐ[volume.restrict E] (0 : V → ℝ) := by
      have hg : (v : V → ℝ) =ᵐ[volume.restrict E] g := ae_restrict_of_ae he.symm
      refine hg.trans ?_
      refine (ae_restrict_iff' hE.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
      exact indicator_of_notMem (fun hd => hx (subset_closure hd)) _
    have hv0 := hv.continuousOn.eqOn_closure_of_ae_eq hE continuousOn_const hE0
    apply hv0.mono
    rw [show E = (closure (D : Set V))ᶜ from rfl, closure_compl, hD]
    exact fun x hx hxD => hx.2 (D.isOpen.interior_eq.symm ▸ hxD)

private theorem poissonBrickDomain_regularOpen (n : ℕ) {h : ℝ} (hh : 0 < h) :
    interior (closure (poissonUniformBrickDomain n h : Set V)) =
      (poissonUniformBrickDomain n h : Set V) := by
  let a : Fin 3 → ℝ := fun _ => 0
  let b : Fin 3 → ℝ := fun _ => ((n : ℝ) + 1) * h
  change interior (closure (axisBox a b : Set V)) = (axisBox a b : Set V)
  have hpos (i : Fin 3) : a i < b i := by dsimp [a, b]; positivity
  refine ((convex_axisBox a b).interior_closure_eq_interior_of_nonempty_interior ?_).trans
    (axisBox a b).isOpen.interior_eq
  rw [(axisBox a b).isOpen.interior_eq]
  exact ⟨WithLp.toLp 2 (fun i => (a i + b i) / 2), mem_axisBox.2 (fun i => by
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
    constructor <;> linarith only [hpos i])⟩

/-- Every cubic-grid $H^2$ function in the homogeneous energy space has a
continuous representative that vanishes on the full physical boundary. -/
theorem poissonBrickH2_continuous_zeroBoundary (n : ℕ) {h : ℝ} (hh : 0 < h)
    (u : SobolevEuclidean 3 2 2 (poissonUniformBrickDomain n h))
    (hu : poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 (poissonUniformBrickDomain n h)) :
    ∃ v : V → ℝ, Continuous v ∧
      fn u =ᵐ[volume.restrict (poissonUniformBrickDomain n h : Set V)] v ∧
      EqOn v 0 (frontier (poissonUniformBrickDomain n h : Set V)) := by
  let D := poissonUniformBrickDomain n h
  let u₀ : SobolevEuclideanZero 3 1 2 D := ⟨poissonH2InEnergy u, hu⟩
  have hExt : IsSobolevExtensionDomainAll 3 D :=
    isSobolevExtensionDomainAll_axisBox (fun _ => 0) (fun _ => ((n : ℝ) + 1) * h)
      (fun _ => by positivity)
  obtain ⟨K, hK, hB⟩ :=
    SobolevEuclidean.exists_forall_eLpNorm_fn_le_of_order_of_hasSobolevExtension 1
      (p := 2) (q := 4) hExt (Or.inl (by decide : 2 ≤ 3)) (by norm_num) (by norm_num)
  obtain ⟨w, hw, _⟩ :=
    SobolevEuclidean.exists_sobolevEuclidean_one_of_forall_eLpNorm_fn_restrict_le hK hB u
  exact continuous_zeroBoundary_of_firstOrderLift (poissonBrickDomain_regularOpen n hh) u₀ w hw

set_option maxHeartbeats 650000 in
-- The energy-space coercions and the tensor seminorm comparison elaborate together.
/-- Uniform first-order error for the cubic $Q_1$ Galerkin solution of
the homogeneous weak Poisson problem with an $H^2$ solution. -/
theorem poissonBrickQ1Galerkin_weak_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (hh : 0 < h),
      let D := poissonUniformBrickDomain n h
      ∀ (f : Lp ℝ 2 (volume.restrict (D : Set V))) (u : SobolevEuclidean 3 2 2 D)
        (uh : poissonBrickQ1NodalSpace n hh),
        poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 D →
        Elliptic.IsWeakSolution (Elliptic.dirichletForm D) (SobolevEuclideanZero 3 1 2 D)
          (poissonH2InEnergy u) f →
        (∀ z : poissonBrickQ1NodalSpace n hh,
          Elliptic.dirichletForm D uh.val.val z.val.val = Elliptic.load D f z.val.val) →
        gradNorm (poissonH2InEnergy u - uh.val.val) ≤ C * h * ‖u‖ := by
  obtain ⟨C, hC, hG⟩ := poissonBrickQ1Galerkin_gradient_bound
  let K : ℝ := ∑ m : Fin 2 → Fin 3, ‖basisCoordProd B m‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C * K, mul_nonneg hC hK, fun n h hh => ?_⟩
  intro D f u uh hu hw hh'
  obtain ⟨v, hv, hae, hz⟩ := poissonBrickH2_continuous_zeroBoundary n hh u hu
  have hO (z : poissonBrickQ1NodalSpace n hh) :
      Elliptic.dirichletForm D (poissonH2InEnergy u - uh.val.val) z.val.val = 0 := by
    have hexact : Elliptic.dirichletForm D (poissonH2InEnergy u) z.val.val =
        Elliptic.load D f z.val.val := hw z.val.val z.val.property
    rw [map_sub, sub_apply, hexact, hh' z, sub_self]
  have hM : MemSobolev v 2 2 D volume := (memSobolev_fn u).congr_ae hae
  have hgrad := hG n h hh v hM hv.continuousOn hz (poissonH2InEnergy u) hae uh hO
  have hsemi : (sobolevSeminorm v 2 2 D volume).toReal ≤ K * ‖u‖ := by
    rw [← sobolevSeminorm_congr_ae hae]
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (sobolevSeminorm_fn_le u (n := 2) le_rfl)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
      ENNReal.toReal_ofReal (norm_nonneg u), K] using hb
  exact hgrad.trans (by
    calc C * h * (sobolevSeminorm v 2 2 D volume).toReal ≤ C * h * (K * ‖u‖) :=
          mul_le_mul_of_nonneg_left hsemi (mul_nonneg hC hh.le)
      _ = C * K * h * ‖u‖ := by ring)

end
end ElmanSilvesterWathen.Chapter02
