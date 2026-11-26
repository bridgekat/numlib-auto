/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEquilibratedResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedLoads

/-! # Physical rectangular Neumann corrections and equilibrated traction -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

private theorem constant_one_exists (T : PoissonRectangle)
    (hT : Bornology.IsBounded (T.cell : Set V)) :
    ∃ c : H[T.cell], fn c =ᵐ[μ[T.cell]] fun _ => 1 :=
  (((contDiff_const : ContDiff ℝ 1 (fun _ : V => (1 : ℝ))).memSobolev_of_isBounded
    hT 2).memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

private theorem constant_grad_eq_zero {G : Opens V} (c : H[G])
    (hc : fn c =ᵐ[μ[G]] fun _ => 1) (j : Fin 2) :
    weakDeriv c (MultiIndexLE.single j) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
    G contDiffOn_const hc j).mono fun x hx => by simpa using hx

private theorem constant_dirichlet_right {G : Opens V} (c : H[G])
    (hc : fn c =ᵐ[μ[G]] fun _ => 1) (z : H[G]) :
    Elliptic.dirichletForm G z c = 0 := by
  rw [Elliptic.dirichletForm_apply_inner]
  simp only [constant_grad_eq_zero c hc, inner_zero_right, Finset.sum_const_zero]

private theorem h1_norm_sq {G : Opens V} (u : H[G]) :
    ‖u‖ ^ 2 = ‖weakDeriv u 0‖ ^ 2 + gradNorm u ^ 2 := by
  rw [SobolevMultiIndex.norm_eq_gradNorm (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

set_option maxHeartbeats 5000000 in
-- The Sobolev kernel, its inherited norm, and the projected tests have different coercions.
/-- The exact cell Neumann problem is solvable precisely when the local
residual vanishes on the constant test. The solution with zero volume mean
is unique and satisfies the equation against all physical $H^1$ tests. -/
theorem stokesRectangleNeumann_solvable_iff (T : PoissonRectangle)
    [IsFiniteMeasure μ[T.cell]] (ℓ : H[T.cell] →L[ℝ] ℝ) (c : H[T.cell])
    (hc : fn c =ᵐ[μ[T.cell]] fun _ => 1) :
    (∃! z : H[T.cell], (∫ x in (T.cell : Set V), fn z x) = 0 ∧
      ∀ v : H[T.cell], Elliptic.dirichletForm T.cell z v = ℓ v) ↔ ℓ c = 0 := by
  constructor
  · rintro ⟨z, ⟨_, hz⟩, _⟩
    rw [← hz c, constant_dirichlet_right c hc]
  · intro hℓ
    let a := Elliptic.dirichletForm T.cell
    let one := stokesConstantPressure T.cell
    let m := Elliptic.load T.cell one
    let K := m.ker
    have hmean (v : H[T.cell]) : m v = ∫ x in (T.cell : Set V), fn v x := by
      rw [Elliptic.load_apply_inner, stokesConstantPressure_inner]
      rfl
    let : CompleteSpace K := m.isClosed_ker.completeSpace_coe
    obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
    let L := (C * T.size) ^ 2 + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have hcoer : (a.restrict K).IsCoerciveWith L⁻¹ := by
      intro z
      change L⁻¹ * ‖(z : H[T.cell])‖ ^ 2 ≤ a z z
      rw [h1_norm_sq, Elliptic.dirichletForm_self_eq_gradNorm_sq]
      apply (inv_mul_le_iff₀ hL).2
      have hz : (∫ x in (T.cell : Set V), fn (z : H[T.cell]) x) = 0 :=
        (hmean z).symm.trans z.property
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hP T z hz) 2
      rw [mul_pow] at hb
      dsimp only [L]
      linarith only [hb]
    obtain ⟨z, hz, huniq⟩ :=
      IsGalerkinSolution.existsUnique_of_restrict (ℓ := ℓ) (inv_pos.mpr hL) hcoer
    have hzero (v : H[T.cell]) : m (v - (m v / m c) • c) = 0 := by
      have hc' : weakDeriv c 0 = one :=
        Lp.ext (hc.trans (memLp_const (1 : ℝ)).coeFn_toLp.symm)
      rw [map_sub, map_smul, smul_eq_mul]
      by_cases h0 : m c = 0
      · have hone : one = 0 := inner_self_eq_zero.mp (by
          simpa only [m, Elliptic.load_apply_inner, hc'] using h0)
        simp [m, hone, Elliptic.load_apply_inner]
      · rw [div_mul_cancel₀ _ h0, sub_self]
    refine ⟨z, ⟨(hmean z).symm.trans hz.1, ?_⟩, ?_⟩
    · intro v
      have hv := hz.2 (v - (m v / m c) • c) (hzero v)
      change a z (v - (m v / m c) • c) = ℓ (v - (m v / m c) • c) at hv
      rw [map_sub, map_smul, constant_dirichlet_right c hc z, smul_zero, sub_zero,
        map_sub, map_smul, hℓ, smul_zero, sub_zero] at hv
      exact hv
    · intro z' hz'
      exact huniq z' ⟨(hmean z').trans hz'.1, fun v _ => hz'.2 v⟩

section Fitted

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "T[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e
local notation "γ[" e "]" => poissonRectangleSideTraceL M R e

/-- The physical rectangular volume partition, with interfaces of volume zero. -/
abbrev stokesRectangleStressPartition : StokesElementPartition Ω I :=
  ⟨fun i => T[i], M.cell_le, M.ae_union, M.pairwise_disjoint.aedisjoint⟩

private abbrev restrictForce (f : Fin 2 → StokesPressure Ω) (i : I) (k : Fin 2) :=
  stokesRectangleRestrictPressure M i (f k)

/-- The total scalar body force plus the four outward side resultants of one cell. -/
def stokesRectangleCellResultant (f : Fin 2 → StokesPressure Ω)
    (g : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) (i : I) (k : Fin 2) : ℝ :=
  (∫ x in (T[i] : Set V), stokesRectangleRestrictPressure M i (f k) x) +
    ∑ a : Fin 4, ∫ x, g (i, a) k x ∂λ[(i, a)]

/-- Exact compatibility for the purely Neumann scalar correction on each cell
and for each velocity component. The signs are outward for that cell. -/
def stokesRectangleCellForceBalance (f : Fin 2 → StokesPressure Ω)
    (g : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) : Prop :=
  ∀ i k, stokesRectangleCellResultant M f g i k = 0

/-- The physical weak load of one row, with outward tractions on all four sides. -/
def stokesRectangleCellMomentumLoad (f : Fin 2 → StokesPressure Ω)
    (g : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) (i : I) (k : Fin 2) :
    H[T[i]] →L[ℝ] ℝ :=
  Elliptic.load T[i] (restrictForce M f i k) +
    ∑ a : Fin 4, (innerSL ℝ (g (i, a) k)).comp (poissonRectangleCellSideTraceL M R (i, a))

omit [Fintype I] in
/-- Testing the weak cell momentum load with one gives the physical cell resultant. -/
theorem stokesRectangleCellMomentumLoad_apply_one (f : Fin 2 → StokesPressure Ω)
    (g : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) (i : I) (k : Fin 2)
    (c : H[T[i]]) (hc : fn c =ᵐ[μ[T[i]]] fun _ => 1) :
    stokesRectangleCellMomentumLoad M R f g i k c = stokesRectangleCellResultant M f g i k := by
  rw [stokesRectangleCellMomentumLoad, stokesRectangleCellResultant, add_apply,
    Elliptic.load_apply, sum_apply]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hc] with x hx
    rw [hx, mul_one]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change ⟪g (i, a) k, poissonRectangleCellSideTraceL M R (i, a) c⟫_ℝ = _
    rw [L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [poissonRectangleCellSideTraceL_ae_eq_of_representative M R (i, a)
      c continuous_const hc] with x hx
    rw [hx, mul_one]

omit [Fintype I] in
private theorem partner_measure (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    λ[poissonRectanglePartner M R e he] = λ[e] := by
  let e' := poissonRectanglePartner M R e he
  change edgeMeasure (poissonRectangleSideEndpoints M e').1 (poissonRectangleSideEndpoints M e').2
    = edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
  rw [(poissonRectanglePartner_endpoints M R e he).1]

private def naturalSidePair (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (k : Fin 2) (v : H[Ω]) (e : I × Fin 4) : ℝ := by
  classical
  exact if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then
    ⟪n e k, γ[e] v⟫_ℝ else 0

set_option maxHeartbeats 3500000 in
-- The paired arclength traces are represented in two incidence-indexed spaces.
private theorem sideLoads_eq_natural (hI : M.triangulation.InteriorEdgesSubset)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (g n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (hg : ∀ e (he : ¬ poissonRectangleIsBoundarySide M R e) k,
      (g (poissonRectanglePartner M R e he) k : V → ℝ) =ᵐ[λ[e]] fun x => -g e k x)
    (hn : ∀ e, poissonRectangleIsBoundarySide M R e → e ∉ D → ∀ k, g e k = n e k)
    (k : Fin 2) (v : H[Ω])
    (hv : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) v = 0) :
    (∑ e : I × Fin 4, ⟪g e k, γ[e] v⟫_ℝ) =
      ∑ e : I × Fin 4, naturalSidePair M R D n k v e := by
  classical
  let s (e : I × Fin 4) := ⟪g e k, γ[e] v⟫_ℝ
  let p (e : I × Fin 4) := if he : ¬ poissonRectangleIsBoundarySide M R e then
    poissonRectanglePartner M R e he else e
  have hp : Function.Involutive p := by
    intro e
    by_cases he : ¬ poissonRectangleIsBoundarySide M R e
    · have hp' := poissonRectanglePartner_not_boundary M R e he
      simpa only [p, dite_eq_left he, dite_eq_left hp'] using
        poissonRectanglePartner_partner M R e he
    · have hp₀ : p e = e := dite_eq_right he
      rw [hp₀, hp₀]
  let t (e : I × Fin 4) := if poissonRectangleIsBoundarySide M R e then 0 else s e
  have ht (e : I × Fin 4) : t (p e) = -t e := by
    by_cases he : poissonRectangleIsBoundarySide M R e
    · simp [t, p, he]
    · have he' := poissonRectanglePartner_not_boundary M R e he
      simp only [p, dite_eq_left he, t, ite_eq_right he, ite_eq_right he']
      dsimp only [s]
      rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul, ← integral_neg]
      let e' := poissonRectanglePartner M R e he
      let G : V → ℝ := g e' k
      let W : V → ℝ := γ[e'] v
      change (∫ x, G x * W x ∂λ[e']) = ∫ x, -(g e k x * (γ[e] v) x) ∂λ[e]
      rw [partner_measure M R e he]
      apply integral_congr_ae
      have h1 := poissonRectangleSideTraceL_ae_eq M R e v
      have h2 : W =ᵐ[λ[e']] poissonRectangleSideTrace M R e' v :=
        poissonRectangleSideTraceL_ae_eq M R e' v
      rw [partner_measure M R e he] at h2
      filter_upwards [hg e he k,
        h2.trans ((poissonRectangleSideTrace_partner_ae_eq M R hI e he v).symm.trans
          h1.symm)] with x hx hy
      change G x = -g e k x at hx
      rw [hx, hy, neg_mul]
  have hcancel : (∑ e, t e) = 0 := by
    have h := Equiv.sum_comp (hp.toPerm p) t
    change (∑ e, t (p e)) = ∑ e, t e at h
    simp_rw [ht, Finset.sum_neg_distrib] at h
    linarith only [h]
  have hpoint (e : I × Fin 4) :
      s e = t e + naturalSidePair M R D n k v e := by
    unfold naturalSidePair
    by_cases he : poissonRectangleIsBoundarySide M R e
    · by_cases hd : e ∈ D
      · have hz := (poissonRectangleSideTraceL_ae_eq M R e v).trans
          (poissonRectangleSideTrace_ae_eq_zero_of_boundaryTrace_eq_zero
            M R hI D v hv e hd (hD e hd))
        have hg0 : γ[e] v = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hz
        simp [s, t, he, hd, hg0]
      · simp [s, t, he, hd, hn e he hd k]
    · simp [t, he]
  change (∑ e, s e) = _
  simp_rw [hpoint, Finset.sum_add_distrib, hcancel, zero_add]

private theorem volumeLoads_eq_sum (f : StokesPressure Ω) (v : H[Ω]) :
    Elliptic.load Ω f v = ∑ i, Elliptic.load T[i]
      (stokesRectangleRestrictPressure M i f) (poissonRectangleRestrictH1 M i v) := by
  rw [Elliptic.load_apply]
  change (∫ x in (Ω : Set V), f x * weakDeriv v 0 x) = _
  rw [(stokesRectangleStressPartition M).integral_mul_eq_sum f (weakDeriv v 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.load_apply]
  exact integral_congr_ae
    ((Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f).symm.mul
      (fn_restrictL (M.cell_le i) v).symm)

private def cellStressLoad (S : StokesBrokenStress (stokesRectangleStressPartition M))
    (i : I) (k : Fin 2) : H[T[i]] →L[ℝ] ℝ :=
  ∑ j : Fin 2, (innerSL ℝ (S i k j)).comp
    (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T[i] volume (MultiIndexLE.single j))

omit [Fintype I] in
private theorem cellStressLoad_apply (S : StokesBrokenStress (stokesRectangleStressPartition M))
    (i : I) (k : Fin 2) (v : H[T[i]]) :
    cellStressLoad M S i k v = ∑ j : Fin 2, ⟪S i k j, weakDeriv v (MultiIndexLE.single j)⟫_ℝ := by
  rw [cellStressLoad, sum_apply]
  rfl

set_option maxHeartbeats 6000000 in
-- Assemble the dependent cell stress, cell test restrictions, and arclength loads.
/-- Equilibrated outward tractions and the exact cell resultants produce an
equilibrated physical stress on a fitted rectangular mesh. Each row is the
discrete stress plus the gradient of a zero-mean local Neumann correction. -/
theorem stokesRectangleEquilibratedStress_exists
    (hI : M.triangulation.InteriorEdgesSubset)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e) (f : Fin 2 → StokesPressure Ω)
    (g n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    (hg : ∀ e (he : ¬ poissonRectangleIsBoundarySide M R e) k,
      (g (poissonRectanglePartner M R e he) k : V → ℝ) =ᵐ[λ[e]] fun x => -g e k x)
    (hn : ∀ e, poissonRectangleIsBoundarySide M R e → e ∉ D → ∀ k, g e k = n e k)
    (hb : stokesRectangleCellForceBalance M f g)
    (w : StokesVelocity Ω) (ph : StokesPressure Ω) :
    ∃ z : ∀ i, Fin 2 → H[T[i]],
      (∀ i k, (∫ x in (T[i] : Set V), fn (z i k) x) = 0) ∧
      (∀ i k (v : H[T[i]]), (∑ j : Fin 2,
        ⟪stokesDiscreteBrokenStress (stokesRectangleStressPartition M) w ph i k j +
          weakDeriv (z i k) (MultiIndexLE.single j), weakDeriv v (MultiIndexLE.single j)⟫_ℝ) =
          stokesRectangleCellMomentumLoad M R f g i k v) ∧
      stokesEquilibratedStress (stokesRectangleStressPartition M)
        (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI) (M.essentialSides D)).ker
        (stokesRectangleMixedMomentumLoad R D f n)
        (fun i k j => stokesDiscreteBrokenStress (stokesRectangleStressPartition M) w ph i k j +
          weakDeriv (z i k) (MultiIndexLE.single j)) := by
  classical
  let S := stokesDiscreteBrokenStress (stokesRectangleStressPartition M) w ph
  have hlocal (i : I) (k : Fin 2) : ∃ z : H[T[i]],
      (∫ x in (T[i] : Set V), fn z x) = 0 ∧
      ∀ v : H[T[i]], Elliptic.dirichletForm T[i] z v =
        (stokesRectangleCellMomentumLoad M R f g i k - cellStressLoad M S i k) v := by
    have hT := M.triangulation.isBounded.subset (M.cell_le i)
    let : IsFiniteMeasure μ[T[i]] := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hT.measure_lt_top⟩
    obtain ⟨c, hc⟩ := constant_one_exists (M.cells i) hT
    apply ExistsUnique.exists
    apply (stokesRectangleNeumann_solvable_iff (M.cells i) _ c hc).2
    rw [sub_apply, stokesRectangleCellMomentumLoad_apply_one M R f g i k c hc, hb i k,
      cellStressLoad_apply]
    simp only [constant_grad_eq_zero c hc, inner_zero_right, Finset.sum_const_zero, sub_zero]
  choose z hz hcorr using hlocal
  have hcell (i : I) (k : Fin 2) (v : H[T[i]]) :
      (∑ j : Fin 2, ⟪S i k j + weakDeriv (z i k) (MultiIndexLE.single j),
        weakDeriv v (MultiIndexLE.single j)⟫_ℝ) =
      stokesRectangleCellMomentumLoad M R f g i k v := by
    simp_rw [inner_add_left, Finset.sum_add_distrib, ← Elliptic.dirichletForm_apply_inner,
      ← cellStressLoad_apply]
    rw [hcorr, sub_apply]
    ring
  refine ⟨z, hz, hcell, ?_⟩
  intro v
  let u (k : Fin 2) := (v : StokesVelocity Ω) k
  change (∑ i, ∑ k, ∑ j : Fin 2, ⟪S i k j + weakDeriv (z i k) (MultiIndexLE.single j),
    weakDeriv (poissonRectangleRestrictH1 M i (u k)) (MultiIndexLE.single j)⟫_ℝ) = _
  simp_rw [hcell]
  rw [Finset.sum_comm]
  unfold stokesRectangleMixedMomentumLoad
  simp only [sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    add_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ i, stokesRectangleCellMomentumLoad M R f g i k _) = _
  simp only [stokesRectangleCellMomentumLoad, add_apply, Finset.sum_add_distrib,
    sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← volumeLoads_eq_sum]
  congr 1
  have hside (e : I × Fin 4) := poissonRectangleSideTraceL_eq_cellSideTraceL M R e (u k)
  simp_rw [← hside]
  rw [← Fintype.sum_prod_type (fun e : I × Fin 4 => ⟪g e k, γ[e] (u k)⟫_ℝ)]
  have hv : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) (u k) = 0 :=
    congrArg (fun x : StokesBoundaryValues
      (M.triangulation.boundaryData.σ.restrict (M.essentialSides D)) => x k) v.property
  have heq := sideLoads_eq_natural M R D hI hD g n hg hn k (u k) hv
  refine heq.trans (Finset.sum_congr rfl fun e _ => ?_)
  unfold naturalSidePair
  split_ifs <;> rfl

end Fitted

end

end ElmanSilvesterWathen.Chapter03
