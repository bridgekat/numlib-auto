/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramAssembledSideBalance

/-!
# Local efficiency from the assembled parallelogram weak formulation

The physical local correction uses the actual volume residual and the
averaged stress moments computed on each side. The boundary datum in
the local solve represents these exact arclength moments by the four
midpoint traces. With the center, midpoint and divergence identities
derived from the global equations, the affine patch estimate applies.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" e "]" => poissonParallelogramSideMeasure M e
local notation "m[" e "]" => poissonParallelogramSideMidpoint M e

private def midpointTrace (i : I) {B : BoundaryData K[i]} (t : B.TraceFamily) (a : Fin 4) :
    Lp ℝ 2 B.σ :=
  t.traceL 2 p₂ (poissonParallelogramBubbleH1 (M.strictConvex i) (some a))

private theorem midpointTrace_ae (i : I) {B : BoundaryData K[i]} (t : B.TraceFamily) (a : Fin 4) :
    (midpointTrace M i t a : V → ℝ) =ᵐ[B.σ]
      poissonParallelogramBubble (M.strictConvex i) (some a) := by
  have hcont : ContinuousOn (poissonParallelogramBubble (M.strictConvex i) (some a))
      (closure (K[i] : Set V)) :=
    (poissonParallelogramBubble_contDiff (M.strictConvex i) (some a)
      (m := 0)).continuous.continuousOn
  exact t.traceL_ae_eq 2 p₂ _ _ (fn_poissonParallelogramBubbleH1 (M.strictConvex i) (some a)) hcont

private theorem side_le_boundary (i : I) {B : BoundaryData K[i]}
    (hs : B.σ = ∑ c : Fin 4, λ[(i, c)]) (a : Fin 4) :
    λ[(i, a)] ≤ B.σ := hs.symm ▸
      Finset.single_le_sum (f := fun c => λ[(i, c)]) (fun _ _ => bot_le) (Finset.mem_univ a)

private theorem midpointTrace_nonzero (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hs : B.σ = ∑ c : Fin 4, λ[(i, c)]) (a : Fin 4) :
    midpointTrace M i t a ≠ 0 := by
  intro hzero
  have htrace := midpointTrace_ae M i t a
  rw [hzero] at htrace
  have hz := (htrace.symm.trans (Lp.coeFn_zero ℝ 2 B.σ)).filter_mono
    (ae_mono (side_le_boundary M i hs a))
  have he := integral_eq_zero_of_ae hz
  have hm := poissonParallelogramBubble_sideMoment_of_affine (M.strictConvex i) hp a
    (fun _ => 1) 1 0 continuousOn_const (fun _ => by ring)
  simp only [one_mul] at hm
  have hne := poissonParallelogramSide_vertices_ne M i hp a
  have hpos : 0 < ‖M.vertex i (a + 1) - M.vertex i a‖ * (2 / 3 * 1) :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  exact hpos.ne' (hm.symm.trans he)

set_option maxHeartbeats 1400000 in
-- The pairing uses an arclength restriction of the physical boundary trace.
/-- The physical $L^2$ boundary datum representing prescribed
midpoint moments of a cell traction. Each coefficient is normalized
by the exact boundary mass of the corresponding midpoint trace. -/
def stokesParallelogramStressFromMoments (i : I) {B : BoundaryData K[i]} (t : B.TraceFamily)
    (m : Fin 4 → ℝ) : Lp ℝ 2 B.σ :=
  ∑ a : Fin 4, (m a / ‖midpointTrace M i t a‖ ^ 2) • midpointTrace M i t a

set_option maxHeartbeats 4100000 in
-- Evaluating the synthesized datum uses the exact side moment on each dependent measure.
/-- The reconstructed boundary datum has exactly the prescribed
midpoint moment on each physical side. -/
theorem stokesParallelogramStressFromMoments_spec (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hs : B.σ = ∑ c : Fin 4, λ[(i, c)]) (m : Fin 4 → ℝ) (a : Fin 4) :
    stokesParallelogramMidpointMoment (M.strictConvex i) a
      (stokesParallelogramStressFromMoments M i t m) = m a := by
  let τ := midpointTrace M i t
  have horth (c : Fin 4) (hc : c ≠ a) : ⟪τ c, τ a⟫_ℝ = 0 := by
    change ⟪τ c, t.traceL 2 p₂ (poissonParallelogramBubbleH1 (M.strictConvex i) (some a))⟫_ℝ = _
    rw [stokesParallelogram_midpoint_trace_pairing M i hp t hs _ a _
      (fn_poissonParallelogramBubbleH1 (M.strictConvex i) (some a))]
    unfold stokesParallelogramMidpointMoment
    have ht := (midpointTrace_ae M i t c).filter_mono (ae_mono (side_le_boundary M i hs a))
    calc
      _ = ∫ x, poissonParallelogramBubble (M.strictConvex i) (some c) x *
          poissonParallelogramBubble (M.strictConvex i) (some a) x ∂λ[(i, a)] :=
        integral_congr_ae (ht.mul EventuallyEq.rfl)
      _ = _ := by
        simp_rw [mul_comm (poissonParallelogramBubble (M.strictConvex i) (some c) _)]
        exact poissonParallelogramBubble_sideMoment_eq_zero (M.strictConvex i) hp a (some c)
          (fun h => hc (Option.some.inj h)) _
  rw [← stokesParallelogram_midpoint_trace_pairing M i hp t hs _ a _
    (fn_poissonParallelogramBubbleH1 (M.strictConvex i) (some a))]
  change ⟪∑ c : Fin 4, (m c / ‖τ c‖ ^ 2) • τ c, τ a⟫_ℝ = _
  rw [sum_inner, Finset.sum_eq_single a]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (midpointTrace_nonzero M i hp t hs a))
  · intro c _ hc
    rw [real_inner_smul_left, horth c hc, mul_zero]
  · simp


set_option maxHeartbeats 3100000 in
-- The generator equations are evaluated in a coercive physical bubble space.
/-- The physical local solve depends on boundary data only through the
active midpoint moments. Replacing the traction by its midpoint moment
representative therefore preserves the actual solved correction. -/
theorem stokesParallelogramMomentumCorrection_eq_of_midpointMoments
    (i : I) (A : Finset (Fin 4))
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {B : BoundaryData K[i]} (t : B.TraceFamily)
    (hσ : B.σ = ∑ a : Fin 4, λ[(i, a)])
    (r : StokesPressure K[i]) (s₀ s₁ : Lp ℝ 2 B.σ)
    (h : ∀ a ∈ A, stokesParallelogramMidpointMoment (M.strictConvex i) a s₀ =
      stokesParallelogramMidpointMoment (M.strictConvex i) a s₁) :
    stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₀ =
      stokesParallelogramMomentumCorrection (M.strictConvex i) A hp t r s₁ := by
  let hv := M.strictConvex i
  let u := stokesParallelogramMomentumCorrection hv A hp t r s₀
  let v := stokesParallelogramMomentumCorrection hv A hp t r s₁
  let z := u - v
  change u = v
  apply sub_eq_zero.mp
  change z = 0
  have hrow (a : Option ↥A) : Elliptic.dirichletForm K[i] (z : H[K[i]])
      (poissonParallelogramBubbleH1 hv (a.map Subtype.val)) = 0 := by
    change Elliptic.dirichletForm K[i] ((u : H[K[i]]) - (v : H[K[i]])) _ = 0
    rw [map_sub, sub_apply, stokesParallelogramMomentumCorrection_generator_row hv A hp t hσ,
      stokesParallelogramMomentumCorrection_generator_row hv A hp t hσ]
    cases a with
    | none => simp only [Option.elim, sub_zero, sub_self]
    | some a =>
      simp only [Option.elim, h a a.property, sub_self]
  let E := poissonParallelogramBubbleCoordinates hv A hp
  let c := E.symm z
  have hz : poissonParallelogramBubbleExpansion hv A c = (z : H[K[i]]) :=
    congrArg Subtype.val (E.apply_symm_apply z)
  have hz₀ : Elliptic.dirichletForm K[i] (z : H[K[i]]) (z : H[K[i]]) = 0 := calc
    _ = Elliptic.dirichletForm K[i] (z : H[K[i]]) (poissonParallelogramBubbleExpansion hv A c) := by
      rw [hz]
    _ = _ := by
      rw [poissonParallelogramBubbleExpansion_apply, map_sum]
      exact Finset.sum_eq_zero fun a _ => by rw [map_smul, hrow, smul_zero]
  obtain ⟨γ, hγ, hcoer⟩ := poissonParallelogramBubbleSpace_coercive hv A hp
  have hγz : γ * ‖z‖ ^ 2 ≤ Elliptic.dirichletForm K[i] (z : H[K[i]]) (z : H[K[i]]) := hcoer z
  rw [hz₀] at hγz
  by_contra! hne
  exact (not_lt_of_ge hγz) (mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hne)))

variable [Finite I]

/-- The cell and all of its whole-side neighbors. -/
def poissonParallelogramEdgePatch (i : I) : Finset I := by
  classical
  exact insert i (Finset.univ.biUnion fun a : Fin 4 => poissonParallelogramMidpointCells M (i, a))

/-- The active sides omit the sides carrying essential velocity data. -/
def poissonParallelogramActiveSides (D : M.EssentialBoundarySides) (i : I) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun a => ∀ g ∈ D.sides, m[g] ≠ m[(i, a)]

omit [Finite I] in
/-- Active sides have a midpoint different from every essential side midpoint. -/
theorem mem_poissonParallelogramActiveSides (D : M.EssentialBoundarySides) (i : I) (a : Fin 4) :
    a ∈ poissonParallelogramActiveSides M D i ↔ ∀ g ∈ D.sides, m[g] ≠ m[(i, a)] := by
  classical
  simp only [poissonParallelogramActiveSides, Finset.mem_filter, Finset.mem_univ, true_and]


/-- The averaged physical stress moment associated with a side.
On an interior side the outward cell tractions are summed and divided
by the incidence count. The exterior contribution subtracts the
prescribed traction in the same arclength moment. -/
def stokesParallelogramAssembledStressMoment
    {B : BoundaryData Ω} (Ext : Finset (I × Fin 4)) (n : Fin 2 → Lp ℝ 2 B.σ)
    {BT : ∀ i : I, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (wT : ∀ i : I, Fin 2 → H₂[K[i]]) (pT : ∀ i : I, H[K[i]])
    (e : I × Fin 4) (k : Fin 2) : ℝ := by
  classical
  let J := poissonParallelogramMidpointCells M e
  let a := poissonParallelogramMidpointSide M e
  exact ((∑ j ∈ J, stokesParallelogramMidpointMoment (M.strictConvex j) (a j)
    (stokesOutwardTraction (t j) 1 (wT j) (pT j) k)) -
    ∑ g ∈ Ext, if m[g] = m[e] then
      stokesParallelogramMidpointMoment (M.strictConvex g.1) g.2 (n k) else 0) / (J.card : ℝ)

set_option maxHeartbeats 6500000 in
-- The assembled field, local corrections, and boundary witnesses have dependent physical carriers.
/-- Local efficiency of the force-aware physical indicator on the
assembled parallelogram mesh. The hypotheses are the global mixed
momentum balance and incompressibility, the physical trace measures,
and compatible broken velocity and pressure realizations. -/
theorem theorem_3_18_localEfficiency_assembled_parallelogram (β : ℝ) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I)
      (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3),
      (∀ j, ‖((parallelogramLinearPart (M.strictConvex j)).symm : V →L[ℝ] V)‖ *
        ‖(parallelogramLinearPart (M.strictConvex j) : V →L[ℝ] V)‖ ≤ β) →
      ∀ {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
        (Ext : Finset (I × Fin 4)),
      B.σ = (∑ g ∈ Ext, poissonParallelogramSideMeasure M g) →
      ∀ (f : Fin 2 → StokesPressure Ω) (n : Fin 2 → Lp ℝ 2 B.σ)
        (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        {BT : ∀ i : I, BoundaryData (quadrilateralOpenCell (M.vertex i))}
        (t : ∀ i, (BT i).TraceFamily),
      (∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a)) →
      ∀ (wT : ∀ i : I, Fin 2 → H₂[quadrilateralOpenCell (M.vertex i)])
        (pT : ∀ i : I, H[quadrilateralOpenCell (M.vertex i)]),
      (∀ i, stokesParallelogramRestrictVelocity M i w =
        stokesVelocityOfH2 (quadrilateralOpenCell (M.vertex i)) (wT i)) →
      (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0) →
      (∀ v : (stokesBoundaryTrace Ω tg D.carrier).ker,
        stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
          ∑ k, (Elliptic.load Ω (f k) ((v : StokesVelocity Ω) k) +
            ⟪n k, tg.traceL 2 p₂ ((v : StokesVelocity Ω) k)⟫_ℝ)) →
      stokesDivergence Ω u = 0 → ∀ i : I,
      let K := fun j => quadrilateralOpenCell (M.vertex j)
      let A := poissonParallelogramActiveSides M D i
      let r := stokesParallelogramForcedMomentum M f wT pT
      let s := fun k => stokesParallelogramStressFromMoments M i (t i) (fun a =>
        stokesParallelogramAssembledStressMoment M Ext n t wT pT (i, a) k)
      let d := stokesParallelogramRestrictPressure M i (stokesDivergence Ω w)
      let e := fun j => stokesParallelogramRestrictVelocity M j u -
        stokesParallelogramRestrictVelocity M j w
      let q := fun j => stokesParallelogramRestrictPressure M j p -
        stokesParallelogramRestrictPressure M j ph
      let h := fun j => max ‖M.vertex j 1 - M.vertex j 0‖ ‖M.vertex j 3 - M.vertex j 0‖
      Real.sqrt ((∑ k : Fin 2, gradNorm
        (stokesParallelogramMomentumCorrection (M.strictConvex i) A (hpar i) (t i)
          (r k i) (s k) : H[K i]) ^ 2) + ‖d‖ ^ 2) ≤ C * ∑ k : Fin 2,
          ∑ j ∈ poissonParallelogramEdgePatch M i, (gradNorm (e j k) + ‖q j‖ +
            h j * ‖r k j - poissonParallelogramCenterProjection (M.strictConvex j) (r k j)‖) := by
  obtain ⟨C, hC, heff⟩ := theorem_3_18_localEfficiency_parallelogram_patch_of_rows β hβ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M hpar hβM B tg D Ext hσ f n u w p ph BT t hσT wT pT hw hp hMom hdiv i
  classical
  let _ := Fintype.ofFinite I
  let P := poissonParallelogramEdgePatch M i
  let A := poissonParallelogramActiveSides M D i
  let J (a : Fin 4) := poissonParallelogramMidpointCells M (i, a)
  let a₀ (a : Fin 4) := poissonParallelogramMidpointSide M (i, a)
  have hmem (a : Fin 4) : i ∈ J a :=
    (mem_poissonParallelogramMidpointCells M (i, a) i).mpr ⟨a, rfl⟩
  have hI (a : Fin 4) (_ha : a ∈ A) : (J a).Nonempty ∧ J a ⊆ P := by
    refine ⟨⟨i, hmem a⟩, fun j hj => ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hj⟩)
  have hi : i ∈ P := Finset.mem_insert_self _ _
  intro K _ r s d e q h
  refine heff M.strictConvex hpar i P hi (fun j _ => hβM j)
    A J a₀ hI (t i) (hσT i) s e q r d
    (stokesParallelogram_assembled_divergence_error M i u w hdiv) ?_ ?_
  · intro k j _
    exact stokesParallelogram_assembled_center_balance M tg D f n u w p ph
      t wT pT hw hp hMom hpar j k
  · intro k a ha
    have hactive : ∀ g ∈ D.sides, poissonParallelogramSideMidpoint M g ≠
        poissonParallelogramSideMidpoint M (i, a) :=
      (mem_poissonParallelogramActiveSides M D i a).mp ha
    have hrow := stokesParallelogram_assembled_midpoint_balance M hpar tg D Ext hσ
      f n u w p ph t hσT wT pT hw hp hMom (i, a) hactive k
    dsimp only at hrow
    rw [hrow]
    have hspec := stokesParallelogramStressFromMoments_spec M i (hpar i) (t i) (hσT i)
      (fun a => stokesParallelogramAssembledStressMoment M Ext n t wT pT (i, a) k) a
    change stokesParallelogramMidpointMoment (M.strictConvex i) a (s k) = _ at hspec
    rw [hspec]
    unfold stokesParallelogramAssembledStressMoment
    have hc : (0 : ℝ) < (J a).card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hmem a⟩)
    exact mul_div_cancel₀ _ hc.ne'

end

end ElmanSilvesterWathen.Chapter03
