/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramAssembledBalances

/-!
# Shared-side midpoint balances for fitted parallelograms

Testing with the actual assembled midpoint shape gives the sum of the
outward physical stress moments on the incident cells, minus the
prescribed traction moment on the exterior. All stress moments use
physical arclength.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" e "]" => poissonParallelogramSideMeasure M e
local notation "m[" e "]" => poissonParallelogramSideMidpoint M e

omit [Fintype I] in
private theorem pairing_eq_side_sum {J : Type*} (S : Finset J) (ν : J → Measure V)
    {μ : Measure V} (hμ : μ = ∑ i ∈ S, ν i) (s t : Lp ℝ 2 μ) :
    ⟪s, t⟫_ℝ = ∑ i ∈ S, ∫ x, s x * t x ∂ν i := by
  have hν (i : J) (hi : i ∈ S) : ν i ≤ μ := by
    rw [hμ]
    exact Finset.single_le_sum (fun _ _ => bot_le) hi
  have hi (i : J) (hi : i ∈ S) : Integrable (fun x => s x * t x) (ν i) :=
    ((Lp.memLp s).mono_measure (hν i hi)).integrable_mul ((Lp.memLp t).mono_measure (hν i hi))
  rw [L2.inner_eq_integral_mul]
  exact (congrArg (fun m => ∫ x, s x * t x ∂m) hμ).trans (integral_finsetSum_measure hi)

omit [Fintype I] in
/-- A physical midpoint test pairs with the boundary load only on its own side. -/
theorem stokesParallelogram_midpoint_trace_pairing (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {BT : BoundaryData K[i]} (t : BT.TraceFamily)
    (hσ : BT.σ = ∑ a : Fin 4, λ[(i, a)]) (s : Lp ℝ 2 BT.σ)
    (a : Fin 4) (b : H[K[i]])
    (hb : fn b =ᵐ[μ[K[i]]] poissonParallelogramBubble (M.strictConvex i) (some a)) :
    ⟪s, t.traceL 2 p₂ b⟫_ℝ = stokesParallelogramMidpointMoment (M.strictConvex i) a s := by
  classical
  have hcont : ContinuousOn (poissonParallelogramBubble (M.strictConvex i) (some a))
      (closure (K[i] : Set V)) :=
    (poissonParallelogramBubble_contDiff (M.strictConvex i) (some a)
      (m := 0)).continuous.continuousOn
  have ht := t.traceL_ae_eq 2 p₂ b _ hb hcont
  rw [pairing_eq_side_sum Finset.univ (fun d => λ[(i, d)]) hσ]
  have heq (d : Fin 4) :
      (∫ x, s x * t.traceL 2 p₂ b x ∂λ[(i, d)]) =
        ∫ x, s x * poissonParallelogramBubble (M.strictConvex i) (some a) x ∂λ[(i, d)] := by
    have hd : λ[(i, d)] ≤ BT.σ := hσ.symm ▸
      Finset.single_le_sum (f := fun d => λ[(i, d)]) (fun _ _ => bot_le) (Finset.mem_univ d)
    exact integral_congr_ae (EventuallyEq.rfl.mul (ht.filter_mono (ae_mono hd)))
  simp_rw [heq]
  rw [Finset.sum_eq_single a]
  · rfl
  · intro d _ hd
    exact poissonParallelogramBubble_sideMoment_eq_zero (M.strictConvex i) hp d (some a)
      (fun h => hd (Option.some.inj h).symm) (s : V → ℝ)
  · simp

set_option maxHeartbeats 8500000 in
-- The global boundary load and the cell traction traces carry different physical measures.
omit [Fintype I] in
/-- The exact force-aware midpoint balance on a fitted whole side.
The test lies in the assembled global biquadratic space and is zero
on the selected essential sides. The global boundary measure is
the sum of the arclength measures of its exterior incidences. -/
theorem stokesParallelogram_assembled_midpoint_balance [Finite I]
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
    (Ext : Finset (I × Fin 4)) (hσ : B.σ = ∑ g ∈ Ext, λ[g])
    (f : Fin 2 → StokesPressure Ω) (n : Fin 2 → Lp ℝ 2 B.σ)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    {BT : ∀ i : I, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (wT : ∀ i : I, Fin 2 → H₂[K[i]]) (pT : ∀ i : I, H[K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i w = stokesVelocityOfH2 K[i] (wT i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hMom : ∀ v : (stokesBoundaryTrace Ω tg D.carrier).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
        ∑ k, (Elliptic.load Ω (f k) ((v : StokesVelocity Ω) k) +
          ⟪n k, tg.traceL 2 p₂ ((v : StokesVelocity Ω) k)⟫_ℝ))
    (e : I × Fin 4) (he : ∀ g ∈ D.sides, m[g] ≠ m[e]) (k : Fin 2) :
    let J := poissonParallelogramMidpointCells M e
    let a := poissonParallelogramMidpointSide M e
    let b := fun i => poissonParallelogramBubbleH1 (M.strictConvex i) (some (a i))
    let v := stokesParallelogramRestrictVelocity M
    let q := stokesParallelogramRestrictPressure M
    (∑ i ∈ J, (Elliptic.load K[i] (stokesParallelogramForcedMomentum M f wT pT k i) (b i) -
      stokesParallelogramMomentumErrorTest (v i u - v i w) (q i p - q i ph) k (b i))) =
      (∑ i ∈ J, stokesParallelogramMidpointMoment (M.strictConvex i) (a i)
        (stokesOutwardTraction (t i) 1 (wT i) (pT i) k)) -
      ∑ g ∈ Ext, if m[g] = m[e] then
        stokesParallelogramMidpointMoment (M.strictConvex g.1) g.2 (n k) else 0 := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨b, F, _, hF, hc, hin, hoff, hside⟩ := exists_poissonParallelogramMidpointTest M hpar e
  let J := poissonParallelogramMidpointCells M e
  let a := poissonParallelogramMidpointSide M e
  let z := stokesParallelogramRestrictH1 M
  let φ (i : I) := poissonParallelogramBubbleH1 (M.strictConvex i) (some (a i))
  let v := stokesParallelogramRestrictVelocity M
  let q := stokesParallelogramRestrictPressure M
  let s (i : I) := stokesOutwardTraction (t i) 1 (wT i) (pT i) k
  let r (i : I) := stokesParallelogramForcedMomentum M f wT pT k i
  let defect (i : I) (c : H[K[i]]) :=
    Elliptic.load K[i] (r i) c -
      stokesParallelogramMomentumErrorTest (v i u - v i w) (q i p - q i ph) k c
  have htrace := tg.traceL_ae_eq 2 p₂ b F hF hc
  have hDir : poissonBoundaryTrace tg D.carrier b = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hr : (tg.traceL 2 p₂ b : V → ℝ) =ᵐ[B.σ.restrict D.carrier] F :=
      ae_restrict_of_ae htrace
    refine (poissonBoundaryTrace_ae_eq tg D.carrier b).trans
      (hr.trans ((ae_restrict_mem D.measurableSet_carrier).mono fun x hx => ?_))
    obtain ⟨g, hg, hseg⟩ := mem_iUnion₂.mp hx
    exact hside g.1 g.2 (he g hg) hseg
  have hin' (i : I) (hi : i ∈ J) : z i b = φ i := by
    apply ext_of_fn_ae_eq
    exact (stokesParallelogram_fn_restrictTest_of_rep M b F hF i _ (hin i hi)).trans
      (fn_poissonParallelogramBubbleH1 (M.strictConvex i) (some (a i))).symm
  have hoff' (i : I) (hi : i ∉ J) : z i b = 0 := by
    apply ext_of_fn_ae_eq
    exact (stokesParallelogram_fn_restrictTest_of_rep M b F hF i 0 (hoff i hi)).trans fn_zero.symm
  have hvol : (∑ i, defect i (z i b)) = ∑ i ∈ J, defect i (φ i) := by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => ?_)]
    · exact Finset.sum_congr rfl fun i hi => congrArg (defect i) (hin' i hi)
    · rw [hoff' i hi]
      simp only [defect, stokesParallelogramMomentumErrorTest_zero, map_zero, sub_zero]
  have hcell : (∑ i, ⟪s i, (t i).traceL 2 p₂ (z i b)⟫_ℝ) =
      ∑ i ∈ J, stokesParallelogramMidpointMoment (M.strictConvex i) (a i) (s i) := by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => ?_)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      exact stokesParallelogram_midpoint_trace_pairing M i (hpar i)
        (t i) (hσT i) (s i) (a i) (z i b)
        (stokesParallelogram_fn_restrictTest_of_rep M b F hF i _ (hin i hi))
    · rw [hoff' i hi, map_zero, inner_zero_right]
  have hnat : ⟪n k, tg.traceL 2 p₂ b⟫_ℝ =
      ∑ g ∈ Ext, if m[g] = m[e] then
        stokesParallelogramMidpointMoment (M.strictConvex g.1) g.2 (n k) else 0 := by
    rw [pairing_eq_side_sum Ext (poissonParallelogramSideMeasure M) hσ]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hle : λ[g] ≤ B.σ := hσ.symm ▸
      Finset.single_le_sum (f := poissonParallelogramSideMeasure M) (fun _ _ => bot_le) hg
    have hFg := htrace.filter_mono (ae_mono hle)
    have hae := ae_mem_segment (M.vertex g.1 g.2) (M.vertex g.1 (g.2 + 1))
    by_cases hm : m[g] = m[e]
    · rw [ite_eq_left hm]
      have hj := (mem_poissonParallelogramMidpointCells M e g.1).mpr ⟨g.2, hm⟩
      have ha := poissonParallelogramMidpointSide_eq M hpar e g.1 g.2 hm
      refine integral_congr_ae (EventuallyEq.rfl.mul (hFg.trans (hae.mono fun x hx => ?_)))
      have hFx := hin g.1 hj (poissonParallelogramSide_subset_closure M g.1 g.2 hx)
      rwa [ha] at hFx
    · rw [ite_eq_right hm]
      refine integral_eq_zero_of_ae
        ((hFg.trans (hae.mono fun x hx => hside g.1 g.2 hm hx)).mono fun x hx => ?_)
      change n k x * tg.traceL 2 p₂ b x = 0
      rw [hx, Pi.zero_apply, mul_zero]
  have h := stokesParallelogram_assembled_test_balance M tg D f n u w p ph
    t wT pT hw hp hMom b k hDir
  change (∑ i, defect i (z i b)) = (∑ i, ⟪s i, (t i).traceL 2 p₂ (z i b)⟫_ℝ) -
    ⟪n k, tg.traceL 2 p₂ b⟫_ℝ at h
  rw [hvol, hcell, hnat] at h
  exact h

end

end ElmanSilvesterWathen.Chapter03
