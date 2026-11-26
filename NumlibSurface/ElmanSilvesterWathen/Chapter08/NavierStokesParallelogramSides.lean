/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Density
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesParallelogramResidual

/-! # Physical traction jumps on fitted parallelogram side incidences -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" e "]" => poissonParallelogramSideMeasure M e
local notation "m[" e "]" => poissonParallelogramSideMidpoint M e
local notation "S" => I × Fin 4
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- A fitted incidence pairing fixes exactly the exterior incidences.
Each nontrivial orbit pairs two incidences of the same physical side. -/
structure NavierStokesParallelogramSidePairing where
  exterior : Finset (I × Fin 4)
  partner : Equiv.Perm (I × Fin 4)
  involutive : Function.Involutive partner
  fixed_iff (e : I × Fin 4) : partner e = e ↔ e ∈ exterior
  exterior_iff (e : I × Fin 4) :
    e ∈ exterior ↔
      segment ℝ (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1)) ⊆ frontier (Ω : Set V)
  same_midpoint (e : I × Fin 4) :
    poissonParallelogramSideMidpoint M (partner e) = poissonParallelogramSideMidpoint M e

variable (F : NavierStokesParallelogramSidePairing M)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

private theorem partnerExterior (e : S) : F.partner e ∈ F.exterior ↔ e ∈ F.exterior := by
  simp only [← F.fixed_iff, F.involutive e, eq_comm]

variable {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)

/-- The incident cell Sobolev trace used in the physical arclength pairing. -/
abbrev navierStokesParallelogramSideTrace (e : S) (v : H[1,Ω]) : V → ℝ :=
  (t e.1).traceL 2 p₂ (stokesParallelogramRestrictH1 M e.1 v)

private abbrev traction (ν : ℝ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 2) (e : S) : V → ℝ :=
  navierStokesOutwardTraction (t e.1) ν (w e.1) (p e.1) k

/-- The oriented natural traction defect and the physical half-jump on each
interior incidence. Essential sides have zero residual. -/
def navierStokesParallelogramSideResidual (D : M.EssentialBoundarySides) (ν : ℝ)
    (n : Fin 2 → Lp ℝ 2 B.σ) (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (k : Fin 2) (e : S) (x : V) : ℝ := by
  classical
  exact if e ∈ F.exterior then
    if e ∈ D.sides then 0 else traction M t ν w p k e x - n k x
  else
    (traction M t ν w p k e x + traction M t ν w p k (F.partner e) x) / 2

/-- The prescribed traction paired against the global boundary trace.
On homogeneous essential tests only the natural part of the datum contributes. -/
def navierStokesParallelogramNaturalLoad (n : Fin 2 → Lp ℝ 2 B.σ) :
    U →L[ℝ] ℝ :=
  ∑ k : Fin 2, (innerSL ℝ (n k)).comp ((tg.traceL 2 p₂).comp
    (PiLp.proj 2 (fun _ : Fin 2 => H[1,Ω]) k))


/-- Extend the natural traction by zero to the full physical boundary. -/
def navierStokesParallelogramExtendTraction (Γ : Set V) (hΓ : MeasurableSet Γ)
    (s : StokesBoundaryValues (B.σ.restrict Γ)) (k : Fin 2) : Lp ℝ 2 B.σ :=
  ((memLp_indicator_iff_restrict hΓ.nullMeasurableSet).2 (Lp.memLp (s k))).toLp
    (Γ.indicator (s k : V → ℝ))

/-- Extending the traction preserves the precise weak load on every test. -/
theorem navierStokesParallelogramNaturalLoad_extend (Γ : Set V) (hΓ : MeasurableSet Γ)
    (s : StokesBoundaryValues (B.σ.restrict Γ)) :
    navierStokesParallelogramNaturalLoad tg (navierStokesParallelogramExtendTraction Γ hΓ s) =
      stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) s := by
  ext v
  change navierStokesParallelogramNaturalLoad tg
    (navierStokesParallelogramExtendTraction Γ hΓ s) v =
      ⟪s, stokesBoundaryTrace Ω tg Γ v⟫_ℝ
  simp only [navierStokesParallelogramNaturalLoad, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, stokesBoundaryTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  have h := (((memLp_indicator_iff_restrict hΓ.nullMeasurableSet).2 (Lp.memLp (s k))).coeFn_toLp)
  refine (integral_congr_ae (h.mul EventuallyEq.rfl)).trans ?_
  change (∫ x, Γ.indicator (s k : V → ℝ) x * tg.traceL 2 p₂ (v k) x ∂B.σ) = _
  simp_rw [← Set.indicator_mul_left]
  rw [integral_indicator hΓ]
  exact integral_congr_ae (EventuallyEq.rfl.mul (poissonBoundaryTrace_ae_eq tg Γ (v k)).symm)

private theorem side_le_cell (hσ : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (e : S) : λ[e] ≤ (BT e.1).σ := by
  rw [hσ]
  exact Finset.single_le_sum (f := fun a => λ[(e.1, a)]) (fun _ _ => bot_le)
    (Finset.mem_univ e.2)

private theorem side_le_global (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (e : S) (he : e ∈ F.exterior) : λ[e] ≤ B.σ := by
  rw [hσ]
  exact Finset.single_le_sum (fun _ _ => bot_le) he


include hpar in
/-- The physical side residual is square-integrable on its own arclength
measure, including the transferred trace of the partner on an interior side. -/
theorem navierStokesParallelogramSideResidual_memLp
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (D : M.EssentialBoundarySides) (ν : ℝ) (n : Fin 2 → Lp ℝ 2 B.σ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 2) (e : S) :
    MemLp (navierStokesParallelogramSideResidual M F t D ν n w p k e) 2 λ[e] := by
  classical
  let τ (e : S) := traction M t ν w p k e
  have hτ (e : S) : MemLp (τ e) 2 λ[e] :=
    (Lp.memLp (navierStokesOutwardTraction (t e.1) ν (w e.1) (p e.1) k)).mono_measure
      (side_le_cell M hσT e)
  unfold navierStokesParallelogramSideResidual
  by_cases he : e ∈ F.exterior
  · by_cases heD : e ∈ D.sides
    · simp only [he, heD, ite_true]
      exact MemLp.zero
    · simp only [he, heD, ite_true, ite_false]
      change MemLp (τ e - (n k : V → ℝ)) 2 λ[e]
      exact (hτ e).sub ((Lp.memLp (n k)).mono_measure (side_le_global M F hσ e he))
  · simp only [he, ite_false]
    have hm := poissonParallelogramSideMeasure_eq_of_midpoint_eq M hpar _ _ (F.same_midpoint e)
    have hc : MemLp (τ (F.partner e)) 2 λ[e] := hm ▸ hτ (F.partner e)
    convert ((hτ e).add hc).const_mul ((2 : ℝ)⁻¹) using 1
    funext x
    exact div_eq_inv_mul _ _

set_option maxHeartbeats 2800000 in
-- The two trace maps are compared in a common arclength L² space.
private theorem traces_match_of_smoothDensity
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {G₀ G₁ : Opens V} (h₀ : G₀ ≤ Ω) (h₁ : G₁ ≤ Ω)
    {B₀ : BoundaryData G₀} {B₁ : BoundaryData G₁}
    (T₀ : B₀.TraceFamily) (T₁ : B₁.TraceFamily)
    {σ : Measure V} (hσ₀ : σ ≤ B₀.σ) (hσ₁ : σ ≤ B₁.σ) (v : H[1,Ω]) :
    let b := (basisFun (Fin 2) ℝ).toBasis
    (T₀.traceL 2 p₂ (restrictL ℝ b 1 2 volume h₀ v) : V → ℝ) =ᵐ[σ]
      T₁.traceL 2 p₂ (restrictL ℝ b 1 2 volume h₁ v) := by
  let b := (basisFun (Fin 2) ℝ).toBasis
  let F₀ : H[1,Ω] →L[ℝ] Lp ℝ 2 σ :=
    (Lp.monoMeasureL hσ₀).comp ((T₀.traceL 2 p₂).comp (restrictL ℝ b 1 2 volume h₀))
  let F₁ : H[1,Ω] →L[ℝ] Lp ℝ 2 σ :=
    (Lp.monoMeasureL hσ₁).comp ((T₁.traceL 2 p₂).comp (restrictL ℝ b 1 2 volume h₁))
  obtain ⟨f, hf, _, z, hz, hlim⟩ := hd.exists_seq_contDiff_one v
  have he (j : ℕ) : F₀ (z j) = F₁ (z j) := by
    have ht {G : Opens V} (hG : G ≤ Ω) {C : BoundaryData G} (T : C.TraceFamily)
        (hσ : σ ≤ C.σ) :
        ((Lp.monoMeasureL hσ) (T.traceL 2 p₂ (restrictL ℝ b 1 2 volume hG (z j))) : V → ℝ)
          =ᵐ[σ] f j := by
      have hr := (fn_restrictL hG (z j)).trans
        ((hz j).filter_mono (ae_mono (Measure.restrict_mono hG le_rfl)))
      exact (Lp.coeFn_monoMeasureL hσ _).trans ((T.traceL_ae_eq 2 p₂ _ _
        hr (hf j).continuous.continuousOn).filter_mono (ae_mono hσ))
    exact Lp.ext ((ht h₀ T₀ hσ₀).trans (ht h₁ T₁ hσ₁).symm)
  have h : F₀ v = F₁ v := tendsto_nhds_unique_of_eventuallyEq
    (F₀.continuous.continuousAt.tendsto.comp hlim)
    (F₁.continuous.continuousAt.tendsto.comp hlim) (Eventually.of_forall he)
  refine (Lp.coeFn_monoMeasureL hσ₀ _).symm.trans ?_
  change (F₀ v : V → ℝ) =ᵐ[σ] _
  rw [h]
  exact Lp.coeFn_monoMeasureL hσ₁ _

private theorem sideTrace_global (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (e : S) (he : e ∈ F.exterior) (v : H[1,Ω]) :
    navierStokesParallelogramSideTrace M t e v =ᵐ[λ[e]] tg.traceL 2 p₂ v := by
  have h := traces_match_of_smoothDensity hd (M.cell_le e.1) (le_refl Ω) (t e.1) tg
    (side_le_cell M hσT e) (side_le_global M F hσ e he) v
  have hr : restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (le_refl Ω) v = v :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) v)
  dsimp only at h
  rwa [hr] at h

include hpar in
/-- The cell traces on both incidences agree almost everywhere on the physical side. -/
theorem navierStokesParallelogramSideTrace_partner (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (e : S) (v : H[1,Ω]) :
    navierStokesParallelogramSideTrace M t (F.partner e) v =ᵐ[λ[e]]
      navierStokesParallelogramSideTrace M t e v := by
  have h := poissonParallelogramSideMeasure_eq_of_midpoint_eq M hpar _ _ (F.same_midpoint e)
  exact traces_match_of_smoothDensity hd (M.cell_le (F.partner e).1) (M.cell_le e.1)
    (t (F.partner e).1) (t e.1) (h ▸ side_le_cell M hσT (F.partner e)) (side_le_cell M hσT e) v

/-- A homogeneous essential trace vanishes on each selected whole side. -/
theorem navierStokesParallelogramSideTrace_essential (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (D : M.EssentialBoundarySides) (e : S) (he : e ∈ F.exterior) (hD : e ∈ D.sides)
    (v : H[1,Ω]) (hv : poissonBoundaryTrace tg D.carrier v = 0) :
    navierStokesParallelogramSideTrace M t e v =ᵐ[λ[e]] fun _ => 0 := by
  have hμ : λ[e] ≤ B.σ.restrict D.carrier := by
    have hm : ∀ᵐ x ∂λ[e], x ∈ D.carrier :=
      (ae_mem_segment (M.vertex e.1 e.2) (M.vertex e.1 (e.2 + 1))).mono
        (fun _ hx => Set.mem_iUnion₂.mpr ⟨e, hD, hx⟩)
    calc
      λ[e] = (λ[e]).restrict D.carrier := (Measure.restrict_eq_self_of_ae_mem hm).symm
      _ ≤ B.σ.restrict D.carrier := Measure.restrict_mono le_rfl (side_le_global M F hσ e he)
  have hzero : (tg.traceL 2 p₂ v : V → ℝ) =ᵐ[B.σ.restrict D.carrier] (fun _ => 0) :=
    (poissonBoundaryTrace_ae_eq tg D.carrier v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  exact (sideTrace_global M F tg t hd hσ hσT e he v).trans
    (hzero.filter_mono (ae_mono hμ))

private theorem inner_eq_sum_sides {J : Type*} (A : Finset J) (σ : J → Measure V)
    {μ : Measure V} (hμ : μ = ∑ e ∈ A, σ e) (r v : Lp ℝ 2 μ) :
    ⟪r, v⟫_ℝ = ∑ e ∈ A, ∫ x, r x * v x ∂σ e := by
  have hi (e : J) (he : e ∈ A) : Integrable (fun x => r x * v x) (σ e) := by
    have h : σ e ≤ μ := hμ.symm ▸ Finset.single_le_sum (fun _ _ => bot_le) he
    exact ((Lp.memLp r).mono_measure h).integrable_mul ((Lp.memLp v).mono_measure h)
  rw [L2.inner_eq_integral_mul]
  exact (congrArg (fun m => ∫ x, r x * v x ∂m) hμ).trans (integral_finsetSum_measure hi)

variable [Fintype I]

set_option maxHeartbeats 6500000 in
-- The paired traces and stresses share an arclength measure with different physical carriers.
include hpar in
/-- The whole-side residual sum equals the oriented cell traction sum
minus the natural boundary load. The two terms on each interior side
are the two halves of its physical stress jump. -/
theorem navierStokesParallelogramSidePairing_eq
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (D : M.EssentialBoundarySides) (ν : ℝ) (n : Fin 2 → Lp ℝ 2 B.σ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (k : Fin 2) (v : H[1,Ω]) (hv : poissonBoundaryTrace tg D.carrier v = 0) :
    (∑ e : S, ∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k e x *
        navierStokesParallelogramSideTrace M t e v x ∂λ[e]) =
      (∑ i, ⟪navierStokesOutwardTraction (t i) ν (w i) (p i) k,
        (t i).traceL 2 p₂ (stokesParallelogramRestrictH1 M i v)⟫_ℝ) -
      ⟪n k, tg.traceL 2 p₂ v⟫_ℝ := by
  classical
  let τ (e : S) := traction M t ν w p k e
  let W (e : S) := navierStokesParallelogramSideTrace M t e v
  let q (e : S) := ∫ x, τ e x * W e x ∂λ[e]
  let s (e : S) := ∫ x, n k x * W e x ∂λ[e]
  let j (e : S) := if e ∈ F.exterior then 0 else q e
  let a (e : S) := (j e + j (F.partner e)) / 2
  let b (e : S) := if e ∈ F.exterior then q e else 0
  let c (e : S) := if e ∈ F.exterior then s e else 0
  have hτ (e : S) : MemLp (τ e) 2 λ[e] :=
    (Lp.memLp (navierStokesOutwardTraction (t e.1) ν (w e.1) (p e.1) k)).mono_measure
      (side_le_cell M hσT e)
  have hW (e : S) : MemLp (W e) 2 λ[e] :=
    (Lp.memLp ((t e.1).traceL 2 p₂ (stokesParallelogramRestrictH1 M e.1 v))).mono_measure
      (side_le_cell M hσT e)
  have heq (e : S) :
      (∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k e x *
        W e x ∂λ[e]) = a e + b e - c e := by
    by_cases he : e ∈ F.exterior
    · have hp : F.partner e ∈ F.exterior := (partnerExterior M F e).2 he
      by_cases heD : e ∈ D.sides
      · have hz : W e =ᵐ[λ[e]] fun _ => 0 :=
          navierStokesParallelogramSideTrace_essential M F tg t hd hσ hσT D e he heD v hv
        have hzero (d : V → ℝ) : (∫ x, d x * W e x ∂λ[e]) = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [hz] with x hx
          change d x * W e x = 0
          rw [hx, mul_zero]
        have hq : q e = 0 := hzero (τ e)
        have hs : s e = 0 := hzero (n k)
        simp [navierStokesParallelogramSideResidual, he, heD, hp, a, b, c, j, hq, hs]
      · simp only [navierStokesParallelogramSideResidual, he, heD, ite_true, ite_false, a, b, c, j,
          hp, zero_add, zero_div]
        change (∫ x, (τ e x - n k x) * W e x ∂λ[e]) = q e - s e
        simp_rw [sub_mul]
        exact integral_sub ((hτ e).integrable_mul (hW e))
          (((Lp.memLp (n k)).mono_measure (side_le_global M F hσ e he)).integrable_mul (hW e))
    · have hp : F.partner e ∉ F.exterior := fun h => he ((partnerExterior M F e).1 h)
      have hμ := poissonParallelogramSideMeasure_eq_of_midpoint_eq M hpar _ _ (F.same_midpoint e)
      have hτp : MemLp (τ (F.partner e)) 2 λ[e] := hμ ▸ hτ (F.partner e)
      have hW' : W (F.partner e) =ᵐ[λ[e]] W e :=
        navierStokesParallelogramSideTrace_partner M F hpar t hd hσT e v
      have hcross : (∫ x, τ (F.partner e) x * W e x ∂λ[e]) = q (F.partner e) := by
        unfold q
        rw [hμ]
        exact integral_congr_ae (EventuallyEq.rfl.mul hW'.symm)
      simp only [navierStokesParallelogramSideResidual, he, hp, ite_false, a, b, c, j,
        add_zero, sub_zero]
      change (∫ x, ((τ e x + τ (F.partner e) x) / 2) * W e x ∂λ[e]) =
        (q e + q (F.partner e)) / 2
      simp_rw [div_mul_eq_mul_div, add_mul]
      rw [integral_div]
      congr 1
      calc
        _ = q e + ∫ x, τ (F.partner e) x * W e x ∂λ[e] :=
          integral_add ((hτ e).integrable_mul (hW e)) (hτp.integrable_mul (hW e))
        _ = _ := by rw [hcross]
  have hA : (∑ e, a e) = ∑ e, j e := by
    change (∑ e, (j e + j (F.partner e)) / 2) = _
    rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp F.partner j]
    ring
  have hQ : (∑ e, j e) + ∑ e, b e = ∑ e, q e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ F.exterior <;> simp [j, b, he]
  have hC : (∑ e, c e) = ⟪n k, tg.traceL 2 p₂ v⟫_ℝ := by
    change (∑ e, if e ∈ F.exterior then s e else 0) = _
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (· ∈ F.exterior) = F.exterior := by simp
    rw [hset, inner_eq_sum_sides F.exterior (poissonParallelogramSideMeasure M) hσ]
    exact Finset.sum_congr rfl fun e he => integral_congr_ae
      (EventuallyEq.rfl.mul (sideTrace_global M F tg t hd hσ hσT e he v))
  have hT : (∑ e, q e) =
      ∑ i, ⟪navierStokesOutwardTraction (t i) ν (w i) (p i) k,
        (t i).traceL 2 p₂ (stokesParallelogramRestrictH1 M i v)⟫_ℝ := by
    rw [Fintype.sum_prod_type q]
    exact Finset.sum_congr rfl fun i _ =>
      (inner_eq_sum_sides Finset.univ (fun a : Fin 4 => λ[(i, a)]) (hσT i) _ _).symm
  change (∑ e : S, ∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k e x *
    W e x ∂λ[e]) = _
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hA, hQ, hC, hT]

/-- The physical momentum, continuity, and whole-side traction terms of (8.63). -/
def navierStokesParallelogramSideAssembly (D : M.EssentialBoundarySides) (ν : ℝ)
    (f : Fin 2 → P) (n : Fin 2 → Lp ℝ 2 B.σ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (v : U) (q : P) : ℝ :=
      ∑ i, ((∑ k : Fin 2,
        (Elliptic.load K[i] ((navierStokesParallelogramCellResiduals M hpar ν f w p i).1 k)
            (stokesParallelogramRestrictH1 M i (v k)) -
          ∑ a : Fin 4, ∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k (i, a) x *
            navierStokesParallelogramSideTrace M t (i, a) (v k) x ∂λ[(i, a)])) +
        ⟪(navierStokesParallelogramCellResiduals M hpar ν f w p i).2,
          stokesParallelogramRestrictPressure M i q⟫_ℝ)

set_option maxHeartbeats 3100000 in
-- Rearrange the side incidences for the two momentum components.
/-- The exact mixed cell assembly is the sum of the physical cell momentum
and divergence residuals and the signed whole-side traction residuals. -/
theorem navierStokesParallelogramLocalizedResidual_eq_sides
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (D : M.EssentialBoundarySides) (ν : ℝ) (f : Fin 2 → P) (n : Fin 2 → Lp ℝ 2 B.σ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : U) (q : P) (hv : stokesBoundaryTrace Ω tg D.carrier v = 0) :
    navierStokesParallelogramLocalizedResidual M hpar ν f
      (navierStokesParallelogramNaturalLoad tg n) t w p v q =
      navierStokesParallelogramSideAssembly M F hpar t D ν f n w p v q := by
  have hs (k : Fin 2) :
      (∑ i, ∑ a : Fin 4, ∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k (i, a) x *
          navierStokesParallelogramSideTrace M t (i, a) (v k) x ∂λ[(i, a)]) =
      (∑ i, ⟪navierStokesOutwardTraction (t i) ν (w i) (p i) k,
        (t i).traceL 2 p₂ (stokesParallelogramRestrictH1 M i (v k))⟫_ℝ) -
        ⟪n k, tg.traceL 2 p₂ (v k)⟫_ℝ := by
    have hz : poissonBoundaryTrace tg D.carrier (v k) = 0 :=
      congrArg (fun a : StokesBoundaryValues (B.σ.restrict D.carrier) => a k) hv
    rw [← Fintype.sum_prod_type' (fun i a =>
      ∫ x, navierStokesParallelogramSideResidual M F t D ν n w p k (i, a) x *
        navierStokesParallelogramSideTrace M t (i, a) (v k) x ∂λ[(i, a)])]
    exact navierStokesParallelogramSidePairing_eq M F hpar tg t hd hσ hσT D ν n w p k (v k) hz
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 2))) rfl (fun k _ => hs k)
  unfold navierStokesParallelogramLocalizedResidual navierStokesParallelogramNaturalLoad
    navierStokesParallelogramSideAssembly
  simp only [sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin 2)))
    (f := fun i k => ⟪navierStokesOutwardTraction (t i) ν (w i) (p i) k,
      (t i).traceL 2 p₂ (stokesParallelogramRestrictH1 M i (v k))⟫_ℝ)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin 2)))
    (f := fun i k => ∑ a : Fin 4, ∫ x,
      navierStokesParallelogramSideResidual M F t D ν n w p k (i, a) x *
        navierStokesParallelogramSideTrace M t (i, a) (v k) x ∂λ[(i, a)])]
  simp only [Finset.sum_sub_distrib] at hsum
  linarith only [hsum]


set_option maxHeartbeats 5000000 in
-- The assembled Q₁ and P₀ fields, essential trace, and natural zero extension coexist.
/-- **Equation (8.63)** of [elman2014finite] on fitted affine parallelograms
with actual mapped Q₁ velocity, P₀ pressure, and paired physical sides. -/
theorem equation_8_63_parallelogram_sides
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (hσ : B.σ = ∑ e ∈ F.exterior, λ[e])
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, λ[(i, a)])
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 2 → P) (D : M.EssentialBoundarySides)
    (gN : StokesBoundaryValues (B.σ.restrict (frontier (Ω : Set V) \ D.carrier)))
    {gD : StokesBoundaryValues (B.σ.restrict D.carrier)}
    {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad Ω A (stokesBoundaryTrace Ω tg D.carrier) gD ν
      (navierStokesLoad Ω f +
        stokesWeakLoad Ω (stokesBoundaryTrace Ω tg (frontier (Ω : Set V) \ D.carrier)) gN) u p)
    (uh : U) (ph : P) (c : I → ℝ)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q1Assembly.sobolevInterpolate (by decide) 2))
    (hp : ∀ i, (ph : V → ℝ) =ᵐ[μ[K[i]]] fun _ => c i) :
    let Γ := frontier (Ω : Set V) \ D.carrier
    let hΓ := measurableSet_frontier.diff D.measurableSet_carrier
    ∃ (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i, stokesParallelogramRestrictVelocity M i uh = stokesVelocityOfH2 K[i] (w i)) ∧
      (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (r i) 0) ∧
      ∀ (v : U) (q : P), stokesBoundaryTrace Ω tg D.carrier v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
        navierStokesParallelogramSideAssembly M F hpar t D ν f
          (navierStokesParallelogramExtendTraction Γ hΓ gN) w r v q := by
  intro Γ hΓ
  obtain ⟨w, r, hwr, hpr, _, hloc⟩ :=
    navierStokesResidualLocalizationOtherMeshes M hpar A f tg D gN hu t uh ph c hw hp
  refine ⟨w, r, hwr, hpr, ?_⟩
  intro v q hv
  have hload := navierStokesParallelogramNaturalLoad_extend tg Γ hΓ gN
  have hs := navierStokesParallelogramLocalizedResidual_eq_sides M F hpar tg t hd hσ hσT D
    ν f (navierStokesParallelogramExtendTraction Γ hΓ gN) w r v q hv
  rw [hload] at hs
  exact (hloc v q hv).trans hs

end

end ElmanSilvesterWathen.Chapter08
