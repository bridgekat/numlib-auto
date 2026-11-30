/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.PolygonTrace

/-!
# Weak polygon flux residuals with mixed boundary data

The two traces on a conforming shared edge give the same test value. Summing both half jumps
recovers the raw outward flux pairings. On the exterior, the homogeneous essential trace removes the
Dirichlet part, and the remaining boundary flux subtracts the prescribed natural datum.
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Triangulation

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "λ[" K "," a "]" => edgeMeasure (K.1 a) (K.1 (a + 1))
local notation "γ[" K "]" => M.elemTraceL 2 p₂ K
local notation "γ₀" => M.traceL 2 p₂
local notation "ΓN[" ΓD "]" => frontier (D : Set V) \ ΓD

/-- The flux residual on each incidence of a physical triangle edge. The field
on each cell boundary is its outward flux in the boundary arclength measure. -/
def boundaryFluxResidual (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) (ΓD : Set V)
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (K : M.elems) (a : Fin 3) : V → ℝ := by
  classical
  exact if h : M.IsBoundaryEdge K a then
    ΓN[ΓD].indicator (fun x => q K x - g x)
  else fun x => (q K x + q (M.partner K a h).1 x) / 2

/-- Each incidence of a shared edge uses half the sum of the outward fluxes. -/
theorem boundaryFluxResidual_interior
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) {ΓD : Set V}
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD]))
    {K L : M.elems} {a b : Fin 3} (h : M.IsPartner K a L b) (x : V) :
    M.boundaryFluxResidual q ΓD g K a x = (q K x + q L x) / 2 := by
  have hp := (Triangulation.partner_unique h
    (M.isPartner_partner K a h.not_isBoundaryEdge)).1
  simp only [boundaryFluxResidual, dite_eq_right h.not_isBoundaryEdge]
  exact congrArg (fun z : ℝ => (q K x + z) / 2)
    (congrArg (fun (J : M.elems) => (q J : V → ℝ) x) hp)

/-- The exterior residual is the computed outward flux minus the prescribed
datum on the natural part of the boundary. -/
theorem boundaryFluxResidual_boundary
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) {ΓD : Set V}
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD]))
    {K : M.elems} {a : Fin 3} (hb : M.IsBoundaryEdge K a) :
    M.boundaryFluxResidual q ΓD g K a =
      ΓN[ΓD].indicator (fun x => q K x - g x) := by
  simp only [boundaryFluxResidual, dite_eq_left hb]

private theorem pairing_flux_eq_sum_edges
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) (K : M.elems) (v : H[D]) :
    ⟪q K, γ[K] v⟫_ℝ = ∑ a : Fin 3, ∫ x, q K x * γ[K] v x ∂λ[K,a] := by
  let t : Lp ℝ 2 (M.elemBoundaryData K).σ := γ[K] v
  change ⟪q K, t⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, Fin.sum_univ_three]
  have h := (Lp.memLp (q K)).integrable_mul (Lp.memLp (γ[K] v))
  have hE (a : Fin 3) : Integrable (fun x => q K x * γ[K] v x) λ[K,a] :=
    h.mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  exact integral_triangleBoundaryMeasure (hE 0) (hE 1) (hE 2)

private theorem pairing_natural_eq_sum_edges {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (v : H[D]) :
    ⟪g, Lp.monoMeasureL Measure.restrict_le_self (γ₀ v)⟫_ℝ =
      ∑ e ∈ M.boundaryEdges,
        ∫ x, (ΓN[ΓD].indicator (g : V → ℝ)) x * γ[e.1] v x ∂λ[e.1,e.2] := by
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  rw [L2.inner_eq_integral_mul]
  have heq : (∫ x, g x * (Lp.monoMeasureL Measure.restrict_le_self (γ₀ v) :
      Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) x ∂M.boundaryMeasure.restrict ΓN[ΓD]) =
      ∫ x in ΓN[ΓD], g x * γ₀ v x ∂M.boundaryMeasure := by
    exact integral_congr_ae ((Lp.coeFn_monoMeasureL Measure.restrict_le_self (γ₀ v)).mono
      fun x hx => congrArg (g x * ·) hx)
  rw [heq, ← integral_indicator hΓN]
  have hf := (memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp g)
  have hi : Integrable (fun x => (ΓN[ΓD].indicator (g : V → ℝ)) x * γ₀ v x)
      M.boundaryMeasure := hf.integrable_mul (Lp.memLp (γ₀ v))
  simp_rw [Set.indicator_mul_left]
  rw [M.integral_boundaryMeasure (fun e he =>
    hi.mono_measure (M.edgeMeasure_le_boundaryMeasure (Triangulation.mem_boundaryEdges.1 he)))]
  refine Finset.sum_congr rfl fun e he => integral_congr_ae ?_
  exact (M.traceL_ae_eq_triangle p₂ (Triangulation.mem_boundaryEdges.1 he) v).mono
    fun x hx => congrArg ((ΓN[ΓD].indicator (g : V → ℝ)) x * ·) hx

private theorem boundaryFluxResidual_pairing_add_partner (hI : M.InteriorEdgesSubset)
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) {ΓD : Set V}
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (v : H[D])
    {K L : M.elems} {a b : Fin 3} (h : M.IsPartner K a L b) :
    (∫ x, M.boundaryFluxResidual q ΓD g K a x * γ[K] v x ∂λ[K,a]) +
      (∫ x, M.boundaryFluxResidual q ΓD g L b x * γ[L] v x ∂λ[L,b]) =
    (∫ x, q K x * γ[K] v x ∂λ[K,a]) + (∫ x, q L x * γ[L] v x ∂λ[L,b]) := by
  simp only [boundaryFluxResidual_interior M q g h,
    boundaryFluxResidual_interior M q g h.symm, h.edgeMeasure_eq]
  have he : (γ[K] v : V → ℝ) =ᵐ[λ[K,a]] (γ[L] v : V → ℝ) :=
    M.traceL_partner_ae_eq hI p₂ h v
  have htm : MemLp (γ[K] v : V → ℝ) 2 λ[K,a] :=
    (Lp.memLp (γ[K] v)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  have hsm := htm.ae_eq he
  have hq : MemLp (q K : V → ℝ) 2 λ[K,a] :=
    (Lp.memLp (q K)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  have hr : MemLp (q L : V → ℝ) 2 λ[K,a] := by
    rw [← h.edgeMeasure_eq]
    exact (Lp.memLp (q L)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure L.val b)
  have hhalf (f r : V → ℝ) (hf : MemLp f 2 λ[K,a]) (hr : MemLp r 2 λ[K,a]) :
      MemLp (fun x => (f x + r x) / 2) 2 λ[K,a] := by
    convert (hf.add hr).const_mul ((2 : ℝ)⁻¹) using 1
    funext x
    exact div_eq_inv_mul _ _
  have h₁ : Integrable (fun x => ((q K x + q L x) / 2) * γ[K] v x) λ[K,a] :=
    (hhalf _ _ hq hr).integrable_mul htm
  have h₂ : Integrable (fun x => ((q L x + q K x) / 2) * γ[L] v x) λ[K,a] :=
    (hhalf _ _ hr hq).integrable_mul hsm
  have h₃ : Integrable (fun x => q K x * γ[K] v x) λ[K,a] := hq.integrable_mul htm
  have h₄ : Integrable (fun x => q L x * γ[L] v x) λ[K,a] := hr.integrable_mul hsm
  rw [← integral_add h₁ h₂, ← integral_add h₃ h₄]
  refine integral_congr_ae (he.mono fun x hx => ?_)
  change γ[K] v x = γ[L] v x at hx
  change ((q K x + q L x) / 2) * γ[K] v x + ((q L x + q K x) / 2) * γ[L] v x =
    q K x * γ[K] v x + q L x * γ[L] v x
  rw [← hx]
  ring

private theorem boundaryFluxResidual_pairing_boundary
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ) {ΓD : Set V}
    (hΓD : MeasurableSet ΓD) (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (v : H[D])
    (hv : Lp.monoMeasureL (μ := M.boundaryMeasure) (ν := M.boundaryMeasure.restrict ΓD)
      Measure.restrict_le_self (γ₀ v) = 0)
    {K : M.elems} {a : Fin 3} (hb : M.IsBoundaryEdge K a) :
    (∫ x, M.boundaryFluxResidual q ΓD g K a x * γ[K] v x ∂λ[K,a]) =
      (∫ x, q K x * γ[K] v x ∂λ[K,a]) -
      (∫ x, (ΓN[ΓD].indicator (g : V → ℝ)) x * γ[K] v x ∂λ[K,a]) := by
  let t := γ[K] v
  let g₀ := ΓN[ΓD].indicator (g : V → ℝ)
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  have hbμ := M.edgeMeasure_le_boundaryMeasure hb
  have ht : MemLp (t : V → ℝ) 2 λ[K,a] :=
    (Lp.memLp t).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  have hq : MemLp (q K : V → ℝ) 2 λ[K,a] :=
    (Lp.memLp (q K)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  have hg : MemLp g₀ 2 λ[K,a] :=
    ((memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp g)).mono_measure hbμ
  change _ = (∫ x, q K x * t x ∂λ[K,a]) - (∫ x, g₀ x * t x ∂λ[K,a])
  have h₁ : Integrable (fun x => q K x * t x) λ[K,a] := hq.integrable_mul ht
  have h₂ : Integrable (fun x => g₀ x * t x) λ[K,a] := hg.integrable_mul ht
  rw [← integral_sub h₁ h₂,
    M.boundaryFluxResidual_boundary q g hb]
  have hzero : (γ₀ v : V → ℝ) =ᵐ[M.boundaryMeasure.restrict ΓD] 0 :=
    (Lp.coeFn_monoMeasureL Measure.restrict_le_self (γ₀ v)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hbμ ((ae_restrict_iff' hΓD).mp hzero),
    ae_mono hbμ M.boundaryData.ae_mem_frontier, M.traceL_ae_eq_triangle p₂ hb v]
    with x hd hfr htrace
  change (ΓN[ΓD].indicator (fun y => q K y - g y)) x * t x = q K x * t x - g₀ x * t x
  by_cases hx : x ∈ ΓD
  · have hz : t x = 0 := htrace.symm.trans (hd hx)
    simp [hz]
  · have hxN : x ∈ ΓN[ΓD] := ⟨hfr, hx⟩
    simp only [g₀, Set.indicator_of_mem hxN]
    ring

/-- Summing the mixed flux residuals paired with a homogeneous essential test
recovers the sum of cell boundary pairings minus the natural boundary load. -/
theorem sum_boundaryFluxResidual_pairing (hI : M.InteriorEdgesSubset)
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ)
    {ΓD : Set V}
    (hΓD : MeasurableSet ΓD) (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (v : H[D])
    (hv : Lp.monoMeasureL (μ := M.boundaryMeasure) (ν := M.boundaryMeasure.restrict ΓD)
      Measure.restrict_le_self (γ₀ v) = 0) :
    (∑ K, ∑ a : Fin 3, ∫ x, M.boundaryFluxResidual q ΓD g K a x * γ[K] v x ∂λ[K,a]) =
      (∑ K, ⟪q K, γ[K] v⟫_ℝ) -
        ⟪g, Lp.monoMeasureL Measure.restrict_le_self (γ₀ v)⟫_ℝ := by
  classical
  simp_rw [M.pairing_flux_eq_sum_edges q]
  let res (K : M.elems) (a : Fin 3) := ∫ x,
    M.boundaryFluxResidual q ΓD g K a x * γ[K] v x ∂λ[K,a]
  let out (K : M.elems) (a : Fin 3) := ∫ x, q K x * γ[K] v x ∂λ[K,a]
  let data (e : M.elems × Fin 3) := ∫ x, (ΓN[ΓD].indicator (g : V → ℝ)) x *
    γ[e.1] v x ∂λ[e.1,e.2]
  have hi := M.sum_interior_eq_zero_of_add_partner (fun K a => res K a - out K a)
    (fun K a L b h => by
      have he : res K a + res L b = out K a + out L b :=
        M.boundaryFluxResidual_pairing_add_partner hI q g v h
      linarith only [he])
  have he : (∑ K, ∑ a : Fin 3, (res K a - out K a)) =
      -(∑ e ∈ M.boundaryEdges, data e) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : M.elems × Fin 3 => M.IsBoundaryEdge e.1 e.2), hi, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hb : M.IsBoundaryEdge e.1 e.2 := (Finset.mem_filter.mp he).2
    have hh : res e.1 e.2 = out e.1 e.2 - data e :=
      M.boundaryFluxResidual_pairing_boundary q hΓD g v hv hb
    linarith only [hh]
  simp only [Finset.sum_sub_distrib] at he
  rw [M.pairing_natural_eq_sum_edges hΓD]
  change (∑ K, ∑ a : Fin 3, res K a) = (∑ K, ∑ a : Fin 3, out K a) -
    ∑ e ∈ M.boundaryEdges, data e
  linarith only [he]

end

end Triangulation
