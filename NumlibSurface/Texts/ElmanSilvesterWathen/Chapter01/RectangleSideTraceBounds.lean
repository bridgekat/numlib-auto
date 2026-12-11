/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ResidualLocalization
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension

/-!
# Elman, Silvester and Wathen, Chapter 1: Scaled side trace estimates for fitted rectangles

The physical arclength norm is controlled by the volume norm and the normal derivative, with
reciprocal and direct factors of the normal width. Local smooth density transfers the bound to the
Sobolev side traces used in residual localization. This material accompanies Chapter 1 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set
open scoped ContDiff

/-- A side trace of a smooth function is controlled by the cell volume norm
and the derivative in its normal coordinate. The factors use the physical
width perpendicular to that side. -/
theorem rectangle_side_square_integral_le {a b c d e : ℝ}
    (hcd : c < d) (he : e = c ∨ e = d)
    {F D : ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x y, HasDerivAt (fun t => F (x, t)) (D (x, y)) y) :
    (∫ x in Ioo a b, F (x, e) ^ 2) ≤
      2 / (d - c) * (∫ p in Ioo a b ×ˢ Ioo c d, F p ^ 2) +
      (d - c) * ∫ p in Ioo a b ×ˢ Ioo c d, D p ^ 2 := by
  let S := Ioo a b ×ˢ Ioo c d
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  let H := d - c
  have hH : 0 < H := sub_pos.mpr hcd
  have hI {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let f := fun p => F p ^ 2
  let g := fun p => 2 * F p * D p
  let fE := fun p : ℝ × ℝ => F (p.1, e) ^ 2
  have hf : Continuous f := hF.pow _
  have hg : Continuous g := (continuous_const.mul hF).mul hD
  have hfE : Continuous fE := (hF.comp (continuous_fst.prodMk continuous_const)).pow 2
  have hgD (x y : ℝ) : HasDerivAt (fun t => f (x, t)) (g (x, y)) y := by
    convert (hd x y).pow 2 using 1
    norm_num [g]
  have hfEI : (∫ p, fE p ∂μ) = H * (∫ x in Ioo a b, F (x, e) ^ 2) := by
    change (∫ p in S, fE p) = _
    rw [rectangle_integral_iterated fE hfE]
    simp only [fE, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal hH.le, H, integral_const_mul]
  have hbound (W : ℝ × ℝ → ℝ) (hW : Continuous W) (hWh : ∀ p ∈ S, |W p| ≤ H) :
      |∫ p, W p * g p ∂μ| ≤ (∫ p, f p ∂μ) + H ^ 2 * ∫ p, D p ^ 2 ∂μ := by
    have hi : Integrable (fun p => H ^ 2 * D p ^ 2) μ :=
      hI (continuous_const.mul (hD.pow 2))
    rw [← integral_const_mul, ← integral_add (hI hf) hi]
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono_ae (hI (hW.mul hg)).abs ((hI hf).add hi)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    change |W p * g p| ≤ f p + H ^ 2 * D p ^ 2
    rw [abs_mul]
    calc
      _ ≤ H * |g p| := mul_le_mul_of_nonneg_right (hWh p hp) (abs_nonneg _)
      _ = 2 * |F p| * (H * |D p|) := by simp [g, abs_mul]; ring
      _ ≤ f p + H ^ 2 * D p ^ 2 := by
        have hy := sq_nonneg (|F p| - H * |D p|)
        rw [sub_sq, mul_pow, sq_abs, sq_abs] at hy
        dsimp only [f]
        nlinarith only [hy]
  have hSub : |∫ p, (f p - fE p) ∂μ| ≤
      (∫ p, f p ∂μ) + H ^ 2 * ∫ p, D p ^ 2 ∂μ := by
    rcases he with rfl | rfl
    · rw [show (∫ p, (f p - fE p) ∂μ) = ∫ p, (d - p.2) * g p ∂μ from
        rectangle_integral_sub_bottom_eq hcd.le hf hg hgD]
      apply hbound (fun p => d - p.2) (continuous_const.sub continuous_snd)
      intro p hp
      rw [abs_of_nonneg (sub_nonneg.mpr hp.2.2.le)]
      exact sub_le_sub_left hp.2.1.le _
    · rw [show (∫ p, (f p - fE p) ∂μ) = -(∫ p, (p.2 - c) * g p ∂μ) from
        rectangle_integral_sub_top_eq hcd.le hf hg hgD, abs_neg]
      apply hbound (fun p => p.2 - c) (continuous_snd.sub continuous_const)
      intro p hp
      rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1.le)]
      exact sub_le_sub_right hp.2.2.le _
  rw [integral_sub (hI hf) (hI hfE), hfEI] at hSub
  have h := (neg_le_abs _).trans hSub
  have h' : H * (∫ x in Ioo a b, F (x, e) ^ 2) ≤
      2 * (∫ p, f p ∂μ) + H ^ 2 * ∫ p, D p ^ 2 ∂μ := by linarith only [h]
  change (∫ x in Ioo a b, F (x, e) ^ 2) ≤ (2 / H) * (∫ p, f p ∂μ) +
    H * ∫ p, D p ^ 2 ∂μ
  calc
    _ ≤ (2 * (∫ p, f p ∂μ) + H ^ 2 * ∫ p, D p ^ 2 ∂μ) / H :=
      (le_div_iff₀ hH).2 (by rw [mul_comm]; exact h')
    _ = _ := by field_simp [hH.ne']


local notation "V" => FlowSpace 2

/-- The horizontal physical side trace bound uses the vertical width. -/
theorem euclideanRectangle_horizontalSide_square_le {a b c d e : ℝ}
    (hab : a < b) (hcd : c < d) (he : e = c ∨ e = d)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p, f p ^ 2 ∂edgeMeasure (WithLp.toLp 2 ![a,e]) (WithLp.toLp 2 ![b,e])) ≤
      2 / (d - c) * (∫ p in (EuclideanSpace.rect a b c d : Set V), f p ^ 2) +
      (d - c) * ∫ p in (EuclideanSpace.rect a b c d : Set V),
        (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2 := by
  let F (p : ℝ × ℝ) := f (WithLp.toLp 2 ![p.1, p.2])
  let D (p : ℝ × ℝ) := fderiv ℝ f (WithLp.toLp 2 ![p.1, p.2]) (EuclideanSpace.single 1 1)
  have ht : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : V)) := by fun_prop
  have hF : Continuous F := hf.continuous.comp ht
  have hD : Continuous D := by
    have hg := hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
    exact (hg.comp ht).clm_apply continuous_const
  have hd (x y : ℝ) : HasDerivAt (fun t => F (x, t)) (D (x,y)) y :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_toLp_snd x y)
  have hsq : Continuous (fun p => f p ^ 2) := hf.continuous.pow 2
  rw [integral_horizontalEdge_eq hab hsq, euclideanRectangle_integral_prod (fun p => f p ^ 2),
    euclideanRectangle_integral_prod (fun p => (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2)]
  exact rectangle_side_square_integral_le hcd he hF hD hd

/-- The vertical physical side trace bound uses the horizontal width. -/
theorem euclideanRectangle_verticalSide_square_le {a b c d e : ℝ}
    (hab : a < b) (hcd : c < d) (he : e = a ∨ e = b)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p, f p ^ 2 ∂edgeMeasure (WithLp.toLp 2 ![e,c]) (WithLp.toLp 2 ![e,d])) ≤
      2 / (b - a) * (∫ p in (EuclideanSpace.rect a b c d : Set V), f p ^ 2) +
      (b - a) * ∫ p in (EuclideanSpace.rect a b c d : Set V),
        (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2 := by
  let F (p : ℝ × ℝ) := f (WithLp.toLp 2 ![p.2, p.1])
  let D (p : ℝ × ℝ) := fderiv ℝ f (WithLp.toLp 2 ![p.2, p.1]) (EuclideanSpace.single 0 1)
  have ht : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.2, p.1] : V)) := by fun_prop
  have hF : Continuous F := hf.continuous.comp ht
  have hD : Continuous D := by
    have hg := hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
    exact (hg.comp ht).clm_apply continuous_const
  have hd (y x : ℝ) : HasDerivAt (fun t => F (y, t)) (D (y, x)) x :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_toLp_fst x y)
  have hsq : Continuous (fun p => f p ^ 2) := hf.continuous.pow 2
  rw [integral_verticalEdge_eq hcd hsq,
    euclideanRectangle_integral_prod_swap (fun p => f p ^ 2),
    euclideanRectangle_integral_prod_swap
      (fun p => (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2)]
  exact rectangle_side_square_integral_le hab he hF hD hd


/-- The squared trace norm on a physical rectangle side is bounded by
the volume norm and the normal derivative, scaled by the normal width. -/
theorem poissonRectangle_side_square_le (T : PoissonRectangle) (s : Fin 4)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    let P := T.vertex (PoissonRectangle.edgeStart s)
    let Q := T.vertex (PoissonRectangle.edgeEnd s)
    let w := (![T.height, T.width, T.height, T.width] : Fin 4 → ℝ) s
    (∫ p, f p ^ 2 ∂edgeMeasure P Q) ≤
      (2 / w) * (∫ p in (T.cell : Set V), f p ^ 2) +
      w * ∫ p in (T.cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] s) 1)) ^ 2 := by
  let a := T.center 0 - T.width / 2
  let b := T.center 0 + T.width / 2
  let c := T.center 1 - T.height / 2
  let d := T.center 1 + T.height / 2
  have hw : b - a = T.width := by dsimp only [a, b]; ring
  have hh : d - c = T.height := by dsimp only [c, d]; ring
  have hab : a < b := sub_pos.mp (hw ▸ T.width_pos)
  have hcd : c < d := sub_pos.mp (hh ▸ T.height_pos)
  have hhor (z : ℝ) (hz : z = c ∨ z = d) :
      (∫ p, f p ^ 2 ∂edgeMeasure (WithLp.toLp 2 ![a, z]) (WithLp.toLp 2 ![b, z])) ≤
        (2 / T.height) * (∫ p in (T.cell : Set V), f p ^ 2) +
        T.height * ∫ p in (T.cell : Set V), (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2 := by
    have he := euclideanRectangle_horizontalSide_square_le hab hcd hz hf
    rw [hh] at he
    exact he
  have hvert (z : ℝ) (hz : z = a ∨ z = b) :
      (∫ p, f p ^ 2 ∂edgeMeasure (WithLp.toLp 2 ![z, c]) (WithLp.toLp 2 ![z, d])) ≤
        (2 / T.width) * (∫ p in (T.cell : Set V), f p ^ 2) +
        T.width * ∫ p in (T.cell : Set V), (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2 := by
    have he := euclideanRectangle_verticalSide_square_le hab hcd hz hf
    rw [hw] at he
    exact he
  have hnode (s : Fin 4) : T.vertex s =
      (![WithLp.toLp 2 ![a, c], WithLp.toLp 2 ![b, c],
        WithLp.toLp 2 ![b, d], WithLp.toLp 2 ![a, d]] : Fin 4 → V) s := by
    ext i
    fin_cases s <;> fin_cases i <;>
      norm_num [PoissonRectangle.vertex_coordinate, quadrilateralVertexIndex,
        q1Axis, a, b, c, d] <;> ring
  dsimp only
  rw [hnode (PoissonRectangle.edgeStart s), hnode (PoissonRectangle.edgeEnd s)]
  fin_cases s
  · exact hhor c (Or.inl rfl)
  · exact hvert b (Or.inr rfl)
  · exact hhor d (Or.inr rfl)
  · exact hvert a (Or.inl rfl)

section WeakTrace

open SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

noncomputable section

local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

variable {Ω : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

private theorem sideMeasure_le (e : I × Fin 4) :
    poissonRectangleSideMeasure M e ≤
      let t := (R.side e).val.1
      triangleBoundaryMeasure (t.val 0) (t.val 1) (t.val 2) := by
  let s := (R.side e).val
  change poissonRectangleSideMeasure M e ≤
    triangleBoundaryMeasure (s.1.val 0) (s.1.val 1) (s.1.val 2)
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
  exact edgeMeasure_le_triangleBoundaryMeasure s.1.val s.2

private theorem poissonRectangleSideTriangle_le_cell (e : I × Fin 4) :
    M.triangulation.Kopens (R.side e).val.1 ≤ (M.cells e.1).cell := by
  rw [← R.owner_side e]
  exact poissonRectangleTriangle_le_owner M _

/-- The bounded arclength trace of a Sobolev function on the incident rectangle. -/
def poissonRectangleCellSideTraceL (e : I × Fin 4) :
    H[(M.cells e.1).cell] →L[ℝ] Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
  (Lp.monoMeasureL (sideMeasure_le M R e)).comp
    (((M.triangulation.elemTraceFamily (R.side e).val.1).traceL 2 ENNReal.ofNat_ne_top).comp
      (restrictL ℝ Basis2 1 2 volume (poissonRectangleSideTriangle_le_cell M R e)))

/-- The cell arclength trace of a continuous representative equals its pointwise values. -/
theorem poissonRectangleCellSideTraceL_ae_eq_of_representative
    (e : I × Fin 4) (w : H[(M.cells e.1).cell]) {f : V → ℝ}
    (hf : Continuous f) (hw : fn w =ᵐ[μ[(M.cells e.1).cell]] f) :
    (poissonRectangleCellSideTraceL M R e w : V → ℝ) =ᵐ[poissonRectangleSideMeasure M e] f := by
  let t := (R.side e).val.1
  let h := poissonRectangleSideTriangle_le_cell M R e
  have hz : fn (restrictL ℝ Basis2 1 2 volume h w) =ᵐ[μ[M.triangulation.Kopens t]] f :=
    (fn_restrictL h w).trans (hw.filter_mono (ae_mono (Measure.restrict_mono h le_rfl)))
  exact (Lp.coeFn_monoMeasureL (sideMeasure_le M R e) _).trans
    (((M.triangulation.elemTraceFamily t).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hz
      hf.continuousOn).filter_mono (ae_mono (sideMeasure_le M R e)))

/-- The bounded weak trace on the physical side chosen by the refinement. -/
def poissonRectangleSideTraceL (e : I × Fin 4) :
    H[Ω] →L[ℝ] Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
  (Lp.monoMeasureL (sideMeasure_le M R e)).comp
    (M.triangulation.elemTraceL 2 ENNReal.ofNat_ne_top (R.side e).val.1)

/-- The weak arclength trace agrees with the side trace used in localization. -/
theorem poissonRectangleSideTraceL_ae_eq (e : I × Fin 4) (u : H[Ω]) :
    (poissonRectangleSideTraceL M R e u : V → ℝ) =ᵐ[poissonRectangleSideMeasure M e]
      poissonRectangleSideTrace M R e u :=
  Lp.coeFn_monoMeasureL (sideMeasure_le M R e) _

/-- Computing the arclength trace on the incident rectangle gives the global side trace. -/
theorem poissonRectangleSideTraceL_eq_cellSideTraceL (e : I × Fin 4) (u : H[Ω]) :
    poissonRectangleSideTraceL M R e u =
      poissonRectangleCellSideTraceL M R e (poissonRectangleRestrictH1 M e.1 u) := by
  let t := (R.side e).val.1
  let h := poissonRectangleSideTriangle_le_cell M R e
  let v := poissonRectangleRestrictH1 M e.1 u
  have heq : restrictL ℝ Basis2 1 2 volume h v =
      restrictL ℝ Basis2 1 2 volume (M.triangulation.Kopens_le t) u := by
    apply ext_of_fn_ae_eq
    refine (fn_restrictL h v).trans ?_
    have h' := (fn_restrictL (M.cell_le e.1) u).filter_mono
      (ae_mono (Measure.restrict_mono h le_rfl))
    exact h'.trans (fn_restrictL (M.triangulation.Kopens_le t) u).symm
  exact congrArg (fun q : H[M.triangulation.Kopens t] => (Lp.monoMeasureL (sideMeasure_le M R e))
    ((M.triangulation.elemTraceFamily t).traceL 2 ENNReal.ofNat_ne_top q)) heq.symm

private theorem norm_lp_sq_of_ae_rep {μ : Measure V} (v : Lp ℝ 2 μ) {f : V → ℝ}
    (hv : (v : V → ℝ) =ᵐ[μ] f) : ‖v‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx, pow_two]

/-- The weak arclength trace inequality for a fitted side, with both terms
on the right taken over the rectangle incident to that side. -/
theorem poissonRectangleSideTraceL_sq_le (e : I × Fin 4) (u : H[Ω]) :
    let T := M.cells e.1
    let w := (![T.height, T.width, T.height, T.width] : Fin 4 → ℝ) e.2
    let ν := (![1, 0, 1, 0] : Fin 4 → Fin 2) e.2
    let v := poissonRectangleRestrictH1 M e.1 u
    ‖poissonRectangleSideTraceL M R e u‖ ^ 2 ≤
      2 / w * ‖weakDeriv v 0‖ ^ 2 + w * ‖weakDeriv v (MultiIndexLE.single ν)‖ ^ 2 := by
  intro T w ν v
  let S := poissonRectangleCellSideTraceL M R e
  rw [poissonRectangleSideTraceL_eq_cellSideTraceL]
  have hD : SobolevEuclidean.HasSmoothDensity 2 2 T.cell :=
    (T.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
      ENNReal.ofNat_ne_top
  obtain ⟨f, hf, _, z, hz, hlim⟩ := hD v
  have lhs : Continuous (fun u => ‖S u‖ ^ 2) := S.continuous.norm.pow 2
  let D (α : MultiIndexLE (Fin 2) 1) := weakDerivL ℝ Basis2 1 2 T.cell volume α
  have rhs : Continuous (fun u => 2 / w * ‖D 0 u‖ ^ 2 +
      w * ‖D (MultiIndexLE.single ν) u‖ ^ 2) :=
    (continuous_const.mul ((D 0).continuous.norm.pow 2)).add
      (continuous_const.mul ((D (MultiIndexLE.single ν)).continuous.norm.pow 2))
  refine le_of_tendsto_of_tendsto' ((lhs.tendsto v).comp hlim) ((rhs.tendsto v).comp hlim) ?_
  intro j
  have hf₁ : ContDiff ℝ 1 (f j) := (hf j).of_le (by simp)
  have ht := poissonRectangleCellSideTraceL_ae_eq_of_representative M R e (z j)
    hf₁.continuous (hz j)
  have hm := norm_lp_sq_of_ae_rep (weakDeriv (z j) 0) (hz j)
  have hd := norm_lp_sq_of_ae_rep (weakDeriv (z j) (MultiIndexLE.single ν))
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell hf₁.contDiffOn (hz j) ν)
  change ‖S (z j)‖ ^ 2 ≤ 2 / w * ‖weakDeriv (z j) 0‖ ^ 2 +
    w * ‖weakDeriv (z j) (MultiIndexLE.single ν)‖ ^ 2
  rw [norm_lp_sq_of_ae_rep _ ht, hm, hd]
  exact poissonRectangle_side_square_le T e.2 hf₁

end
end WeakTrace
end ElmanSilvesterWathen.Chapter01
