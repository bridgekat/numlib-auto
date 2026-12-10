/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSimpsonQuadrature
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineError

/-!
# Elman, Silvester and Wathen, Chapter 3: Rectangular Q₂–Q₁ macroelement pressure rows

Equations (3.51)–(3.55) of [elman2014finite] use the center and side-midpoint velocity tests to
identify the pressure kernels on one, two, and three cells. The common side test applies in either
orientation and allows unequal cell widths or heights.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Matrix Set
open scoped Matrix

noncomputable section

/-- The two pressure-gradient rows in (3.53), in the counterclockwise
vertex order starting with the lower left vertex. -/
def q2q1CenterPressureRows (hx hy : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![-2 * hy / 9, 2 * hy / 9, 2 * hy / 9, -2 * hy / 9;
     -2 * hx / 9, -2 * hx / 9, 2 * hx / 9, 2 * hx / 9]

/-- One rectangular cell has two pressure kernel modes, expressed as
equality of opposite vertex values. -/
theorem q2q1CenterPressureRows_mulVec_eq_zero_iff {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (p : Fin 4 → ℝ) :
    q2q1CenterPressureRows hx hy *ᵥ p = 0 ↔ p 0 = p 2 ∧ p 1 = p 3 := by
  have hxn : 2 * hx / 9 ≠ 0 := (by positivity : 0 < 2 * hx / 9).ne'
  have hyn : 2 * hy / 9 ≠ 0 := (by positivity : 0 < 2 * hy / 9).ne'
  have hxrow : (q2q1CenterPressureRows hx hy *ᵥ p) 0 =
      (2 * hy / 9) * (-p 0 + p 1 + p 2 - p 3) := by
    simp [q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hyrow : (q2q1CenterPressureRows hx hy *ᵥ p) 1 =
      (2 * hx / 9) * (-p 0 - p 1 + p 2 + p 3) := by
    simp [q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  constructor
  · intro hz
    have h0 := congrFun hz (0 : Fin 2)
    have h1 := congrFun hz (1 : Fin 2)
    rw [hxrow, Pi.zero_apply] at h0
    rw [hyrow, Pi.zero_apply] at h1
    have a := (mul_eq_zero.mp h0).resolve_left hyn
    have b := (mul_eq_zero.mp h1).resolve_left hxn
    constructor <;> linarith only [a, b]
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · change (q2q1CenterPressureRows hx hy *ᵥ p) 0 = 0
      rw [hxrow]
      rw [← h0, ← h1]
      ring
    · change (q2q1CenterPressureRows hx hy *ᵥ p) 1 = 0
      rw [hyrow]
      rw [← h0, ← h1]
      ring

/-- The one-cell kernel splits uniquely into the constant and checkerboard
modes. Its two independent modes witness failure of the one-cell stability test. -/
theorem q2q1CenterPressureRows_kernel_modes {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (p : Fin 4 → ℝ) :
    q2q1CenterPressureRows hx hy *ᵥ p = 0 ↔
      ∃! c : ℝ × ℝ, p = ![c.1 + c.2, c.1 - c.2, c.1 + c.2, c.1 - c.2] := by
  rw [q2q1CenterPressureRows_mulVec_eq_zero_iff hxpos hypos]
  constructor
  · rintro ⟨h02, h13⟩
    refine ⟨((p 0 + p 1) / 2, (p 0 - p 1) / 2), ?_, ?_⟩
    · funext i
      fin_cases i <;> norm_num <;> linarith only [h02, h13]
    · intro c hc
      have h₀ := congrFun hc (0 : Fin 4)
      have h₁ := congrFun hc (1 : Fin 4)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
      apply Prod.ext <;> dsimp <;> linarith only [h₀, h₁]
  · rintro ⟨c, rfl, _⟩
    simp

/-- The horizontal center row is the difference of the two vertical-edge
averages divided by the cell width, with the factor in (3.54). -/
theorem q2q1CenterPressureRows_horizontal_eq_centeredDifference {hx hy : ℝ}
    (hxpos : 0 < hx) (p : Fin 4 → ℝ) :
    (q2q1CenterPressureRows hx hy *ᵥ p) 0 =
      (4 / 9 * (hx * hy)) * (((p 2 + p 1) / 2 - (p 0 + p 3) / 2) / hx) := by
  simp [q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  field_simp [hxpos.ne']
  ring

/-- The tangential midpoint row on the common vertical side of the
left and right cells in Figure 3.7. For equal widths this is (3.55). -/
def q2q1VerticalPairMidpointPressureRow (hleft hright : ℝ) (p : Fin 6 → ℝ) : ℝ :=
  ((hleft + hright) / 9) * (p 4 - p 1)

/-- The two center tests on each cell and the common tangential midpoint
test leave exactly the constant pressures. The widths can differ. -/
theorem q2q1VerticalPairPressureRows_kernel {hl hr hy : ℝ}
    (hlpos : 0 < hl) (hrpos : 0 < hr) (hypos : 0 < hy) (p : Fin 6 → ℝ) :
    (q2q1CenterPressureRows hl hy *ᵥ (![p 0, p 1, p 4, p 5] : Fin 4 → ℝ) = 0 ∧
      q2q1CenterPressureRows hr hy *ᵥ (![p 1, p 2, p 3, p 4] : Fin 4 → ℝ) = 0 ∧
      q2q1VerticalPairMidpointPressureRow hl hr p = 0) ↔ ∃ c : ℝ, ∀ i, p i = c := by
  rw [q2q1CenterPressureRows_mulVec_eq_zero_iff hlpos hypos,
    q2q1CenterPressureRows_mulVec_eq_zero_iff hrpos hypos]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hwidth : (hl + hr) / 9 ≠ 0 := (by positivity : 0 < (hl + hr) / 9).ne'
  constructor
  · rintro ⟨⟨h04, h15⟩, ⟨h13, h24⟩, hm⟩
    change p 0 = p 4 at h04
    change p 1 = p 5 at h15
    change p 1 = p 3 at h13
    change p 2 = p 4 at h24
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hwidth)
    have h10 : p 1 = p 0 := he.symm.trans h04.symm
    refine ⟨p 0, ?_⟩
    intro i
    fin_cases i
    · rfl
    · exact h10
    · exact h24.trans h04.symm
    · exact h13.symm.trans h10
    · exact h04.symm
    · exact h15.symm.trans h10
  · rintro ⟨c, hc⟩
    simp [hc, q2q1VerticalPairMidpointPressureRow]

/-- A cell appended along a full edge of a constant-pressure patch
propagates that same constant to its two new vertices. -/
theorem q2q1CenterPressureRows_extend_constant {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (p : Fin 4 → ℝ) (a : Fin 4) (c : ℝ)
    (hrows : q2q1CenterPressureRows hx hy *ᵥ p = 0) (h₀ : p a = c) (h₁ : p (a + 1) = c) :
    ∀ i, p i = c := by
  obtain ⟨hx, hy⟩ := (q2q1CenterPressureRows_mulVec_eq_zero_iff hxpos hypos p).mp hrows
  intro i
  fin_cases a <;> fin_cases i <;> norm_num at h₀ h₁ ⊢ <;> linarith only [h₀, h₁, hx, hy]


local notation "V" => FlowSpace 2

private theorem rectangleCoordinate_eq_center_add_reference (T : PoissonRectangle) (x : V)
    (i : Fin 2) :
    x i = T.center i + (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i *
      T.linearPart.symm (x - T.center) i := by
  have h := congrArg (fun y : V => y i) (T.linearPart.apply_symm_apply (x - T.center))
  change T.linearPart (T.linearPart.symm (x - T.center)) i = (x - T.center) i at h
  rw [T.linearPart_apply, PiLp.sub_apply] at h
  linarith only [h]

private theorem rectangleVertex_coordinate (T : PoissonRectangle) (k : Fin 4) (i : Fin 2) :
    T.vertex k i = T.center i + (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i *
      q1Axis (quadrilateralVertexIndex k i) := by
  unfold PoissonRectangle.vertex
  rw [PiLp.add_apply, T.linearPart_apply, add_comm]
  rfl

/-- Integration by parts for the center test or a tangential side-midpoint
test. The only potentially nonzero trace is on a side parallel to the
derivative, so the two fluxes in that coordinate both vanish. -/
theorem q2q1Bubble_pressureDivergence_eq_gradient (T : PoissonRectangle) (a : Option (Fin 4))
    (i : Fin 2) (ha : ∀ e, a = some e → poissonRectangleSideTangent e = i)
    {p : V → ℝ} (hp : ContDiff ℝ 1 p) :
    -(∫ x in (T.cell : Set V), p x *
      (gradient (poissonRectangleBubble T a) x) i) =
      ∫ x in (T.cell : Set V), poissonRectangleBubble T a x * (gradient p x) i := by
  let B := poissonRectangleBubble T a
  let D (f : V → ℝ) (x : V) := fderiv ℝ f x (EuclideanSpace.single i 1)
  have hB : ContDiff ℝ 1 B :=
    (referenceTensorShape_contDiff q2Axis _ 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hgrad (f : V → ℝ) (x : V) : D f x = (gradient f x) i := by
    have h := inner_gradient_left (f := f) (x := x) (y := EuclideanSpace.single i (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at h
    change (1 : ℝ) * (gradient f x) i = D f x at h
    simpa only [one_mul] using h.symm
  have hside (s : Fin 4) (hs : poissonRectangleSideTangent s ≠ i) :
      (∫ x, B x * p x ∂edgeMeasure
        (T.vertex (PoissonRectangle.edgeStart s)) (T.vertex (PoissonRectangle.edgeEnd s))) = 0 := by
    rw [← integral_zero (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_mem_segment (T.vertex (PoissonRectangle.edgeStart s))
      (T.vertex (PoissonRectangle.edgeEnd s))] with x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, rfl⟩ := hx
    change poissonRectangleBubble T a _ * p _ = 0
    rw [poissonRectangleBubble_on_side, ite_eq_right (fun h => hs (ha s h)), zero_mul]
  have hplus : poissonRectangleSideTangent (![1, 2] i) ≠ i := by
    fin_cases i <;> decide
  have hminus : poissonRectangleSideTangent (![3, 0] i) ≠ i := by
    fin_cases i <;> decide
  have hflux := poissonRectangle_integral_partial_eq_side_flux T i (hB.mul hp)
  dsimp only at hflux
  rw [hside _ hplus, hside _ hminus, sub_zero] at hflux
  have hbounded : Bornology.IsBounded (T.cell : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hI {f : V → ℝ} (hf : Continuous f) : IntegrableOn f (T.cell : Set V) :=
    memLp_one_iff_integrable.1 (hf.memLp_restrict_of_isBounded hbounded 1)
  have hD {f : V → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (D f) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hproduct (x : V) : D (fun y => B y * p y) x = B x * D p x + p x * D B x := by
    change fderiv ℝ (B * p) x (EuclideanSpace.single i 1) = _
    rw [fderiv_mul (hB.differentiable (by decide) x) (hp.differentiable (by decide) x)]
    simp only [D, add_apply, smul_apply, smul_eq_mul]
  change (∫ x in (T.cell : Set V), D (fun y => B y * p y) x) = 0 at hflux
  simp only [hproduct] at hflux
  have hBI : IntegrableOn (fun x => B x * D p x) (T.cell : Set V) :=
    hI (hB.continuous.mul (hD hp))
  have hpI : IntegrableOn (fun x => p x * D B x) (T.cell : Set V) :=
    hI (hp.continuous.mul (hD hB))
  rw [integral_add hBI hpI] at hflux
  simp only [hgrad] at hflux
  change -(∫ x in (T.cell : Set V), p x * (gradient B x) i) =
    ∫ x in (T.cell : Set V), B x * (gradient p x) i
  linarith only [hflux]

/-- A single rectangular bilinear interpolant is smooth on the physical plane. -/
theorem q2q1RectangleInterpolate_contDiff (T : PoissonRectangle) (u : V → ℝ) :
    ContDiff ℝ 1 (T.interpolate u) := by
  obtain ⟨a, b, c, d, h⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T u
  rw [h]
  unfold Chapter06.rectangularQ1
  fun_prop

set_option maxHeartbeats 3000000 in
-- The physical affine coordinate map and the rectangular nodal rows are expanded together.
/-- **Equation (3.53)**. Integrating the actual biquadratic center bubble
against each derivative of the physical bilinear pressure interpolant
gives the stated two rows of the pressure transpose. -/
theorem q2q1CenterPressureRows_eq_physical (T : PoissonRectangle) (u : V → ℝ) :
    (fun i : Fin 2 => ∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (gradient (T.interpolate u) x) i) =
      q2q1CenterPressureRows T.width T.height *ᵥ (fun k => u (T.vertex k)) := by
  obtain ⟨a, b, c, d, hp⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T u
  have hnodal (k : Fin 4) : u (T.vertex k) = Chapter06.rectangularQ1 a b c d (T.vertex k) := by
    have hk := congrFun hp (T.vertex k)
    rwa [T.interpolate_vertex u k] at hk
  have hx (x : V) : (gradient (T.interpolate u) x) 0 =
      (b + d * T.center 1) + (d * T.height / 2) * T.linearPart.symm (x - T.center) 1 := by
    rw [hp, Chapter06.gradient_rectangularQ1]
    change b + d * x 1 = _
    rw [rectangleCoordinate_eq_center_add_reference T x 1]
    change b + d * (T.center 1 + T.height / 2 * T.linearPart.symm (x - T.center) 1) = _
    ring
  have hy (x : V) : (gradient (T.interpolate u) x) 1 =
      (c + d * T.center 0) + (d * T.width / 2) * T.linearPart.symm (x - T.center) 0 := by
    rw [hp, Chapter06.gradient_rectangularQ1]
    change c + d * x 0 = _
    rw [rectangleCoordinate_eq_center_add_reference T x 0]
    change c + d * (T.center 0 + T.width / 2 * T.linearPart.symm (x - T.center) 0) = _
    ring
  funext i
  fin_cases i
  · change (∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (gradient (T.interpolate u) x) 0) =
        (q2q1CenterPressureRows T.width T.height *ᵥ (fun k => u (T.vertex k))) 0
    simp_rw [hx]
    rw [poissonRectangleBubble_center_mul_affineCoordinate]
    norm_num [q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring
  · change (∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (gradient (T.interpolate u) x) 1) =
        (q2q1CenterPressureRows T.width T.height *ᵥ (fun k => u (T.vertex k))) 1
    simp_rw [hy]
    rw [poissonRectangleBubble_center_mul_affineCoordinate]
    norm_num [q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring

/-- The original pressure-divergence integrals (3.51) and (3.52)
give the matrix in (3.53). -/
theorem q2q1CenterPressureDivergenceRows_eq_physical (T : PoissonRectangle) (u : V → ℝ) :
    (fun i : Fin 2 => -(∫ x in (T.cell : Set V), T.interpolate u x *
      (gradient (poissonRectangleBubble T none) x) i)) =
      q2q1CenterPressureRows T.width T.height *ᵥ (fun k => u (T.vertex k)) := by
  rw [← q2q1CenterPressureRows_eq_physical T u]
  funext i
  exact q2q1Bubble_pressureDivergence_eq_gradient T none i (by simp)
    (q2q1RectangleInterpolate_contDiff T u)

set_option maxHeartbeats 3000000 in
-- Evaluate the physical nodal differences on the two possible vertical sides.
/-- On a vertical side, the tangential midpoint velocity test recovers
the difference of the two pressure values with the horizontal-width weight. -/
theorem q2q1VerticalSidePressureRow_eq_physical (T : PoissonRectangle) (e : Fin 4)
    (he : poissonRectangleSideTangent e = 1) (u : V → ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some e) x * (gradient (T.interpolate u) x) 1) =
      T.width / 9 *
        (u (T.vertex (PoissonRectangle.edgeEnd e)) -
          u (T.vertex (PoissonRectangle.edgeStart e))) := by
  obtain ⟨a, b, c, d, hp⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T u
  have hnodal (k : Fin 4) : u (T.vertex k) = Chapter06.rectangularQ1 a b c d (T.vertex k) := by
    have hk := congrFun hp (T.vertex k)
    rwa [T.interpolate_vertex u k] at hk
  have hy (x : V) : (gradient (T.interpolate u) x) 1 =
      (c + d * T.center 0) + (d * T.width / 2) * T.linearPart.symm (x - T.center) 0 := by
    rw [hp, Chapter06.gradient_rectangularQ1]
    change c + d * x 0 = _
    rw [rectangleCoordinate_eq_center_add_reference T x 0]
    change c + d * (T.center 0 + T.width / 2 * T.linearPart.symm (x - T.center) 0) = _
    ring
  simp_rw [hy]
  rw [poissonRectangleBubble_verticalSide_mul_affineCoordinate T e he]
  have hside : e = 1 ∨ e = 3 := by
    fin_cases e
    · exact False.elim ((by decide : poissonRectangleSideTangent (0 : Fin 4) ≠ 1) he)
    · exact Or.inl rfl
    · exact False.elim ((by decide : poissonRectangleSideTangent (2 : Fin 4) ≠ 1) he)
    · exact Or.inr rfl
  rcases hside with rfl | rfl
  · norm_num [poissonRectangleSideNormalSign, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring
  · norm_num [poissonRectangleSideNormalSign, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring

set_option maxHeartbeats 3000000 in
-- Evaluate the physical nodal differences on the two possible horizontal sides.
/-- On a horizontal side, the tangential midpoint velocity test recovers
the difference of the two pressure values with the vertical-height weight. -/
theorem q2q1HorizontalSidePressureRow_eq_physical (T : PoissonRectangle) (e : Fin 4)
    (he : poissonRectangleSideTangent e = 0) (u : V → ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some e) x * (gradient (T.interpolate u) x) 0) =
      T.height / 9 *
        (u (T.vertex (PoissonRectangle.edgeEnd e)) -
          u (T.vertex (PoissonRectangle.edgeStart e))) := by
  obtain ⟨a, b, c, d, hp⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T u
  have hnodal (k : Fin 4) : u (T.vertex k) = Chapter06.rectangularQ1 a b c d (T.vertex k) := by
    have hk := congrFun hp (T.vertex k)
    rwa [T.interpolate_vertex u k] at hk
  have hx (x : V) : (gradient (T.interpolate u) x) 0 =
      (b + d * T.center 1) + (d * T.height / 2) * T.linearPart.symm (x - T.center) 1 := by
    rw [hp, Chapter06.gradient_rectangularQ1]
    change b + d * x 1 = _
    rw [rectangleCoordinate_eq_center_add_reference T x 1]
    change b + d * (T.center 1 + T.height / 2 * T.linearPart.symm (x - T.center) 1) = _
    ring
  simp_rw [hx]
  rw [poissonRectangleBubble_horizontalSide_mul_affineCoordinate T e he]
  have hside : e = 0 ∨ e = 2 := by
    fin_cases e
    · exact Or.inl rfl
    · exact False.elim ((by decide : poissonRectangleSideTangent (1 : Fin 4) ≠ 0) he)
    · exact Or.inr rfl
    · exact False.elim ((by decide : poissonRectangleSideTangent (3 : Fin 4) ≠ 0) he)
  rcases hside with rfl | rfl
  · norm_num [poissonRectangleSideNormalSign, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring
  · norm_num [poissonRectangleSideNormalSign, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hnodal, Chapter06.rectangularQ1, rectangleVertex_coordinate, quadrilateralVertexIndex, q1Axis]
    ring

/-- Across a shared horizontal side, the assembled tangential midpoint row
is proportional to the difference of the right and left pressure values. -/
theorem q2q1HorizontalPairMidpointPressureRow_eq_physical (B T : PoissonRectangle)
    (hleft : B.vertex 3 = T.vertex 0) (hright : B.vertex 2 = T.vertex 1)
    (u : V → ℝ) :
    (∫ x in (B.cell : Set V),
      poissonRectangleBubble B (some 2) x * (gradient (B.interpolate u) x) 0) +
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some 0) x * (gradient (T.interpolate u) x) 0) =
      ((B.height + T.height) / 9) * (u (B.vertex 2) - u (B.vertex 3)) := by
  rw [q2q1HorizontalSidePressureRow_eq_physical B 2 (by decide),
    q2q1HorizontalSidePressureRow_eq_physical T 0 (by decide)]
  norm_num [PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, ← hleft, ← hright]
  ring

/-- The center tests and tangential midpoint test on two vertically stacked
fitted rectangles leave exactly the constant pressure values on their vertices. -/
theorem q2q1HorizontalPairPhysicalPressure_kernel (B T : PoissonRectangle)
    (hleft : B.vertex 3 = T.vertex 0) (hright : B.vertex 2 = T.vertex 1)
    (u : V → ℝ) :
    ((fun i : Fin 2 => ∫ x in (B.cell : Set V),
      poissonRectangleBubble B none x * (gradient (B.interpolate u) x) i) = 0 ∧
     (fun i : Fin 2 => ∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (gradient (T.interpolate u) x) i) = 0 ∧
     (∫ x in (B.cell : Set V),
       poissonRectangleBubble B (some 2) x * (gradient (B.interpolate u) x) 0) +
     (∫ x in (T.cell : Set V),
       poissonRectangleBubble T (some 0) x * (gradient (T.interpolate u) x) 0) = 0) ↔
      ∃ c : ℝ, (∀ k, u (B.vertex k) = c) ∧ (∀ k, u (T.vertex k) = c) := by
  rw [q2q1CenterPressureRows_eq_physical B u, q2q1CenterPressureRows_eq_physical T u,
    q2q1HorizontalPairMidpointPressureRow_eq_physical B T hleft hright u,
    q2q1CenterPressureRows_mulVec_eq_zero_iff B.width_pos B.height_pos,
    q2q1CenterPressureRows_mulVec_eq_zero_iff T.width_pos T.height_pos]
  have hheight : (B.height + T.height) / 9 ≠ 0 :=
    (div_pos (add_pos B.height_pos T.height_pos) (by norm_num)).ne'
  constructor
  · rintro ⟨⟨hb02, hb13⟩, ⟨ht02, ht13⟩, hm⟩
    have hm' := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hheight)
    refine ⟨u (B.vertex 2), ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hb02
      · exact hb13.trans hm'.symm
      · rfl
      · exact hm'.symm
    · intro k
      fin_cases k
      · exact (congrArg u hleft.symm).trans hm'.symm
      · exact congrArg u hright.symm
      · exact ht02.symm.trans ((congrArg u hleft.symm).trans hm'.symm)
      · exact ht13.symm.trans (congrArg u hright.symm)
  · rintro ⟨c, hb, ht⟩
    simp [hb, ht]

/-- The six pressure values in the vertex numbering of Figure 3.7. -/
def q2q1VerticalPairNodalPressure (L R : PoissonRectangle) (u : V → ℝ) : Fin 6 → ℝ :=
  ![u (L.vertex 0), u (L.vertex 1), u (R.vertex 1),
    u (R.vertex 2), u (L.vertex 2), u (L.vertex 3)]

/-- **Equation (3.55)**, including unequal cell widths. The physical common
midpoint row adds the two tangential side-bubble integrals. -/
theorem q2q1VerticalPairMidpointPressureRow_eq_physical (L R : PoissonRectangle)
    (hbottom : L.vertex 1 = R.vertex 0) (htop : L.vertex 2 = R.vertex 3)
    (u : V → ℝ) :
    (∫ x in (L.cell : Set V),
      poissonRectangleBubble L (some 1) x * (gradient (L.interpolate u) x) 1) +
    (∫ x in (R.cell : Set V),
      poissonRectangleBubble R (some 3) x * (gradient (R.interpolate u) x) 1) =
      q2q1VerticalPairMidpointPressureRow L.width R.width
        (q2q1VerticalPairNodalPressure L R u) := by
  rw [q2q1VerticalSidePressureRow_eq_physical L 1 (by decide),
    q2q1VerticalSidePressureRow_eq_physical R 3 (by decide)]
  norm_num [q2q1VerticalPairMidpointPressureRow, q2q1VerticalPairNodalPressure,
    PoissonRectangle.edgeStart,
    PoissonRectangle.edgeEnd, ← hbottom, ← htop, Matrix.cons_val_four]
  ring

/-- The pressure-divergence form of (3.55) on the two fitted cells. -/
theorem q2q1VerticalPairMidpointPressureDivergenceRow_eq_physical (L R : PoissonRectangle)
    (hbottom : L.vertex 1 = R.vertex 0) (htop : L.vertex 2 = R.vertex 3)
    (u : V → ℝ) :
    -(∫ x in (L.cell : Set V), L.interpolate u x *
      (gradient (poissonRectangleBubble L (some 1)) x) 1) +
    -(∫ x in (R.cell : Set V), R.interpolate u x *
      (gradient (poissonRectangleBubble R (some 3)) x) 1) =
      q2q1VerticalPairMidpointPressureRow L.width R.width
        (q2q1VerticalPairNodalPressure L R u) := by
  rw [q2q1Bubble_pressureDivergence_eq_gradient L (some 1) 1
    (fun e he => Option.some.inj he ▸ (by decide : poissonRectangleSideTangent 1 = 1))
    (q2q1RectangleInterpolate_contDiff L u),
    q2q1Bubble_pressureDivergence_eq_gradient R (some 3) 1
      (fun e he => Option.some.inj he ▸ (by decide : poissonRectangleSideTangent 3 = 1))
      (q2q1RectangleInterpolate_contDiff R u)]
  exact q2q1VerticalPairMidpointPressureRow_eq_physical L R hbottom htop u

set_option maxHeartbeats 3000000 in
-- Identify the two physical sets of four nodal values with the six pressure coordinates.
/-- The physical center and shared midpoint tests on two fitted rectangles
have exactly a constant pressure kernel. -/
theorem q2q1VerticalPairPhysicalPressure_kernel (L R : PoissonRectangle)
    (hbottom : L.vertex 1 = R.vertex 0) (htop : L.vertex 2 = R.vertex 3)
    (hheight : L.height = R.height) (u : V → ℝ) :
    ((fun i : Fin 2 => ∫ x in (L.cell : Set V),
      poissonRectangleBubble L none x * (gradient (L.interpolate u) x) i) = 0 ∧
     (fun i : Fin 2 => ∫ x in (R.cell : Set V),
      poissonRectangleBubble R none x * (gradient (R.interpolate u) x) i) = 0 ∧
     (∫ x in (L.cell : Set V),
       poissonRectangleBubble L (some 1) x * (gradient (L.interpolate u) x) 1) +
     (∫ x in (R.cell : Set V),
       poissonRectangleBubble R (some 3) x * (gradient (R.interpolate u) x) 1) = 0) ↔
      ∃ c : ℝ, ∀ k, q2q1VerticalPairNodalPressure L R u k = c := by
  rw [q2q1CenterPressureRows_eq_physical L u,
    q2q1CenterPressureRows_eq_physical R u,
    q2q1VerticalPairMidpointPressureRow_eq_physical L R hbottom htop u]
  let p := q2q1VerticalPairNodalPressure L R u
  have hl : (fun k => u (L.vertex k)) = (![p 0, p 1, p 4, p 5] : Fin 4 → ℝ) := by
    funext k
    fin_cases k <;> rfl
  have hr : (fun k => u (R.vertex k)) = (![p 1, p 2, p 3, p 4] : Fin 4 → ℝ) := by
    funext k
    fin_cases k
    · exact congrArg u hbottom.symm
    · rfl
    · rfl
    · exact congrArg u htop.symm
  rw [hl, hr, ← hheight]
  exact q2q1VerticalPairPressureRows_kernel L.width_pos R.width_pos L.height_pos p

/-- If the two adjacent shared vertices already have the same value, the
physical center tests on an attached third cell force that value at every
vertex of the attached cell. -/
theorem q2q1PhysicalCenter_extend_constant (T : PoissonRectangle) (u : V → ℝ)
    (a : Fin 4) (c : ℝ)
    (hrow : (fun i : Fin 2 => ∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (gradient (T.interpolate u) x) i) = 0)
    (h₀ : u (T.vertex a) = c) (h₁ : u (T.vertex (a + 1)) = c) :
    ∀ k, u (T.vertex k) = c := by
  rw [q2q1CenterPressureRows_eq_physical T u] at hrow
  exact q2q1CenterPressureRows_extend_constant T.width_pos T.height_pos
    (fun k => u (T.vertex k)) a c hrow h₀ h₁

end
end ElmanSilvesterWathen.Chapter03
