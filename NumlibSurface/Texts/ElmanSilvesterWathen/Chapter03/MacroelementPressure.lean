/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure

/-!
# Elman, Silvester and Wathen, Chapter 3: Rectangular macroelement pressure stabilization

Fine-cell mean pressures give the coefficients of the physical $P_0$ space. The pressure jump form
uses the normalized arclength integrals on the internal whole sides. On each connected reference
macroelement, it controls the fluctuation about the area-weighted mean. This material accompanies
Chapter 3 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- An oriented whole-side description of a macroelement partition.
Each internal side of a macroelement appears once. The partner incidence
identifies the second cell across that physical side. -/
structure StokesRectangleMacroelementPartition where
  owner : I → J
  internal : J → Finset (I × Fin 4)
  isInterior : ∀ j, ∀ e ∈ internal j, ¬ poissonRectangleIsBoundarySide M R e
  owner_left : ∀ j, ∀ e ∈ internal j, owner e.1 = j
  owner_right : ∀ j e (he : e ∈ internal j),
    owner (poissonRectanglePartner M R e (isInterior j e he)).1 = j
  other_orientation_excluded : ∀ j e (he : e ∈ internal j),
    poissonRectanglePartner M R e (isInterior j e he) ∉ internal j
  covers_internal : ∀ e (he : ¬ poissonRectangleIsBoundarySide M R e),
    owner e.1 = owner (poissonRectanglePartner M R e he).1 →
      e ∈ internal (owner e.1) ∨ poissonRectanglePartner M R e he ∈ internal (owner e.1)

variable {M R} (A : StokesRectangleMacroelementPartition (J := J) M R)

variable [Fintype I] [Fintype J]

/-- The fine cells belonging to a macroelement. -/
def stokesRectangleMacroelementCells (j : J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => A.owner i = j

/-- The mean fine-cell area within a macroelement, as used in (3.84). -/
def stokesRectangleMacroelementMeanArea (j : J) : ℝ :=
  (∑ i ∈ stokesRectangleMacroelementCells A j, (M.cells i).width * (M.cells i).height) /
    (stokesRectangleMacroelementCells A j).card

/-- The oriented jump of piecewise constant pressure across an internal side. -/
def stokesRectanglePZeroJump (p : I → ℝ) (j : J) (e : ↥(A.internal j)) : ℝ :=
  p e.val.1 - p (poissonRectanglePartner M R e.val (A.isInterior j e.val e.property)).1

/-- **Equations (3.84) and (3.131)** of [elman2014finite]. The rectangular
piecewise constant jump form uses one interior incidence per physical
side and the mean fine-cell area for each macroelement. -/
def stokesRectangleMacroelementJump (β : ℝ) (p q : I → ℝ) : ℝ := by
  classical
  exact β * ∑ j, stokesRectangleMacroelementMeanArea A j *
    ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A p j e * stokesRectanglePZeroJump A q j e

/-- The coefficient form is precisely the sum of normalized arclength
pairings on the actual whole-side measures. -/
theorem stokesRectangleMacroelementJump_eq_integrals (β : ℝ) (p q : I → ℝ) :
    stokesRectangleMacroelementJump A β p q =
      ∑ j, stokesJumpStabilization β (stokesRectangleMacroelementMeanArea A j)
        (fun e : ↥(A.internal j) => poissonRectangleSideMeasure M e.val)
        (fun e _ => stokesRectanglePZeroJump A p j e)
        (fun e _ => stokesRectanglePZeroJump A q j e) := by
  classical
  unfold stokesRectangleMacroelementJump stokesJumpStabilization
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const, smul_eq_mul]
  exact (mul_div_cancel_left₀ _ (poissonRectangleSideMeasure_real_pos M e.val).ne').symm

omit [Fintype J] in
/-- The mean fine-cell area is nonnegative. -/
theorem stokesRectangleMacroelementMeanArea_nonneg (j : J) :
    0 ≤ stokesRectangleMacroelementMeanArea A j := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (M.cells i).width_pos.le (M.cells i).height_pos.le

/-- The jump form is nonnegative on equal pressure arguments. -/
theorem stokesRectangleMacroelementJump_nonneg {β : ℝ} (hβ : 0 ≤ β) (p : I → ℝ) :
    0 ≤ stokesRectangleMacroelementJump A β p p := by
  classical
  unfold stokesRectangleMacroelementJump
  apply mul_nonneg hβ (Finset.sum_nonneg fun j _ => ?_)
  apply mul_nonneg (stokesRectangleMacroelementMeanArea_nonneg A j)
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A pressure that is constant within each macroelement pairs to zero
against every test in the jump form. -/
theorem stokesRectangleMacroelementJump_eq_zero_of_macroconstant (β : ℝ) (c : J → ℝ)
    (q : I → ℝ) : stokesRectangleMacroelementJump A β (c ∘ A.owner) q = 0 := by
  classical
  have hz (j : J) (e : ↥(A.internal j)) :
      stokesRectanglePZeroJump A (c ∘ A.owner) j e = 0 := by
    unfold stokesRectanglePZeroJump
    simp only [Function.comp_apply, A.owner_left j e.val e.property,
      A.owner_right j e.val e.property, sub_self]
  simp only [stokesRectangleMacroelementJump, hz, zero_mul, Finset.sum_const_zero, mul_zero]

section RectangularPZero

open Chapter01
open scoped InnerProductSpace RealInnerProductSpace

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

local notation "P" => StokesPressure Ω

/-- The physical rectangular mesh as a Stokes element partition. -/
def stokesRectangleElementPartition : StokesElementPartition Ω I where
  cell i := (M.cells i).cell
  cell_le := M.cell_le
  cover := M.ae_union
  disjoint := fun _ _ hij => (M.pairwise_disjoint hij).aedisjoint

private theorem stokesRectangleCell_finite (i : I) :
    IsFiniteMeasure (volume.restrict ((M.cells i).cell : Set V)) :=
  isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne

/-- The constant pressure basis function supported on one rectangle. -/
def stokesRectanglePressureBasis (i : I) : P :=
  stokesCellConstantPressure (stokesRectangleElementPartition M) i (stokesRectangleCell_finite M i)

/-- The mean pressure on one physical cell is a bounded linear functional on $L^2$. -/
def stokesRectanglePressureMean (i : I) : P →L[ℝ] ℝ :=
  ((M.cells i).width * (M.cells i).height)⁻¹ • innerSL ℝ (stokesRectanglePressureBasis M i)

/-- The cell pressure basis is represented by the indicator of its fine rectangle. -/
theorem stokesRectanglePressureBasis_ae (i : I) :
    (stokesRectanglePressureBasis M i : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      ((M.cells i).cell : Set V).indicator fun _ => 1 := by
  let : IsFiniteMeasure (volume.restrict ((stokesRectangleElementPartition M).cell i : Set V)) :=
    stokesRectangleCell_finite M i
  exact stokesCellPressureExtension_ae (stokesRectangleElementPartition M) i _ (memLp_const (1 : ℝ))

/-- The rectangular pressure mean integrates over the cell and divides by its area. -/
theorem stokesRectanglePressureMean_apply (p : P) (i : I) :
    stokesRectanglePressureMean M i p =
      (∫ x in ((M.cells i).cell : Set V), p x) / ((M.cells i).width * (M.cells i).height) := by
  unfold stokesRectanglePressureMean
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, L2.inner_eq_integral_mul]
  have hpair : (∫ x, stokesRectanglePressureBasis M i x * p x
      ∂volume.restrict (Ω : Set V)) =
      ∫ x, ((M.cells i).cell : Set V).indicator (fun _ => (1 : ℝ)) x * p x
        ∂volume.restrict (Ω : Set V) :=
    integral_congr_ae ((stokesRectanglePressureBasis_ae M i).mul Filter.EventuallyEq.rfl)
  have hi : (fun x => ((M.cells i).cell : Set V).indicator (fun _ => (1 : ℝ)) x * p x) =
      ((M.cells i).cell : Set V).indicator (fun x => p x) := by
    funext x
    by_cases hx : x ∈ ((M.cells i).cell : Set V) <;> simp [hx]
  rw [hpair, hi, integral_indicator (M.cells i).cell.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (M.cell_le i)]
  exact mul_comm _ _

open Classical in
/-- Cell averaging recovers the coefficient of every constant pressure basis function. -/
theorem stokesRectanglePressureMean_basis (i j : I) :
    stokesRectanglePressureMean M i (stokesRectanglePressureBasis M j) =
      if i = j then 1 else 0 := by
  classical
  rw [stokesRectanglePressureMean_apply]
  have hAE := (stokesRectanglePressureBasis_ae M j).filter_mono
    (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  rw [integral_congr_ae hAE]
  have harea : 0 < (M.cells i).width * (M.cells i).height :=
    mul_pos (M.cells i).width_pos (M.cells i).height_pos
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have h : ((M.cells i).cell : Set V).indicator (fun _ => (1 : ℝ)) =ᵐ[
        volume.restrict ((M.cells i).cell : Set V)] fun _ => 1 :=
      (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
        (fun _ hx => Set.indicator_of_mem hx _)
    rw [integral_congr_ae h, integral_const, smul_eq_mul, mul_one,
      poissonRectangle_measureReal_cell, div_self harea.ne']
  · rw [ite_eq_right hij]
    have h : ((M.cells j).cell : Set V).indicator (fun _ => (1 : ℝ)) =ᵐ[
        volume.restrict ((M.cells i).cell : Set V)] 0 :=
      (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun x hx =>
        Set.indicator_of_notMem (Set.disjoint_left.mp (M.pairwise_disjoint hij) hx) _
    rw [integral_congr_ae h]
    simp only [Pi.zero_apply, integral_zero, zero_div]

variable [Fintype I]

/-- The pressure assembled from fine-cell constants. -/
def stokesRectanglePZeroExpansion : (I → ℝ) →ₗ[ℝ] P :=
  ∑ i, (LinearMap.proj i).smulRight (stokesRectanglePressureBasis M i)

/-- Assemble a coefficient vector from its zero-extended cell pressures. -/
theorem stokesRectanglePZeroExpansion_apply (p : I → ℝ) :
    stokesRectanglePZeroExpansion M p = ∑ i, p i • stokesRectanglePressureBasis M i := by
  simp [stokesRectanglePZeroExpansion, LinearMap.sum_apply]

/-- Mean recovery of the pressure assembled from fine-cell constants. -/
theorem stokesRectanglePZeroExpansion_mean (p : I → ℝ) (i : I) :
    stokesRectanglePressureMean M i (stokesRectanglePZeroExpansion M p) = p i := by
  classical
  rw [stokesRectanglePZeroExpansion_apply, map_sum, Finset.sum_eq_single i]
  · simp [stokesRectanglePressureMean_basis]
  · intro j _ hji
    rw [map_smul, stokesRectanglePressureMean_basis, ite_eq_right hji.symm, smul_zero]
  · simp

/-- The expansion has range equal to the physical discontinuous constant space. -/
theorem stokesRectanglePZeroExpansion_range :
    LinearMap.range (stokesRectanglePZeroExpansion M) =
      stokesCellwisePZero (stokesRectangleElementPartition M) (stokesRectangleCell_finite M) := by
  classical
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    rw [stokesRectanglePZeroExpansion_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · change Submodule.span ℝ (Set.range (stokesRectanglePressureBasis M)) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [stokesRectanglePZeroExpansion_apply, Finset.sum_eq_single i]
    · simp [stokesRectanglePressureBasis]
    · intro j _ hji
      rw [ite_eq_right hji, zero_smul]
    · simp

/-- The pressure expansion is isometric for the coefficient norm weighted
by the physical cell areas. -/
theorem stokesRectanglePZeroExpansion_norm_sq (p : I → ℝ) :
    ‖stokesRectanglePZeroExpansion M p‖ ^ 2 =
      ∑ i, ((M.cells i).width * (M.cells i).height) * p i ^ 2 := by
  let q := stokesRectanglePZeroExpansion M p
  have hc (i : I) :
      ⟪stokesRectanglePressureBasis M i, q⟫_ℝ =
        ((M.cells i).width * (M.cells i).height) * p i := by
    have h := stokesRectanglePZeroExpansion_mean M p i
    let a := (M.cells i).width * (M.cells i).height
    have ha : 0 < a := mul_pos (M.cells i).width_pos (M.cells i).height_pos
    change a⁻¹ * ⟪stokesRectanglePressureBasis M i, q⟫_ℝ = p i at h
    field_simp [ha.ne'] at h
    simpa only [mul_comm] using h
  have hs : ⟪q, q⟫_ℝ =
      ∑ i, p i * ⟪stokesRectanglePressureBasis M i, q⟫_ℝ := by
    have he : q = ∑ i, p i • stokesRectanglePressureBasis M i :=
      stokesRectanglePZeroExpansion_apply M p
    calc
      _ = ⟪∑ i, p i • stokesRectanglePressureBasis M i, q⟫_ℝ :=
        congrArg (fun y => ⟪y, q⟫_ℝ) he
      _ = _ := by simp only [sum_inner, real_inner_smul_left]
  calc
    _ = ⟪q, q⟫_ℝ := (real_inner_self_eq_norm_sq q).symm
    _ = _ := by
      rw [hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]
      ring

end RectangularPZero

section PressureForm

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure Ω

/-- The rectangular jump form on $L^2$ pressures uses the bounded
fine-cell means for its pressure coefficients. -/
def stokesRectangleMacroelementPressureForm (β : ℝ) : P →L[ℝ] P →L[ℝ] ℝ := by
  classical
  exact β • ∑ j, stokesRectangleMacroelementMeanArea A j • ∑ e : ↥(A.internal j),
    let L := stokesRectanglePressureMean M e.val.1 -
      stokesRectanglePressureMean M
        (poissonRectanglePartner M R e.val (A.isInterior j e.val e.property)).1
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp L L

/-- Applying the pressure form amounts to evaluating the jump form on the
two vectors of fine-cell means. -/
theorem stokesRectangleMacroelementPressureForm_apply (β : ℝ) (p q : P) :
    stokesRectangleMacroelementPressureForm A β p q =
      stokesRectangleMacroelementJump A β (fun i => stokesRectanglePressureMean M i p)
        (fun i => stokesRectanglePressureMean M i q) := by
  classical
  simp only [stokesRectangleMacroelementPressureForm, stokesRectangleMacroelementJump,
    stokesRectanglePZeroJump, smul_apply, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, sub_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul]

/-- On assembled cell constants, the $L^2$ form gives exactly the
oriented fine-cell coefficient form. -/
theorem stokesRectangleMacroelementPressureForm_expansion (β : ℝ) (p q : I → ℝ) :
    stokesRectangleMacroelementPressureForm A β (stokesRectanglePZeroExpansion M p)
      (stokesRectanglePZeroExpansion M q) = stokesRectangleMacroelementJump A β p q := by
  rw [stokesRectangleMacroelementPressureForm_apply]
  simp only [stokesRectanglePZeroExpansion_mean]

end PressureForm

section ReferenceCoercivity

variable {K E : Type*} [Fintype K] [Fintype E]

omit [Fintype K] in
private theorem exists_referenceJump_difference_bound [Finite K] (l r : E → K)
    (hconn : ∀ i j : K, Relation.EqvGen (fun i j => ∃ e : E, l e = i ∧ r e = j) i j) :
    ∃ C > (0 : ℝ), ∀ (p : K → ℝ) (i j : K),
      |p i - p j| ≤ C * Real.sqrt (∑ e, (p (l e) - p (r e)) ^ 2) := by
  classical
  let _ := Fintype.ofFinite K
  let J (p : K → ℝ) := ∑ e : E, (p (l e) - p (r e)) ^ 2
  have hpath (i j : K) (hij : Relation.EqvGen (fun i j => ∃ e : E, l e = i ∧ r e = j) i j) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p : K → ℝ, |p i - p j| ≤ c * Real.sqrt (J p) := by
    induction hij with
    | rel i j he =>
      obtain ⟨e, rfl, rfl⟩ := he
      refine ⟨1, zero_le_one, fun p => ?_⟩
      have hs : (p (l e) - p (r e)) ^ 2 ≤ J p :=
        Finset.single_le_sum (fun f _ => sq_nonneg (p (l f) - p (r f))) (Finset.mem_univ e)
      simpa only [Real.sqrt_sq_eq_abs, one_mul] using Real.sqrt_le_sqrt hs
    | refl i =>
      exact ⟨0, le_rfl, fun p => by rw [sub_self, abs_zero, zero_mul]⟩
    | symm i j _ ih =>
      obtain ⟨c, hc, h⟩ := ih
      exact ⟨c, hc, fun p => by rw [abs_sub_comm]; exact h p⟩
    | trans i j k _ _ ih₁ ih₂ =>
      obtain ⟨a, ha, h₁⟩ := ih₁
      obtain ⟨b, hb, h₂⟩ := ih₂
      refine ⟨a + b, add_nonneg ha hb, fun p => ?_⟩
      calc
        _ = |(p i - p j) + (p j - p k)| := by rw [sub_add_sub_cancel]
        _ ≤ |p i - p j| + |p j - p k| := abs_add_le _ _
        _ ≤ (a + b) * Real.sqrt (J p) := by rw [add_mul]; exact add_le_add (h₁ p) (h₂ p)
  choose c hc hbound using fun i j => hpath i j (hconn i j)
  let C := (∑ ij : K × K, c ij.1 ij.2) + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun ij _ => hc ij.1 ij.2) zero_lt_one
  refine ⟨C, hC, fun p i j => (hbound i j p).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Finset.single_le_sum (fun ij _ => hc ij.1 ij.2) (Finset.mem_univ (i, j))).trans
    (le_add_of_nonneg_right zero_le_one)

/-- **Lemma 3.12** of [elman2014finite], for one reference macroelement
class. The orientation and incidence are pulled back to the fixed
connected reference graph. The coefficient norm uses the physical cell
areas and the edge form uses their mean. The constant works for every
positive collection of cell areas. -/
theorem lemma_3_12 [Nonempty K] (l r : E → K)
    (hconn : ∀ i j : K, Relation.EqvGen (fun i j => ∃ e : E, l e = i ∧ r e = j) i j) :
    ∃ γ > (0 : ℝ), ∀ (area p : K → ℝ), (∀ i, 0 < area i) →
      (∑ i, area i * p i) = 0 →
      γ * (∑ i, area i * (p i) ^ 2) ≤ ((∑ i, area i) / (Fintype.card K : ℝ)) *
        ∑ e, (p (l e) - p (r e)) ^ 2 := by
  obtain ⟨C, hC, hRef⟩ := exists_referenceJump_difference_bound l r hconn
  let n : ℝ := Fintype.card K
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.card_pos (α := K))
  have hden : 0 < n * C ^ 2 := mul_pos hn (pow_pos hC _)
  refine ⟨(n * C ^ 2)⁻¹, inv_pos.mpr hden, ?_⟩
  intro area p harea hp
  let a := ∑ i, area i
  let J := ∑ e, (p (l e) - p (r e)) ^ 2
  have ha : 0 < a := Finset.sum_pos (fun i _ => harea i) Finset.univ_nonempty
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (i : K) : |p i| ≤ C * Real.sqrt J := by
    apply (mul_le_mul_iff_right₀ ha).mp
    have he : (∑ j, area j * (p i - p j)) = a * p i := by
      simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, sub_zero]
    calc
      _ = |∑ j, area j * (p i - p j)| := by rw [he, abs_mul, abs_of_pos ha, mul_comm]
      _ ≤ ∑ j, |area j * (p i - p j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, area j * (C * Real.sqrt J) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_pos (harea j)]
        exact mul_le_mul_of_nonneg_left (hRef p i j) (harea j).le
      _ = _ := by rw [← Finset.sum_mul]
  have hs (i : K) : (p i) ^ 2 ≤ C ^ 2 * J := by
    have hsq := (sq_le_sq₀ (abs_nonneg (p i))
      (mul_nonneg hC.le (Real.sqrt_nonneg J))).mpr (h i)
    rwa [sq_abs, mul_pow, Real.sq_sqrt hJ] at hsq
  have hnorm : (∑ i, area i * (p i) ^ 2) ≤ a * (C ^ 2 * J) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (harea i).le
  change (n * C ^ 2)⁻¹ * (∑ i, area i * (p i) ^ 2) ≤ a / n * J
  calc
    _ ≤ (n * C ^ 2)⁻¹ * (a * (C ^ 2 * J)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hden.le)
    _ = _ := by field_simp [hn.ne', hC.ne']

end ReferenceCoercivity

end
end ElmanSilvesterWathen.Chapter03
