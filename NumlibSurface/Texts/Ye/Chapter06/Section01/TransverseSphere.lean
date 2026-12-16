/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section01.OrthogonalSphere
import NumlibSurface.Texts.Ye.Chapter06.Section01.ProjectionGeometry

/-!
# Ye, Section 6.1.2: The uniform transverse direction of a random projection

This module proves the second part of Lemma 6.4 of [ye1997interior]. For $0 < d < n$ and any
orthogonal frame $F = [g, H]$, the direction $v$ of the transverse component $H^T p$ of the
projection $p$ of $2g$ is uniformly distributed on the unit sphere of $\mathbb{R}^{n-1}$, because
rotations fixing $g$ preserve the law of the random subspace.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Ye

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private def axisVec {k : ℕ} : Fin (k + 1) → ℝ := Fin.cons 1 0
private def axis {k : ℕ} : E (k + 1) := WithLp.toLp 2 axisVec

private theorem axis_norm {k : ℕ} : ‖(axis : E (k + 1))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp [axis, axisVec, Fin.sum_univ_succ]

private theorem stdGaussian_ae_coord_ne_zero {n : ℕ} (i : Fin n) :
    ∀ᵐ x ∂stdGaussian (E n), x i ≠ 0 := by
  let ev : E n → ℝ := fun x ↦ x i
  have he : Measurable ev := by fun_prop
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  have hmap : (stdGaussian (E n)).map ev = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map he hto]
    exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
  have hz : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
    (gaussianReal_absolutelyContinuous 0 (by norm_num)) (by simp)
  apply ae_iff.2
  simp only [not_ne_iff]
  change stdGaussian (E n) (ev ⁻¹' {0}) = 0
  rw [← Measure.map_apply he (measurableSet_singleton (0 : ℝ)), hmap, hz]

private theorem coordinateSphereMass_ratio_ae_mem_Ioo {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    ∀ᵐ x ∂stdGaussian (E n), coordinateSphereMass d x / ‖x‖ ^ 2 ∈ Ioo 0 1 := by
  let i : Fin n := ⟨0, hd.trans hdn⟩
  let j : Fin n := ⟨d, hdn⟩
  filter_upwards [stdGaussian_ae_coord_ne_zero i, stdGaussian_ae_coord_ne_zero j] with x hi hj
  let s := coordinateSphereMass d x
  let t := ∑ l : Fin n, if l.val < d then 0 else x l ^ 2
  have hs : 0 < s := by
    apply lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    unfold s coordinateSphereMass
    simpa [i, hd] using
      (Finset.single_le_sum (f := fun l : Fin n ↦ if l.val < d then x l ^ 2 else 0)
        (fun l _ ↦ by split <;> positivity) (Finset.mem_univ i))
  have ht : 0 < t := by
    apply lt_of_lt_of_le (sq_pos_of_ne_zero hj)
    unfold t
    simpa [j] using
      (Finset.single_le_sum (f := fun l : Fin n ↦ if l.val < d then 0 else x l ^ 2)
        (fun l _ ↦ by split <;> positivity) (Finset.mem_univ j))
  have hst : s + t = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold s coordinateSphereMass t
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by split <;> simp_all
  have hnorm : 0 < ‖x‖ ^ 2 := by linarith
  exact ⟨div_pos hs hnorm, (div_lt_one hnorm).2 (by linarith)⟩

/-- In positive rank and codimension, the endpoints of the axial mass have
probability zero. -/
theorem assumption_6_1_ae_projectorAxialMass_mem_Ioo {n d : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} (hμ : assumption_6_1 d μ)
    (hd : 0 < d) (hdn : d < n) (g : E n) (hg : ‖g‖ = 1) :
    ∀ᵐ P ∂μ, projectorAxialMass g P ∈ Ioo 0 1 := by
  have hm : Measurable (projectorAxialMass g) := by unfold projectorAxialMass; fun_prop
  have hr : Measurable (fun x : E n ↦ coordinateSphereMass d x / ‖x‖ ^ 2) :=
    (measurable_coordinateSphereMass d).div (measurable_norm.pow_const 2)
  have hS : MeasurableSet {a : ℝ | a ∈ Ioo 0 1} := measurableSet_Ioo
  apply (ae_map_iff hm.aemeasurable hS).mp
  rw [assumption_6_1_map_projectorAxialMass_gaussianRatio hμ g hg]
  exact (ae_map_iff hr.aemeasurable hS).2 (coordinateSphereMass_ratio_ae_mem_Ioo hd hdn)

private def liftMatrix {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases (motive := fun _ ↦ Fin (k + 1) → ℝ)
    axisVec (fun l ↦ Fin.cons 0 (V l)) i

private theorem liftMatrix_mulVec {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin (k + 1) → ℝ) :
    liftMatrix V *ᵥ x = Fin.cons (x 0) (V *ᵥ Fin.tail x) := by
  ext i
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · simp [liftMatrix, axisVec, mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [liftMatrix, axisVec, mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

private theorem liftMatrix_transpose {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) :
    (liftMatrix V)ᵀ = liftMatrix Vᵀ := by
  ext i j
  refine Fin.cases ?_ (fun l ↦ ?_) i <;> refine Fin.cases ?_ (fun r ↦ ?_) j <;>
    simp [liftMatrix, axisVec, transpose_apply]

private def liftOrthogonal {k : ℕ} (V : O k) : O (k + 1) :=
  ⟨liftMatrix V.val, by
    have hV := (Matrix.mem_orthogonalGroup_iff _ _).mp V.property
    apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
    rw [liftMatrix_transpose]
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, liftMatrix_mulVec, liftMatrix_mulVec, one_mulVec]
    simp only [Fin.cons_zero, Fin.tail_cons, Matrix.mulVec_mulVec, hV, one_mulVec]
    exact Fin.cons_self_tail x⟩

private theorem axisVec_dot {k : ℕ} (x : Fin (k + 1) → ℝ) :
    axisVec ⬝ᵥ x = x 0 := by
  simp [dotProduct, axisVec, Fin.sum_univ_succ]

private noncomputable def transverseRaw {k : ℕ} (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    E k := WithLp.toLp 2 (Fin.tail (P *ᵥ axisVec))

private theorem measurable_transverseRaw {k : ℕ} :
    Measurable (transverseRaw : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → E k) := by
  unfold transverseRaw Fin.tail
  fun_prop

private theorem transverseRaw_conjugation {k : ℕ} (V : O k)
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    transverseRaw (orthogonalConjugation (liftOrthogonal V) P) =
      orthogonalVectorAction V (transverseRaw P) := by
  have hfix : liftMatrix V.valᵀ *ᵥ (axisVec : Fin (k + 1) → ℝ) = axisVec := by
    rw [liftMatrix_mulVec]
    simp [axisVec]
  change WithLp.toLp 2 (Fin.tail ((liftMatrix V.val * P * (liftMatrix V.val)ᵀ) *ᵥ axisVec)) =
    WithLp.toLp 2 (V.val *ᵥ Fin.tail (P *ᵥ axisVec))
  rw [← mulVec_mulVec, liftMatrix_transpose, hfix, ← mulVec_mulVec, liftMatrix_mulVec,
    Fin.tail_cons]

private theorem transverseRaw_ae_ne_zero {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < k + 1) :
    ∀ᵐ P ∂μ, transverseRaw P ≠ 0 := by
  filter_upwards [assumption_6_1_ae_projector hμ,
    assumption_6_1_ae_projectorAxialMass_mem_Ioo hμ hd hdn axis axis_norm] with P hP ha
  rcases hP with ⟨hs, hid, _⟩
  let x := P *ᵥ (axisVec : Fin (k + 1) → ℝ)
  change (axisVec ⬝ᵥ x) ∈ Ioo 0 1 at ha
  rw [axisVec_dot] at ha
  intro hz
  have ht : Fin.tail x = 0 := WithLp.toLp_injective 2 hz
  have hx : x = x 0 • axisVec := by
    ext i
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · simp [axisVec]
    · simpa [axisVec, Fin.tail] using congrFun ht l
  have hi : P *ᵥ x = x := by dsimp [x]; rw [mulVec_mulVec, hid]
  rw [hx, mulVec_smul] at hi
  change x 0 • x = x 0 • axisVec at hi
  have he := congrFun hi 0
  simp [axisVec] at he
  rcases ha with ⟨hpos, hlt⟩
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

private noncomputable def axisTransverseDirection {k : ℕ}
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : E k :=
  gaussianUnitDirection (transverseRaw P)

private theorem measurable_axisTransverseDirection {k : ℕ} :
    Measurable (axisTransverseDirection : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → E k) :=
  measurable_gaussianUnitDirection.comp measurable_transverseRaw

private theorem axisTransverseDirection_conjugation {k : ℕ} (V : O k)
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    axisTransverseDirection (orthogonalConjugation (liftOrthogonal V) P) =
      orthogonalVectorAction V (axisTransverseDirection P) := by
  rw [axisTransverseDirection, transverseRaw_conjugation, axisTransverseDirection]
  simp [orthogonalVectorAction_eq_isometry, gaussianUnitDirection]

private theorem map_axisTransverseDirection {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < k + 1) :
    μ.map axisTransverseDirection = gaussianSphereLaw k := by
  let ν := μ.map axisTransverseDirection
  have : IsProbabilityMeasure μ := hμ.2.1
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_axisTransverseDirection.aemeasurable).2
      inferInstance
  have hν (V : O k) : ν.map (orthogonalVectorAction V) = ν := by
    have hV : Measurable (orthogonalVectorAction V) :=
      (continuous_orthogonalVectorAction.comp (continuous_const.prodMk continuous_id)).measurable
    have hC : Measurable (orthogonalConjugation (liftOrthogonal V)) := by
      unfold orthogonalConjugation
      fun_prop
    change (μ.map axisTransverseDirection).map (orthogonalVectorAction V) =
      μ.map axisTransverseDirection
    rw [Measure.map_map hV measurable_axisTransverseDirection]
    have he : orthogonalVectorAction V ∘ axisTransverseDirection =
        axisTransverseDirection ∘ orthogonalConjugation (liftOrthogonal V) :=
      funext fun P ↦ (axisTransverseDirection_conjugation V P).symm
    rw [he, ← Measure.map_map measurable_axisTransverseDirection hC, hμ.2.2.2]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let base : E (j + 1) := axis
  have hbase : ‖base‖ = 1 := axis_norm
  have hOrbit : ∀ᵐ v ∂ν, v ∈ range (fun V ↦ orthogonalVectorAction V base) := by
    have hS : MeasurableSet {v : E (j + 1) | ‖v‖ = 1} :=
      continuous_norm.measurable (measurableSet_singleton (1 : ℝ))
    have hn : ∀ᵐ v ∂ν, ‖v‖ = 1 := by
      change ∀ᵐ v ∂μ.map axisTransverseDirection, ‖v‖ = 1
      apply (ae_map_iff measurable_axisTransverseDirection.aemeasurable hS).2
      filter_upwards [transverseRaw_ae_ne_zero hμ hd hdn] with P hP
      simp [axisTransverseDirection, gaussianUnitDirection, norm_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP)]
    filter_upwards [hn] with v hv
    exact exists_orthogonalVectorAction_of_norm_eq base v (hbase.trans hv.symm)
  let : SecondCountableTopology (Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin (j + 1) → Fin (j + 1) → ℝ))
  exact (invariantProbability_eq_map_of_orbit (orthogonalHaarProbability (j + 1)) ν
    orthogonalVectorAction base continuous_orthogonalVectorAction.measurable
    orthogonalVectorAction_mul (fun V ↦ (continuous_id.mul continuous_const).measurable)
    orthogonalHaarProbability_map_mul_right hν hOrbit).trans
    (orthogonalHaarProbability_map_unitVector base hbase)

/-- The first column of an orthogonal frame `F = (g,H)`, in Euclidean coordinates. -/
noncomputable def projectionFrameAxis {k : ℕ} (F : O (k + 1)) : E (k + 1) :=
  orthogonalVectorAction F axis

/-- The direction of the tail coordinates of `Fᵀ P g`. These are the
transverse coordinates of the projection of `2g`, up to a common factor. -/
noncomputable def projectionFrameDirection {k : ℕ} (F : O (k + 1))
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : E k :=
  axisTransverseDirection (orthogonalConjugation F⁻¹ P)

/-- The frame direction is a measurable function of the projector. -/
theorem measurable_projectionFrameDirection {k : ℕ} (F : O (k + 1)) :
    Measurable (projectionFrameDirection F) := by
  apply measurable_axisTransverseDirection.comp
  unfold orthogonalConjugation
  fun_prop

/-- The transverse-direction marginal of Lemma 6.4 in any frame with first
column `g` is uniform on the unit sphere. -/
theorem lemma_6_4_transverse_uniform {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < k + 1) (F : O (k + 1)) :
    μ.map (projectionFrameDirection F) = gaussianSphereLaw k := by
  have hC : Measurable (orthogonalConjugation F⁻¹) := by unfold orthogonalConjugation; fun_prop
  change μ.map (axisTransverseDirection ∘ orthogonalConjugation F⁻¹) = gaussianSphereLaw k
  rw [← Measure.map_map measurable_axisTransverseDirection hC, hμ.2.2.2]
  exact map_axisTransverseDirection hμ hd hdn

/-- The last columns of the orthogonal frame `F = (g,H)`. -/
def projectionFrameComplement {k : ℕ} (F : O (k + 1)) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  F.val.submatrix id Fin.succ

private theorem projectionFrameComplement_mulVec {k : ℕ} (F : O (k + 1)) (v : Fin k → ℝ) :
    projectionFrameComplement F *ᵥ v = F.val *ᵥ Fin.cons 0 v := by
  ext i
  simp [projectionFrameComplement, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The first column of an orthogonal frame is a unit vector. -/
theorem projectionFrameAxis_norm {k : ℕ} (F : O (k + 1)) :
    ‖projectionFrameAxis F‖ = 1 := by
  rw [projectionFrameAxis, orthogonalVectorAction_eq_isometry, LinearIsometryEquiv.norm_map]
  exact axis_norm

/-- Any unit vector can be used as the first column of the frame. -/
theorem exists_projectionFrameAxis_eq {k : ℕ} (g : E (k + 1)) (hg : ‖g‖ = 1) :
    ∃ F : O (k + 1), projectionFrameAxis F = g :=
  exists_orthogonalVectorAction_of_norm_eq axis g (axis_norm.trans hg.symm)

/-- The scalar in the beta law is the normalized axial mass. -/
theorem projectionAngle_axialMass {n : ℕ} (g : E n) (P : Matrix (Fin n) (Fin n) ℝ) :
    (1 + projectionAngle (WithLp.ofLp g) (P *ᵥ ((2 : ℝ) • WithLp.ofLp g))) / 2 =
      projectorAxialMass g P := by
  rw [projectionAngle, mulVec_smul, dotProduct_smul, smul_eq_mul, projectorAxialMass]
  ring

/-- Almost surely the frame coordinates realize the decomposition (6.1),
including the radius and the normalized transverse direction. -/
theorem lemma_6_4_projectionFrame_decomposition {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)}
    (hμ : assumption_6_1 d μ) (hd : 0 < d) (hdn : d < k + 1) (F : O (k + 1)) :
    ∀ᵐ P ∂μ,
      let g := WithLp.ofLp (projectionFrameAxis F)
      let p := P *ᵥ ((2 : ℝ) • g)
      let ζ := projectionAngle g p
      let η := Real.sqrt (1 - ζ ^ 2)
      let v := projectionFrameDirection F P
      ‖v‖ = 1 ∧ p = (1 + ζ) • g + η • (projectionFrameComplement F *ᵥ WithLp.ofLp v) := by
  let C := orthogonalConjugation F⁻¹
  have hC : Measurable C := by unfold C orthogonalConjugation; fun_prop
  have hCZ : MeasurableSet {P | transverseRaw P ≠ (0 : E k)} :=
    measurable_transverseRaw (measurableSet_singleton _).compl
  have hCN : ∀ᵐ P ∂μ, transverseRaw (C P) ≠ 0 := by
    apply (ae_map_iff hC.aemeasurable hCZ).mp
    rw [show μ.map C = μ from hμ.2.2.2 F⁻¹]
    exact transverseRaw_ae_ne_zero hμ hd hdn
  filter_upwards [assumption_6_1_ae_projector hμ, hCN] with P hP hNZ
  obtain ⟨hPS, hPI, _⟩ := hP
  dsimp only
  let g := WithLp.ofLp (projectionFrameAxis F)
  let p := P *ᵥ ((2 : ℝ) • g)
  let u := C P *ᵥ (axisVec : Fin (k + 1) → ℝ)
  let w := transverseRaw (C P)
  let H := projectionFrameComplement F
  let ζ := projectionAngle g p
  let v := gaussianUnitDirection w
  change ‖v‖ = 1 ∧ p = (1 + ζ) • g + Real.sqrt (1 - ζ ^ 2) • (H *ᵥ WithLp.ofLp v)
  have hww : 0 < ‖w‖ := norm_pos_iff.mpr hNZ
  have hv : ‖v‖ = 1 := by
    simp [v, gaussianUnitDirection, norm_smul, inv_mul_cancel₀ hww.ne']
  have hg : g ⬝ᵥ g = 1 := by
    rw [Matrix.dotProduct_self_eq_norm_sq]
    change ‖projectionFrameAxis F‖ ^ 2 = 1
    rw [projectionFrameAxis_norm, one_pow]
  have hF := (Matrix.mem_orthogonalGroup_iff _ _).mp F.property
  have hFt := (Matrix.mem_orthogonalGroup_iff' _ _).mp F.property
  have hFu : F.val *ᵥ u = P *ᵥ g := by
    change F.val *ᵥ ((F.valᵀ * P * F.val) *ᵥ axisVec) = P *ᵥ (F.val *ᵥ axisVec)
    simp only [mulVec_mulVec, ← mul_assoc, hF, one_mul]
  have hz : 1 + ζ = 2 * u 0 := by
    have hdot : g ⬝ᵥ p = 2 * u 0 := by
      change (F.val *ᵥ axisVec) ⬝ᵥ (P *ᵥ ((2 : ℝ) • g)) = _
      rw [mulVec_smul, dotProduct_smul, ← hFu, ← dotProduct_transpose_mulVec,
        mulVec_mulVec, hFt, one_mulVec, dotProduct_comm u axisVec, axisVec_dot]
      rfl
    dsimp [ζ, projectionAngle]
    linarith
  have hu : u = u 0 • axisVec + Fin.cons 0 (Fin.tail u) := by
    ext i
    refine Fin.cases ?_ (fun l ↦ ?_) i <;> simp [axisVec, Fin.tail]
  have hHw : H *ᵥ WithLp.ofLp w = F.val *ᵥ Fin.cons 0 (Fin.tail u) :=
    projectionFrameComplement_mulVec F _
  have hp : p = (1 + ζ) • g + (2 : ℝ) • (H *ᵥ WithLp.ofLp w) := by
    calc
      p = (2 : ℝ) • (F.val *ᵥ u) := by rw [hFu]; exact mulVec_smul _ _ _
      _ = (1 + ζ) • g + (2 : ℝ) • (H *ᵥ WithLp.ofLp w) := by
        conv_lhs => rw [hu]
        rw [mulVec_add, mulVec_smul, ← hHw, smul_add, smul_smul, hz]
        rfl
  have hH_norm : ‖(WithLp.toLp 2 (H *ᵥ WithLp.ofLp w) : E (k + 1))‖ = ‖w‖ := by
    rw [hHw]
    change ‖orthogonalVectorAction F (WithLp.toLp 2 (Fin.cons 0 (Fin.tail u)))‖ = ‖w‖
    rw [orthogonalVectorAction_eq_isometry, LinearIsometryEquiv.norm_map,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [w, transverseRaw, u, Fin.tail]
  have hspec := (projectionTransverse_spec hg
    (show p + ((2 : ℝ) • g - p) = (2 : ℝ) • g by abel)
    (projector_split_orthogonal hPS hPI ((2 : ℝ) • g))).2
  have htrans : projectionTransverse g p = (2 : ℝ) • (H *ᵥ WithLp.ofLp w) := by
    change p - (1 + ζ) • g = _
    conv_lhs => rw [hp]
    abel
  rw [htrans, Matrix.dotProduct_self_eq_norm_sq] at hspec
  change ‖(2 : ℝ) • (WithLp.toLp 2 (H *ᵥ WithLp.ofLp w) : E (k + 1))‖ ^ 2 =
    1 - ζ ^ 2 at hspec
  rw [norm_smul, hH_norm, show ‖(2 : ℝ)‖ = 2 by norm_num] at hspec
  have hη : Real.sqrt (1 - ζ ^ 2) = 2 * ‖w‖ := by
    rw [← hspec, Real.sqrt_sq (by positivity)]
  refine ⟨hv, ?_⟩
  rw [hp, hη]
  congr 1
  change (2 : ℝ) • (H *ᵥ WithLp.ofLp w) =
    (2 * ‖w‖) • (H *ᵥ (‖w‖⁻¹ • WithLp.ofLp w))
  rw [mulVec_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hww.ne', mul_one]

end Ye
