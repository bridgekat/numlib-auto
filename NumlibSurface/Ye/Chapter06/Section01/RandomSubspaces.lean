import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Numlib.Topology.Instances.Matrix.UnitaryGroup

/-!
# Ye, §6.1.1. The orthogonally invariant random subspace model

Represent a subspace by its orthogonal projection matrix. The probability
law is obtained by orthogonally conjugating a coordinate projection with
normalized Haar measure.
-/

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Ye

private abbrev OrthogonalMatrices (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private instance (n : ℕ) : CompactSpace (OrthogonalMatrices n) :=
  isCompact_iff_compactSpace.mp (Matrix.isCompact_orthogonalGroup (n := Fin n))

private def orthogonalGroupCompact (n : ℕ) : PositiveCompacts (OrthogonalMatrices n) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

private noncomputable def orthogonalHaar (n : ℕ) : Measure (OrthogonalMatrices n) :=
  Measure.haarMeasure (orthogonalGroupCompact n)

private instance orthogonalHaar_probability (n : ℕ) : IsProbabilityMeasure (orthogonalHaar n) :=
  ⟨Measure.haarMeasure_self⟩

private instance orthogonalHaar_haar (n : ℕ) : (orthogonalHaar n).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private theorem orthogonalHaar_right {n : ℕ} (U : OrthogonalMatrices n) :
    (orthogonalHaar n).map (· * U) = orthogonalHaar n := by
  have hm : Measurable (fun V : OrthogonalMatrices n ↦ V * U) :=
    (continuous_id.mul continuous_const).measurable
  let := (Measure.isProbabilityMeasure_map_iff (μ := orthogonalHaar n) hm.aemeasurable).2
    (orthogonalHaar_probability n)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Orthogonal projection onto the first `d` coordinates. -/
def coordinateProjector (n d : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i.val < d then 1 else 0

/-- Conjugation of a matrix by an orthogonal matrix. -/
def orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U.val * P * U.valᵀ

private theorem continuous_orthogonalConjugation {n : ℕ} :
    Continuous (fun x : OrthogonalMatrices n × Matrix (Fin n) (Fin n) ℝ ↦
      orthogonalConjugation x.1 x.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst).matrix_transpose

private theorem orthogonalConjugation_mul {n : ℕ} (U V : OrthogonalMatrices n)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    orthogonalConjugation (U * V) P = orthogonalConjugation U (orthogonalConjugation V P) := by
  change (U.val * V.val) * P * (U.val * V.val)ᵀ = _
  rw [Matrix.transpose_mul]
  simp only [orthogonalConjugation, mul_assoc]

/-- The orbit of the coordinate projector under orthogonal conjugation. -/
def subspaceProjectorOrbit (n d : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range (fun U : OrthogonalMatrices n ↦ orthogonalConjugation U (coordinateProjector n d))

/-- The rank of the coordinate projection is the number of selected coordinates. -/
theorem rank_coordinateProjector {n d : ℕ} (hd : d ≤ n) :
    (coordinateProjector n d).rank = d := by
  classical
  let w : Fin n → ℝ := fun i ↦ if i.val < d then 1 else 0
  have hw (i : Fin n) : w i ≠ 0 ↔ i.val < d := by
    by_cases hi : i.val < d <;> simp [w, hi]
  let e : {i : Fin n // w i ≠ 0} ≃ Fin d :=
    ⟨fun i ↦ ⟨i.val.val, (hw i.val).1 i.property⟩,
      fun i ↦ ⟨⟨i.val, i.isLt.trans_le hd⟩, (hw _).2 i.isLt⟩,
      fun i ↦ Subtype.ext (Fin.ext rfl), fun i ↦ Fin.ext rfl⟩
  rw [show coordinateProjector n d = Matrix.diagonal w from rfl, Matrix.rank_diagonal,
    Fintype.card_congr e, Fintype.card_fin]

private theorem rank_orthogonalConjugation {n : ℕ} (U : OrthogonalMatrices n)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (orthogonalConjugation U P).rank = P.rank := by
  have hU := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.property
  have hdU : U.val.det ≠ 0 := by
    have h := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  rw [orthogonalConjugation, Matrix.rank_mul_eq_left_of_det_ne_zero U.valᵀ _ (by simpa using hdU),
    Matrix.rank_mul_eq_right_of_det_ne_zero U.val P hdU]

/-- The orbit consists of symmetric idempotent matrices of the specified rank. -/
theorem subspaceProjectorOrbit_properties {n d : ℕ} (hd : d ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ subspaceProjectorOrbit n d) :
    P.IsSymm ∧ P * P = P ∧ P.rank = d := by
  obtain ⟨U, rfl⟩ := hP
  let Q := coordinateProjector n d
  have hQ : Qᵀ = Q := by
    simp [Q, coordinateProjector]
  have hQQ : Q * Q = Q := by
    simp only [Q, coordinateProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i.val < d <;> simp [hi]
  refine ⟨?_, ?_, (rank_orthogonalConjugation U Q).trans (rank_coordinateProjector hd)⟩
  · change (U.val * Q * U.valᵀ)ᵀ = U.val * Q * U.valᵀ
    simp [Matrix.transpose_mul, hQ, mul_assoc]
  · change U.val * Q * U.valᵀ * (U.val * Q * U.valᵀ) = U.val * Q * U.valᵀ
    have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property
    calc
      _ = U.val * (Q * (U.valᵀ * U.val) * Q) * U.valᵀ := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, hQQ]

private theorem orthogonalConjugation_injective {n : ℕ} (U : OrthogonalMatrices n) :
    Function.Injective (orthogonalConjugation U) := by
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property
  have recover (A : Matrix (Fin n) (Fin n) ℝ) :
      U.valᵀ * orthogonalConjugation U A * U.val = A := by
    calc
      _ = (U.valᵀ * U.val) * A * (U.valᵀ * U.val) := by
        simp only [orthogonalConjugation, mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_one]
  intro A B hab
  rw [← recover A, hab, recover B]

private theorem orthogonalConjugation_matrix_mul {n : ℕ} (U : OrthogonalMatrices n)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    orthogonalConjugation U A * orthogonalConjugation U B =
      orthogonalConjugation U (A * B) := by
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property
  calc
    _ = U.val * (A * (U.valᵀ * U.val) * B) * U.valᵀ := by
      simp only [orthogonalConjugation, mul_assoc]
    _ = _ := by rw [orthogonalConjugation, hU, mul_one]

private theorem exists_perm_coordinateSupport {n d : ℕ} (hd : d ≤ n) (w : Fin n → ℝ)
    (hr : (Matrix.diagonal w).rank = d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, w (σ i) ≠ 0 ↔ i.val < d := by
  classical
  let s : Set (Fin n) := {i | i.val < d}
  let e₀ : s ≃ Fin d :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩,
      fun i ↦ ⟨⟨i.val, i.isLt.trans_le hd⟩, i.isLt⟩,
      fun i ↦ Subtype.ext (Fin.ext rfl), fun i ↦ Fin.ext rfl⟩
  let e : s ≃ {i : Fin n // w i ≠ 0} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_congr e₀, Fintype.card_fin, ← Matrix.rank_diagonal, hr])
  let f (i : Fin n) : Fin n := if hi : i ∈ s then (e ⟨i, hi⟩).val else i
  have hf : Set.InjOn f s := by
    intro i hi j hj hij
    have he : (e ⟨i, hi⟩).val = (e ⟨j, hj⟩).val := by
      simpa only [f, dite_eq_left hi, dite_eq_left hj] using hij
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨σ₀, hσ₀⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin n))) (by simp)
    (fun _ _ ↦ Finset.mem_univ _) hf
  let σ : Equiv.Perm (Fin n) :=
    ⟨fun i ↦ (σ₀ i).val, fun i ↦ σ₀.symm ⟨i, Finset.mem_univ i⟩,
      fun i ↦ σ₀.symm_apply_apply i,
      fun i ↦ congrArg Subtype.val (σ₀.apply_symm_apply ⟨i, Finset.mem_univ i⟩)⟩
  have hσ (i : Fin n) (hi : i ∈ s) : σ i = (e ⟨i, hi⟩).val := by
    change (σ₀ i).val = (e ⟨i, hi⟩).val
    simpa only [f, dite_eq_left hi] using hσ₀ i hi
  refine ⟨σ, fun i ↦ ⟨?_, ?_⟩⟩
  · intro hi
    let j := e.symm ⟨σ i, hi⟩
    have hj : σ j.val = σ i := by
      rw [hσ j.val j.property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨σ i, hi⟩)
    exact σ.injective hj ▸ j.property
  · intro hi
    rw [hσ i hi]
    exact (e ⟨i, hi⟩).property

private theorem diagonal_in_subspaceProjectorOrbit {n d : ℕ} (hd : d ≤ n) (w : Fin n → ℝ)
    (hr : (Matrix.diagonal w).rank = d) (hw : ∀ i, w i = 0 ∨ w i = 1) :
    Matrix.diagonal w ∈ subspaceProjectorOrbit n d := by
  obtain ⟨σ, hσ⟩ := exists_perm_coordinateSupport hd w hr
  let V : OrthogonalMatrices n := ⟨(σ⁻¹).permMatrix ℝ, by
    apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel,
      Matrix.permMatrix_one]⟩
  refine ⟨V, Matrix.mulVec_injective (funext fun x ↦ ?_)⟩
  change ((σ⁻¹).permMatrix ℝ * coordinateProjector n d *
    ((σ⁻¹).permMatrix ℝ)ᵀ) *ᵥ x = Matrix.diagonal w *ᵥ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.transpose_permMatrix, inv_inv]
  simp only [Matrix.permMatrix_mulVec, coordinateProjector]
  funext i
  simp only [Function.comp_apply, Matrix.mulVec_diagonal]
  have hi : w i ≠ 0 ↔ (σ⁻¹ i).val < d := by simpa using hσ (σ⁻¹ i)
  have ha : (if (σ⁻¹ i).val < d then (1 : ℝ) else 0) = w i := by
    by_cases hj : (σ⁻¹ i).val < d
    · exact (ite_eq_left hj).trans ((hw i).resolve_left (hi.2 hj)).symm
    · exact (ite_eq_right hj).trans (not_ne_iff.mp (mt hi.1 hj)).symm
  rw [ha]
  simp

/-- Every symmetric idempotent matrix with the prescribed rank is an
orthogonal conjugate of the coordinate projector. -/
theorem mem_subspaceProjectorOrbit_iff {n d : ℕ} (hd : d ≤ n)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    P ∈ subspaceProjectorOrbit n d ↔ P.IsSymm ∧ P * P = P ∧ P.rank = d := by
  refine ⟨subspaceProjectorOrbit_properties hd, ?_⟩
  rintro ⟨hP, hPP, hr⟩
  let hHermitian : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP
  let U : OrthogonalMatrices n := hHermitian.eigenvectorUnitary
  let w := hHermitian.eigenvalues
  have hdiag : P = orthogonalConjugation U (Matrix.diagonal w) := by
    simpa only [w, U, orthogonalConjugation, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hHermitian.spectral_theorem
  have hrw : (Matrix.diagonal w).rank = d := by
    rw [hdiag, rank_orthogonalConjugation] at hr
    exact hr
  have hIdem : Matrix.diagonal w * Matrix.diagonal w = Matrix.diagonal w := by
    apply orthogonalConjugation_injective U
    rw [← orthogonalConjugation_matrix_mul, ← hdiag, hPP]
  have hw (i : Fin n) : w i = 0 ∨ w i = 1 := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i i) hIdem
    rw [Matrix.diagonal_mul_diagonal] at h
    simp only [Matrix.diagonal_apply_eq] at h
    exact (mul_eq_zero.mp (show w i * (w i - 1) = 0 by linarith)).imp id sub_eq_zero.mp
  obtain ⟨V, hV⟩ := diagonal_in_subspaceProjectorOrbit hd w hrw hw
  have hV' : orthogonalConjugation V (coordinateProjector n d) = Matrix.diagonal w := hV
  refine ⟨U * V, ?_⟩
  change orthogonalConjugation (U * V) (coordinateProjector n d) = P
  rw [orthogonalConjugation_mul, hV', ← hdiag]

/-- Assumption 6.1. The law is a probability supported on the coordinate
projector orbit and invariant under orthogonal conjugation. -/
def assumption_6_1 {n : ℕ} (d : ℕ) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  d ≤ n ∧ IsProbabilityMeasure μ ∧ (∀ᵐ P ∂μ, P ∈ subspaceProjectorOrbit n d) ∧
    ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, μ.map (orthogonalConjugation U) = μ

/-- The law in Assumption 6.1 is supported on symmetric idempotents of rank `d`. -/
theorem assumption_6_1_ae_projector {n d : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} (h : assumption_6_1 d μ) :
    ∀ᵐ P ∂μ, P.IsSymm ∧ P * P = P ∧ P.rank = d :=
  h.2.2.1.mono (fun _ hP ↦ subspaceProjectorOrbit_properties h.1 hP)

/-- The random subspace law obtained from normalized Haar measure. -/
noncomputable def randomSubspaceLaw (n d : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (orthogonalHaar n).map (fun U ↦ orthogonalConjugation U (coordinateProjector n d))

private theorem continuous_coordinateProjectorOrbit (n d : ℕ) :
    Continuous (fun U : OrthogonalMatrices n ↦
      orthogonalConjugation U (coordinateProjector n d)) :=
  continuous_orthogonalConjugation.comp (continuous_id.prodMk continuous_const)

/-- The orbit representing the Grassmannian is compact. -/
theorem isCompact_subspaceProjectorOrbit (n d : ℕ) : IsCompact (subspaceProjectorOrbit n d) :=
  isCompact_range (continuous_coordinateProjectorOrbit n d)

/-- The Haar pushforward is an orthogonally invariant probability on the orbit. -/
theorem randomSubspaceLaw_assumption_6_1 {n d : ℕ} (hd : d ≤ n) :
    assumption_6_1 d (randomSubspaceLaw n d) := by
  let f := fun U : OrthogonalMatrices n ↦ orthogonalConjugation U (coordinateProjector n d)
  have hf : Measurable f := (continuous_coordinateProjectorOrbit n d).measurable
  refine ⟨hd, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    (orthogonalHaar_probability n), ?_, ?_⟩
  · change ∀ᵐ P ∂(orthogonalHaar n).map f, P ∈ subspaceProjectorOrbit n d
    exact (ae_map_iff hf.aemeasurable
      (isCompact_subspaceProjectorOrbit n d).isClosed.measurableSet).2
      (Filter.Eventually.of_forall (fun U ↦ Set.mem_range_self U))
  · intro U
    have hU : Measurable (orthogonalConjugation U) :=
      (continuous_orthogonalConjugation.comp (continuous_const.prodMk continuous_id)).measurable
    change ((orthogonalHaar n).map f).map (orthogonalConjugation U) = (orthogonalHaar n).map f
    rw [Measure.map_map hU hf]
    have he : orthogonalConjugation U ∘ f = f ∘ (U * ·) :=
      funext fun V ↦ (orthogonalConjugation_mul U V _).symm
    have hm : Measurable (fun V : OrthogonalMatrices n ↦ U * V) :=
      (continuous_const.mul continuous_id).measurable
    rw [he, ← Measure.map_map hf hm]
    rw [(measurePreserving_mul_left (orthogonalHaar n) U).map_eq]

/-- The invariant probability on the Grassmannian is unique. -/
theorem assumption_6_1_eq_randomSubspaceLaw {n d : ℕ}
    {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} (h : assumption_6_1 d μ) :
    μ = randomSubspaceLaw n d := by
  obtain ⟨_, hμ, hAE, hInv⟩ := h
  let := hμ
  ext s hs
  let g : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  let L := fun (U : OrthogonalMatrices n) (P : Matrix (Fin n) (Fin n) ℝ) ↦
    g (orthogonalConjugation U P)
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hL : Measurable (Function.uncurry L) :=
    hg.comp continuous_orthogonalConjugation.measurable
  have hleft (U : OrthogonalMatrices n) : (∫⁻ P, L U P ∂μ) = μ s := by
    have hU : Measurable (orthogonalConjugation U) :=
      (continuous_orthogonalConjugation.comp (continuous_const.prodMk continuous_id)).measurable
    change (∫⁻ P, g (orthogonalConjugation U P) ∂μ) = μ s
    rw [← lintegral_map hg hU, hInv U, lintegral_indicator_one hs]
  have hright : ∀ᵐ P ∂μ,
      (∫⁻ U, L U P ∂orthogonalHaar n) = randomSubspaceLaw n d s := by
    filter_upwards [hAE] with P hP
    obtain ⟨V, rfl⟩ := hP
    let f := fun U : OrthogonalMatrices n ↦ orthogonalConjugation U (coordinateProjector n d)
    have hf : Measurable f := (continuous_coordinateProjectorOrbit n d).measurable
    have hV : Measurable (· * V : OrthogonalMatrices n → OrthogonalMatrices n) :=
      (continuous_id.mul continuous_const).measurable
    change (∫⁻ U, g (orthogonalConjugation U
        (orthogonalConjugation V (coordinateProjector n d))) ∂orthogonalHaar n) =
      randomSubspaceLaw n d s
    simp_rw [← orthogonalConjugation_mul]
    change (∫⁻ U, (g ∘ f) (U * V) ∂orthogonalHaar n) = randomSubspaceLaw n d s
    rw [← lintegral_map (hg.comp hf) hV, orthogonalHaar_right]
    change (∫⁻ U, g (f U) ∂orthogonalHaar n) = randomSubspaceLaw n d s
    rw [← lintegral_map hg hf]
    exact lintegral_indicator_one hs
  calc
    μ s = ∫⁻ U, ∫⁻ P, L U P ∂μ ∂orthogonalHaar n := by simp_rw [hleft]; simp
    _ = ∫⁻ P, ∫⁻ U, L U P ∂orthogonalHaar n ∂μ :=
      lintegral_lintegral_swap hL.aemeasurable
    _ = randomSubspaceLaw n d s := by rw [lintegral_congr_ae hright]; simp

end Ye
