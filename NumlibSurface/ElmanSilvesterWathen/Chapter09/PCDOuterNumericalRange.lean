/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Eigen.NumericalRange
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterOseenKrylov

/-!
# A weighted numerical range for the outer Oseen PCD operator

An extra fixed pressure residual weight controls the remaining lower
block after the viscous and mass scaling. The estimate is for the
complex numerical range of the full right-preconditioned saddle matrix.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The viscous and mass residual scaling with the pressure component
multiplied by $a/16$, where $a$ is the Stokes Schur lower bound. -/
def pcdOuterNumericalRangeScaling (F₀ : Matrix n n ℝ) (P₀ : Matrix m m ℝ) (a : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks 1 0 0 ((a / 16) • (1 : Matrix m m ℝ)) * pcdOuterResidualScaling F₀ P₀

/-- The extra residual weight is invertible for a positive Schur lower bound. -/
theorem pcdOuterNumericalRangeScaling_isUnit {F₀ : Matrix n n ℝ} {P₀ : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) {a : ℝ} (ha : 0 < a) :
    IsUnit (pcdOuterNumericalRangeScaling F₀ P₀ a) := by
  unfold pcdOuterNumericalRangeScaling
  exact (isUnit_fromBlocks_zero₂₁.mpr
    ⟨isUnit_one, (Matrix.PosDef.one.smul (by positivity : 0 < a / 16)).isUnit⟩).mul
    (pcdOuterResidualScaling_isUnit hF₀ hP₀)

private theorem numericalRange_re_lower {A : Matrix n n ℝ} {a : ℝ}
    (hA : ∀ u : n → ℝ, a * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) {ζ : ℂ}
    (hζ : ζ ∈ (complexify A).toEuclideanLin.numericalRange) : a ≤ ζ.re := by
  obtain ⟨z, hz, rfl⟩ := LinearMap.mem_numericalRange.mp hζ
  let u : n → ℝ := fun i => (z i).re
  let v : n → ℝ := fun i => (z i).im
  have hself : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hden : u ⬝ᵥ u + v ⬝ᵥ v = ‖z‖ ^ 2 := by
    have h := re_star_dotProduct_complexify_mulVec (1 : Matrix n n ℝ) (WithLp.ofLp z)
    rw [complexify_one, one_mulVec, dotProduct_comm (star (WithLp.ofLp z)),
      ← EuclideanSpace.inner_eq_star_dotProduct, hself,
      Complex.ofReal_re, one_mulVec, one_mulVec] at h
    exact h.symm
  rw [hself, Complex.div_ofReal_re, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm (complexify A *ᵥ WithLp.ofLp z), re_star_dotProduct_complexify_mulVec,
    ← hden, mul_add]
  exact add_le_add (hA u) (hA v)

omit [DecidableEq m] in
private theorem abs_dotProduct_mulVec_le (D : Matrix m n ℝ) (u : n → ℝ) (p : m → ℝ) :
    |p ⬝ᵥ (D *ᵥ u)| ≤ ‖D‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 p‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 p : EuclideanSpace ℝ m)
    (D.toEuclideanLin (WithLp.toLp 2 u))
  rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_apply_le D _) (norm_nonneg _))

omit [DecidableEq n] in
private theorem real_dotProduct_self_eq (u : n → ℝ) :
    u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_toLp_toLp_real] using
    real_inner_self_eq_norm_sq (WithLp.toLp 2 u : EuclideanSpace ℝ n)

omit [DecidableEq m] in
private theorem fromBlocks_reweighted_quadratic (G : Matrix m n ℝ) (H : Matrix m m ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hG : ‖G‖ ≤ 4)
    (hH : ∀ p : m → ℝ, a / 2 * (p ⬝ᵥ p) ≤ p ⬝ᵥ (H *ᵥ p))
    (x : n ⊕ m → ℝ) :
    a / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (fromBlocks 1 0 ((a / 16) • G) H *ᵥ x) := by
  let u := x ∘ Sum.inl
  let p := x ∘ Sum.inr
  let α := ‖WithLp.toLp 2 u‖
  let β := ‖WithLp.toLp 2 p‖
  have hx : x = Sum.elim u p := by funext i; cases i <;> rfl
  have hself : x ⬝ᵥ x = α ^ 2 + β ^ 2 := by
    rw [hx, sumElim_dotProduct_sumElim, real_dotProduct_self_eq, real_dotProduct_self_eq]
  have hcross : -(a / 4 * (α ^ 2 + β ^ 2)) ≤
      p ⬝ᵥ (((a / 16) • G) *ᵥ u) := by
    have h := abs_dotProduct_mulVec_le ((a / 16) • G) u p
    have hscale : ‖(a / 16) • G‖ ≤ a / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring)
    have hquad : α * β ≤ α ^ 2 + β ^ 2 := by
      nlinarith only [sq_nonneg (α - β), sq_nonneg α, sq_nonneg β]
    apply neg_le_of_abs_le
    calc
      _ ≤ ‖(a / 16) • G‖ * α * β := h
      _ ≤ (a / 4) * α * β := by gcongr
      _ ≤ (a / 4) * (α ^ 2 + β ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hquad (by positivity)
  have hvel : a / 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ u :=
    mul_le_of_le_one_left (by rw [real_dotProduct_self_eq]; positivity) (by linarith)
  rw [hself, hx, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    one_mulVec, zero_mulVec, add_zero, sumElim_dotProduct_sumElim, dotProduct_add]
  have hp := hH p
  rw [real_dotProduct_self_eq] at hvel hp
  change a / 2 * α ^ 2 ≤ α ^ 2 at hvel
  change a / 2 * β ^ 2 ≤ p ⬝ᵥ (H *ᵥ p) at hp
  rw [real_dotProduct_self_eq]
  change a / 4 * (α ^ 2 + β ^ 2) ≤ α ^ 2 + (_ + _)
  nlinarith only [hvel, hp, hcross]

omit [DecidableEq n] in
private theorem pressure_quadratic_of_perturbation (D : Matrix m n ℝ) (H : Matrix m m ℝ)
    {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : δ ≤ (1 - √(1 - a / 2)) / 8)
    (hD : ∀ p : m → ℝ, a * (p ⬝ᵥ p) ≤ p ⬝ᵥ ((D * Dᵀ) *ᵥ p))
    (hd : ‖H - D * Dᵀ‖ ≤ 8 * δ) (p : m → ℝ) :
    a / 2 * (p ⬝ᵥ p) ≤ p ⬝ᵥ (H *ᵥ p) := by
  have ht : 0 ≤ 1 - a / 2 := by linarith
  have hs : 1 - a / 2 ≤ √(1 - a / 2) := by
    apply (sq_le_sq₀ ht (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ht]
    nlinarith only [mul_nonneg ht (show 0 ≤ a / 2 by positivity)]
  have hsmall : 8 * δ ≤ a / 2 := by linarith
  have h := abs_dotProduct_mulVec_le (H - D * Dᵀ) p p
  rw [mul_assoc, ← pow_two, ← real_dotProduct_self_eq] at h
  have he := neg_le_of_abs_le (h.trans (mul_le_mul_of_nonneg_right (hd.trans hsmall)
    (by rw [real_dotProduct_self_eq]; positivity)))
  rw [sub_mulVec, dotProduct_sub] at he
  linarith only [he, hD p]

private theorem reweightedBlock_eq (W : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (D : Matrix m n ℝ) (H : Matrix m m ℝ) {L : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (h : W * L * W⁻¹ = fromBlocks 1 0 D H) {t : ℝ} (ht : 0 < t) :
    let R := fromBlocks (1 : Matrix n n ℝ) 0 0 (t • (1 : Matrix m m ℝ))
    (R * W) * L * (R * W)⁻¹ = fromBlocks 1 0 (t • D) H := by
  intro R
  have hi : (t • (1 : Matrix m m ℝ))⁻¹ = t⁻¹ • (1 : Matrix m m ℝ)⁻¹ :=
    Matrix.inv_smul' (1 : Matrix m m ℝ) (Units.mk0 t ht.ne')
      ((isUnit_iff_isUnit_det _).mp isUnit_one)
  have hR : R⁻¹ = fromBlocks (1 : Matrix n n ℝ) 0 0 (t⁻¹ • (1 : Matrix m m ℝ)) := by
    change (fromBlocks (1 : Matrix n n ℝ) 0 0 (t • (1 : Matrix m m ℝ)))⁻¹ = _
    rw [inv_fromBlocks_diag_of_isUnit isUnit_one (Matrix.PosDef.one.smul ht).isUnit, hi,
      inv_one, inv_one]
  calc
    _ = R * (W * L * W⁻¹) * R⁻¹ := by
      rw [Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, hR]
      dsimp only [R]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.ne']

set_option maxHeartbeats 2500000 in
-- The extra pressure weight only changes the lower off-diagonal block.
/-- The exact reweighted right saddle matrix has its usual pressure block
and a lower coupling scaled by $a/16$. -/
theorem pcdOuterOseen_weightedBlock_eq {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (hF : IsUnit F) (hP : IsUnit P)
    (B : Matrix m n ℝ) {a : ℝ} (ha : 0 < a) :
    let K := navierStokesSystemMatrix F B 0
    let M := navierStokesBlockTriangular F B P
    let W := pcdOuterNumericalRangeScaling F₀ P₀ a
    let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
    let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
    let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
    W * (K * M⁻¹) * W⁻¹ = fromBlocks 1 0 ((a / 16) • (D * G)) (D * G * Dᵀ * R) :=
  reweightedBlock_eq _ _ _ (pcdOuterOseen_right_scaled hF₀ hP₀ hF hP B) (by positivity)

set_option maxHeartbeats 4200000 in
-- Apply the real block estimate in the reweighted actual right coordinates.
/-- The real quadratic form of the full right-preconditioned saddle matrix
has coercivity $a/4$ in the additional pressure residual weight. -/
theorem pcdOuterOseen_weightedQuadratic {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (B : Matrix m n ℝ)
    {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : δ ≤ (1 - √(1 - a / 2)) / 8)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P₀ *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P₀ *ᵥ p)))
    (hE : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ)
    (hGM : PCDOseenOuterGMRESBound F₀ F B P₀ P a δ) :
    let K := navierStokesSystemMatrix F B 0
    let M := navierStokesBlockTriangular F B P
    let W := pcdOuterNumericalRangeScaling F₀ P₀ a
    ∀ x, a / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W * (K * M⁻¹) * W⁻¹) *ᵥ x) := by
  intro K M W x
  let D := Chapter03.stokesWhitenedDivergence F₀ B P₀
  let G := CFC.sqrt F₀ * F⁻¹ * CFC.sqrt F₀
  let R := CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀
  let H := D * G * Dᵀ * R
  rcases hGM with ⟨hF, hP, _, _, _, _, _, _, hdiff, _, _⟩
  have hδhalf : δ ≤ 1 / 2 := by linarith only [hδ, Real.sqrt_nonneg (1 - a / 2)]
  have hG : ‖G‖ ≤ 2 := pcdOuterNormalizedVelocityInverse_norm_le hF₀ hδhalf hE
  have hGram := pcdOuter_normalizedSchurBounds hF₀ hP₀ B hB
  have hD0 := (pcdOuter_gram_contract_bounds D ha₁ hGram).2
  have hD : ‖D‖ ≤ 2 :=
    (l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (Real.sqrt_nonneg _) hD0).trans (by norm_num)
  have hDG : ‖D * G‖ ≤ 4 :=
    (l2_opNorm_mul _ _).trans
      ((mul_le_mul hD hG (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hH : ∀ p : m → ℝ, a / 2 * (p ⬝ᵥ p) ≤ p ⬝ᵥ (H *ᵥ p) :=
    pressure_quadratic_of_perturbation D H ha ha₁ hδ (fun p => (hGram p).1) hdiff
  have hscale : W * (K * M⁻¹) * W⁻¹ = fromBlocks 1 0 ((a / 16) • (D * G)) H :=
    pcdOuterOseen_weightedBlock_eq hF₀ hP₀ hF hP B ha
  rw [hscale]
  exact fromBlocks_reweighted_quadratic (D * G) H ha.le ha₁ hDG hH x

/-- With the additional pressure scaling, the full right-preconditioned
saddle numerical range lies in the half-plane $operatorname{Re} zge a/4$. -/
theorem pcdOuterOseen_weightedNumericalRange {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (B : Matrix m n ℝ)
    {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : δ ≤ (1 - √(1 - a / 2)) / 8)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P₀ *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P₀ *ᵥ p)))
    (hE : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ)
    (hGM : PCDOseenOuterGMRESBound F₀ F B P₀ P a δ) :
    let K := navierStokesSystemMatrix F B 0
    let M := navierStokesBlockTriangular F B P
    let W := pcdOuterNumericalRangeScaling F₀ P₀ a
    ∀ ζ ∈ (complexify (W * (K * M⁻¹) * W⁻¹)).toEuclideanLin.numericalRange, a / 4 ≤ ζ.re := by
  intro K M W ζ hζ
  exact numericalRange_re_lower (pcdOuterOseen_weightedQuadratic hF₀ hP₀ B ha ha₁ hδ hB hE hGM) hζ

/-- The exact weighted Schur and saddle GMRES bounds, together with the
full saddle numerical-range bound in the additional pressure weight. -/
def PCDOseenOuterWeightedBounds (F₀ F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (P₀ P : Matrix m m ℝ) (a δ : ℝ) : Prop :=
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterNumericalRangeScaling F₀ P₀ a
  PCDOseenOuterGMRESBound F₀ F B P₀ P a δ ∧ IsUnit W ∧
    ∀ ζ ∈ (complexify (W * (K * M⁻¹) * W⁻¹)).toEuclideanLin.numericalRange, a / 4 ≤ ζ.re

/-- The same viscous Rayleigh and small-wind estimates certify both
weighted outer GMRES and the full saddle numerical range. -/
theorem pcdOseenOuterWeightedBounds_of_rayleigh {F₀ F : Matrix n n ℝ} {P₀ P : Matrix m m ℝ}
    (hF₀ : F₀.PosDef) (hP₀ : P₀.PosDef) (hP : IsUnit P) (B : Matrix m n ℝ)
    {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : δ ≤ (1 - √(1 - a / 2)) / 8)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P₀ *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P₀ *ᵥ p)))
    (hE : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ)
    (hR : ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ δ) :
    PCDOseenOuterWeightedBounds F₀ F B P₀ P a δ := by
  have hGM := pcdOseenOuterGMRESBound_of_rayleigh hF₀ hP₀ hP B ha ha₁ hδ hB hE hR
  exact ⟨hGM, pcdOuterNumericalRangeScaling_isUnit hF₀ hP₀ ha,
    pcdOuterOseen_weightedNumericalRange hF₀ hP₀ B ha ha₁ hδ hB hE hGM⟩

/-- Physical inputs shared by exact and inexact weighted Oseen PCD bounds. -/
structure PCDOseenOuterInputs (F₀ F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (P₀ P : Matrix m m ℝ) (a δ : ℝ) : Prop where
  viscous_posDef : F₀.PosDef
  mass_posDef : P₀.PosDef
  pressure_isUnit : IsUnit P
  lower_pos : 0 < a
  lower_le_one : a ≤ 1
  wind_small : δ ≤ (1 - √(1 - a / 2)) / 8
  schur_rayleigh : ∀ p : m → ℝ,
    a * (p ⬝ᵥ (P₀ *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F₀ B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P₀ *ᵥ p))
  momentum_defect : ‖(CFC.sqrt F₀)⁻¹ * F * (CFC.sqrt F₀)⁻¹ - 1‖ ≤ δ
  pressure_defect : ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ δ

/-- The exact weighted bounds follow from the shared physical inputs. -/
theorem PCDOseenOuterInputs.weightedBounds {F₀ F : Matrix n n ℝ} {B : Matrix m n ℝ}
    {P₀ P : Matrix m m ℝ} {a δ : ℝ} (h : PCDOseenOuterInputs F₀ F B P₀ P a δ) :
    PCDOseenOuterWeightedBounds F₀ F B P₀ P a δ :=
  pcdOseenOuterWeightedBounds_of_rayleigh h.viscous_posDef h.mass_posDef h.pressure_isUnit B
    h.lower_pos h.lower_le_one h.wind_small h.schur_rayleigh h.momentum_defect h.pressure_defect

end
end ElmanSilvesterWathen.Chapter09
