/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticCentralCut
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton

/-!
# Ye, Section 8.2.2: Compute a new approximate center

Section 8.2.2 of [ye1997interior] gives an update that moves into the new
halfspace and augments the positive primal multiplier. The extended pair
has an explicit proximity bound before the dual Newton recentering steps.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The inverse scaled slack Gram matrix applied to the new cut normal. -/
noncomputable def centralCutInverseGramNormal (A : Matrix m n ℝ) (s : n → ℝ) (a : m → ℝ) :
    m → ℝ :=
  (A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ)⁻¹ *ᵥ a

/-- The multiplier update before recentering on the augmented system. -/
noncomputable def centralCutTrialDual (A : Matrix m n ℝ) (c : n → ℝ) (y a : m → ℝ) (β : ℝ) :
    m → ℝ :=
  let s := polytopeSlack A c y
  y - (β / cutRadius A s a) • centralCutInverseGramNormal A s a

/-- The multiplier for the homogeneous primal system after adjoining the cut. -/
noncomputable def centralCutTrialPrimal (A : Matrix m n ℝ) (s x : n → ℝ) (a : m → ℝ) (β : ℝ) :
    n ⊕ Unit → ℝ :=
  let t := β / cutRadius A s a
  Sum.elim (x - t • (diagonal (fun i ↦ (s i)⁻¹ ^ 2) *ᵥ (Aᵀ *ᵥ
    centralCutInverseGramNormal A s a))) (fun _ ↦ t)

omit [DecidableEq m] in
private theorem dualGram_posDef {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {s : n → ℝ} (hs : ∀ i, s i ≠ 0) :
    (A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ).PosDef := by
  let D := diagonal (fun i ↦ (s i)⁻¹)
  let B := D * Aᵀ
  have hB : Function.Injective B.mulVec := by
    intro u v hu
    apply hA
    rw [show B = D * Aᵀ from rfl, ← mulVec_mulVec, ← mulVec_mulVec] at hu
    ext i
    have hi := congrFun hu i
    simp only [D, mulVec_diagonal] at hi
    exact mul_left_cancel₀ (inv_ne_zero (hs i)) hi
  have hp := Matrix.PosDef.conjTranspose_mul_self B hB
  rw [conjTranspose_eq_transpose_of_trivial, show B = D * Aᵀ from rfl, transpose_mul,
    transpose_transpose, show Dᵀ = D by simp [D], ← Matrix.mul_assoc,
    Matrix.mul_assoc A D D, show D * D = diagonal (fun i ↦ (s i)⁻¹ ^ 2) by
      simp [D, diagonal_mul_diagonal, pow_two]] at hp
  exact hp

/-- The trial slack and primal updates satisfy the affine equations and give
a normalized cut displacement of norm $\beta$, as in Equation (8.5). -/
theorem centralCutTrial_residual_data {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) {c x : n → ℝ} {y : m → ℝ}
    (hx : A *ᵥ x = 0) (hy : y ∈ strictAnalyticPolytope A c)
    {a : m → ℝ} (ha : a ≠ 0) {β : ℝ} (hβ : 0 < β) :
    let s := polytopeSlack A c y
    let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
    let c' := centralCutRightHandSide c (Matrix.replicateCol Unit a) y
    let x' := centralCutTrialPrimal A s x a β
    let s' := polytopeSlack A' c' (centralCutTrialDual A c y a β)
    let d := (β / cutRadius A s a) • centralCutInverseGramNormal A s a
    let p : n → ℝ := fun i ↦ (Aᵀ *ᵥ d) i / s i
    (A' *ᵥ x' = 0) ∧
      ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ = β ∧
      (∀ i, s' (.inl i) = s i * (1 + p i)) ∧
      (∀ i, x' (.inl i) = (x i * s i - p i) / s i) ∧
      x' (.inr ()) = β / cutRadius A s a ∧ s' (.inr ()) = β * cutRadius A s a := by
  dsimp only
  let s := polytopeSlack A c y
  let r := cutRadius A s a
  let G := A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ
  let w := centralCutInverseGramNormal A s a
  let d := (β / r) • w
  let p : n → ℝ := fun i ↦ (Aᵀ *ᵥ d) i / s i
  let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
  let x' := centralCutTrialPrimal A s x a β
  let s' := polytopeSlack A' (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)
    (centralCutTrialDual A c y a β)
  change (A' *ᵥ x' = 0) ∧ ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ = β ∧
    (∀ i, s' (.inl i) = s i * (1 + p i)) ∧
    (∀ i, x' (.inl i) = (x i * s i - p i) / s i) ∧
    x' (.inr ()) = β / r ∧ s' (.inr ()) = β * r
  have hs (i : n) : 0 < s i := hy i
  have hG := dualGram_posDef hA (fun i ↦ (hs i).ne')
  have hGw : G *ᵥ w = a := mulVec_nonsing_inv_mulVec hG.isUnit a
  have hr : 0 < r := cutRadius_pos hA (fun i ↦ (hs i).ne') ha
  have hr_sq : r ^ 2 = a ⬝ᵥ w := by
    exact Real.sq_sqrt (by simpa only [star_trivial] using
      hG.inv.posSemidef.dotProduct_mulVec_nonneg a)
  have hp_sq : p ⬝ᵥ p = β ^ 2 := by
    have he : p ⬝ᵥ p = d ⬝ᵥ (G *ᵥ d) := by
      change p ⬝ᵥ p = d ⬝ᵥ ((A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ) *ᵥ d)
      rw [← mulVec_mulVec, ← mulVec_mulVec,
        ← dotProduct_transpose_mulVec A (diagonal (fun i ↦ (s i)⁻¹ ^ 2) *ᵥ (Aᵀ *ᵥ d)) d]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [mulVec_diagonal]
      dsimp only [p]
      ring
    rw [he, show d = (β / r) • w from rfl, mulVec_smul, hGw, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, dotProduct_comm w a, ← hr_sq]
    field_simp [hr.ne']
  have hn : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ = β := by
    apply (sq_eq_sq₀ (norm_nonneg _) hβ.le).mp
    rwa [← Matrix.dotProduct_self_eq_norm_sq]
  refine ⟨?_, hn, ?_, ?_, rfl, ?_⟩
  · change Matrix.fromCols A (Matrix.replicateCol Unit a) *ᵥ
      Sum.elim (x - (β / r) • (diagonal (fun i ↦ (s i)⁻¹ ^ 2) *ᵥ (Aᵀ *ᵥ w)))
        (fun _ ↦ β / r) = 0
    rw [fromCols_mulVec_sumElim, mulVec_sub, hx, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hGw]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · intro i
    change polytopeSlack A' (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)
      (y - d) (.inl i) = s i * (1 + p i)
    rw [polytopeSlack_centralCut_inl, polytopeSlack, mulVec_sub]
    calc
      _ = s i + (Aᵀ *ᵥ d) i := by simp only [s, polytopeSlack, Pi.sub_apply]; ring
      _ = _ := by
        dsimp only [p]
        field_simp [(hs i).ne']
  · intro i
    change x i - (β / r) * (diagonal (fun i ↦ (s i)⁻¹ ^ 2) *ᵥ (Aᵀ *ᵥ w)) i =
      (x i * s i - p i) / s i
    rw [mulVec_diagonal]
    simp only [p, d, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [(hs i).ne', hr.ne']
  · change polytopeSlack A' (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)
      (y - d) (.inr ()) = β * r
    rw [polytopeSlack_centralCut_inr, show (Matrix.replicateCol Unit a).col () = a from rfl,
      show y - (y - d) = d by abel, show d = (β / r) • w from rfl, dotProduct_smul,
      smul_eq_mul,
      ← hr_sq]
    field_simp [hr.ne']

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem norm_cutTrial_residual (e p : n → ℝ) {β η : ℝ}
    (hβ : 0 < β) (he : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ n)‖ ≤ η)
    (hp : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ = β) :
    ‖(WithLp.toLp 2 (Sum.elim (fun i ↦ e i - p i ^ 2 + e i * p i) (fun _ ↦ β ^ 2 - 1)) :
      EuclideanSpace ℝ (n ⊕ Unit))‖ ≤ η + Real.sqrt (β ^ 4 + (1 - β ^ 2) ^ 2) + η * β := by
  let E : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim e 0)
  let P : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim (fun i ↦ p i ^ 2)
    (fun _ ↦ 1 - β ^ 2))
  let X : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim (fun i ↦ e i * p i) 0)
  have hE : ‖E‖ ≤ η := by
    have hη := (norm_nonneg _).trans he
    apply (sq_le_sq₀ (norm_nonneg _) hη).mp
    have hs := (sq_le_sq₀ (norm_nonneg _) hη).mpr he
    rw [PiLp.norm_sq_eq_of_L2] at hs ⊢
    simpa only [E, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] using hs
  have hpSq : ∑ i, p i ^ 2 = β ^ 2 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hp
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h
  have hP : ‖P‖ ≤ Real.sqrt (β ^ 4 + (1 - β ^ 2) ^ 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
    apply add_le_add_left
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (p i))
    rw [hpSq] at h
    simpa only [← pow_mul] using h
  have hX : ‖X‖ ≤ η * β := by
    have hη := (norm_nonneg _).trans he
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη hβ.le)).mp
    have hESq := (sq_le_sq₀ (norm_nonneg _) hη).mpr he
    rw [PiLp.norm_sq_eq_of_L2] at hESq ⊢
    simp only [X, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
      Real.norm_eq_abs, sq_abs] at hESq ⊢
    rw [mul_pow]
    calc
      _ ≤ ∑ i, e i ^ 2 * β ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := PiLp.norm_apply_le (WithLp.toLp 2 p : EuclideanSpace ℝ n) i
        rw [hp] at hi
        change |p i| ≤ β at hi
        have hi2 := (sq_le_sq₀ (abs_nonneg _) hβ.le).mpr hi
        rw [sq_abs] at hi2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hi2 (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hESq (sq_nonneg _)
  have hr : (WithLp.toLp 2
      (Sum.elim (fun i ↦ e i - p i ^ 2 + e i * p i) (fun _ ↦ β ^ 2 - 1)) :
      EuclideanSpace ℝ (n ⊕ Unit)) = E - P + X := by
    ext i
    cases i with
    | inl i => rfl
    | inr i =>
      change β ^ 2 - 1 = 0 - (1 - β ^ 2) + 0
      ring
  rw [hr]
  exact (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le E P) _).trans
    (add_le_add (add_le_add hE hP) hX))

/-- **Section 8.2.2** of [ye1997interior]. The cut update gives a positive
primal and dual trial pair with the stated proximity bound before recentering. -/
theorem centralCutTrial_pos_proximity {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {c x : n → ℝ} {y : m → ℝ} (hx : A *ᵥ x = 0) (hy : y ∈ strictAnalyticPolytope A c)
    {a : m → ℝ} (ha : a ≠ 0) {β η : ℝ} (hβ : 0 < β) (hpos : 0 < 1 - η - β)
    (hprox : primalDualCenterProximity x (polytopeSlack A c y) ≤ η) :
    let s := polytopeSlack A c y
    let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
    let c' := centralCutRightHandSide c (Matrix.replicateCol Unit a) y
    let y' := centralCutTrialDual A c y a β
    let x' := centralCutTrialPrimal A s x a β
    x' ∈ primalAnalyticCone A' ∧ y' ∈ strictAnalyticPolytope A' c' ∧
      primalDualCenterProximity x' (polytopeSlack A' c' y') ≤
        η + Real.sqrt (β ^ 4 + (1 - β ^ 2) ^ 2) + η * β := by
  dsimp only
  let s := polytopeSlack A c y
  let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
  let c' := centralCutRightHandSide c (Matrix.replicateCol Unit a) y
  let y' := centralCutTrialDual A c y a β
  let x' := centralCutTrialPrimal A s x a β
  let s' := polytopeSlack A' c' y'
  let r := cutRadius A s a
  let d := (β / r) • centralCutInverseGramNormal A s a
  let p : n → ℝ := fun i ↦ (Aᵀ *ᵥ d) i / s i
  let e : n → ℝ := fun i ↦ x i * s i - 1
  have hs (i : n) : 0 < s i := hy i
  have hr : 0 < r := cutRadius_pos hA (fun i ↦ (hs i).ne') ha
  obtain ⟨hker, hp, hsOld, hxOld, hxNew, hsNew⟩ := centralCutTrial_residual_data hA hx hy ha hβ
  change ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ = β at hp
  change (∀ i, s' (.inl i) = s i * (1 + p i)) at hsOld
  change (∀ i, x' (.inl i) = (x i * s i - p i) / s i) at hxOld
  change x' (.inr ()) = β / r at hxNew
  change s' (.inr ()) = β * r at hsNew
  have he : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ n)‖ ≤ η := hprox
  have hη := (norm_nonneg _).trans he
  have hpcoord (i : n) : |p i| ≤ β := hp ▸ PiLp.norm_apply_le
    (WithLp.toLp 2 p : EuclideanSpace ℝ n) i
  have hecoord (i : n) : |e i| ≤ η := (PiLp.norm_apply_le
    (WithLp.toLp 2 e : EuclideanSpace ℝ n) i).trans he
  refine ⟨⟨hker, ?_⟩, mem_strictAnalyticPolytope.mpr ?_, ?_⟩
  · change ∀ i, 0 < x' i
    rintro (i | ⟨⟩)
    · rw [hxOld]
      apply div_pos _ (hs i)
      have ha := (abs_le.mp (hecoord i)).1
      have hb := (abs_le.mp (hpcoord i)).2
      dsimp only [e] at ha
      linarith only [ha, hb, hpos]
    · rw [hxNew]
      exact div_pos hβ hr
  · change ∀ i, 0 < s' i
    rintro (i | ⟨⟩)
    · rw [hsOld]
      apply mul_pos (hs i)
      have hb := (abs_le.mp (hpcoord i)).1
      linarith only [hη, hb, hpos]
    · rw [hsNew]
      exact mul_pos hβ hr
  · change primalDualCenterProximity x' s' ≤ _
    have hres : (fun i ↦ x' i * s' i - 1) =
        Sum.elim (fun i ↦ e i - p i ^ 2 + e i * p i) (fun _ ↦ β ^ 2 - 1) := by
      funext i
      rcases i with i | ⟨⟩
      · rw [hxOld, hsOld]
        dsimp only [Sum.elim_inl, e]
        field_simp [(hs i).ne']
        ring
      · rw [hxNew, hsNew]
        dsimp only [Sum.elim_inr]
        field_simp [hr.ne']
    rw [primalDualCenterProximity, hres]
    exact norm_cutTrial_residual e p hβ he hp

/-- The four dual Newton steps prescribed after the cut update with
$eta=1/sqrt{2}$ and proximity tolerance $1/100$. -/
noncomputable def centralCutRecenterDual (A : Matrix m n ℝ) (c : n → ℝ) (y a : m → ℝ) : m → ℝ :=
  dualAnalyticNewtonRun (Matrix.fromCols A (Matrix.replicateCol Unit a))
    (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)
    (centralCutTrialDual A c y a (1 / Real.sqrt 2)) 4

/-- **Section 8.2.2** of [ye1997interior]. Four full dual Newton steps after
the scaled cut update restore the tolerance $1/100$ for the augmented system. -/
theorem centralCutRecenterDual_spec {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {c x : n → ℝ} {y : m → ℝ} (hx : A *ᵥ x = 0) (hy : y ∈ strictAnalyticPolytope A c)
    {a : m → ℝ} (ha : a ≠ 0)
    (hprox : primalDualCenterProximity x (polytopeSlack A c y) ≤ 1 / 100) :
    let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
    let c' := centralCutRightHandSide c (Matrix.replicateCol Unit a) y
    let y' := centralCutRecenterDual A c y a
    let s' := polytopeSlack A' c' y'
    let x' := dualCenterPrimalFit A' s'
    x' ∈ primalAnalyticCone A' ∧ y' ∈ strictAnalyticPolytope A' c' ∧
      primalDualCenterProximity x' s' ≤ 1 / 100 := by
  let β := 1 / Real.sqrt 2
  let A' := Matrix.fromCols A (Matrix.replicateCol Unit a)
  let c' := centralCutRightHandSide c (Matrix.replicateCol Unit a) y
  let y₀ := centralCutTrialDual A c y a β
  let s₀ := polytopeSlack A' c' y₀
  have hβ : 0 < β := by positivity
  have hβsq : β ^ 2 = 1 / 2 := by
    unfold β
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hβle : β ≤ 71 / 100 := by
    apply (sq_le_sq₀ hβ.le (by norm_num)).mp
    rw [hβsq]
    norm_num
  have h001 : 0 < 1 - (1 / 100 : ℝ) - β := by linarith only [hβle]
  obtain ⟨hx₀, hy₀, hprox₀⟩ := centralCutTrial_pos_proximity hA hx hy ha hβ h001 hprox
  have hroot : Real.sqrt (β ^ 4 + (1 - β ^ 2) ^ 2) = β := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hβ.le).mp
    rw [Real.sq_sqrt (by positivity), show β ^ 4 = (β ^ 2) ^ 2 by ring, hβsq]
    norm_num
  rw [hroot] at hprox₀
  have hAinj : Function.Injective A'ᵀ.mulVec := by
    intro u v huv
    apply hA
    funext i
    exact congrFun huv (.inl i)
  have hArow : LinearIndependent ℝ A' := Matrix.vecMul_injective_iff.mp (fun u v huv ↦ by
    apply hAinj
    rw [← Matrix.vecMul_transpose A'ᵀ u, ← Matrix.vecMul_transpose A'ᵀ v,
      transpose_transpose]
    exact huv)
  have hzero : dualCenterProximity A' s₀ ≤ 73 / 100 :=
    (dualCenterProximity_le_primalDualCenterProximity A' hArow hy₀ hx₀.1).trans
      (hprox₀.trans (by linarith only [hβle]))
  have hsmall : dualCenterProximity A' s₀ < 1 :=
    hzero.trans_lt (by norm_num)
  have hnewt := dualAnalyticNewtonRun_proximity_le A' hArow hy₀ hsmall 4
  let y' := centralCutRecenterDual A c y a
  let s' := polytopeSlack A' c' y'
  let x' := dualCenterPrimalFit A' s'
  have hy' : y' ∈ strictAnalyticPolytope A' c' := hnewt.1
  have hnear : dualCenterProximity A' s' ≤ 1 / 100 :=
    hnewt.2.trans ((pow_le_pow_left₀ (norm_nonneg _) hzero (2 ^ 4)).trans (by norm_num))
  change x' ∈ primalAnalyticCone A' ∧ y' ∈ strictAnalyticPolytope A' c' ∧
    primalDualCenterProximity x' s' ≤ 1 / 100
  exact ⟨⟨dualCenterPrimalFit_mulVec_eq_zero A' hArow hy',
    dualCenterPrimalFit_pos A' hy' (hnear.trans_lt (by norm_num))⟩, hy', hnear⟩

end Ye
