/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedSquareSchurDivergence
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Eigen.Inertia
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianEnvelopeTents

/-! # Quadratic order of the least positive enclosed-square pressure eigenvalue -/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter02 Matrix

local notation "P[" n "]" => Fin (n + 1) × Fin (n + 1)
local notation "V[" n "]" => (_ : Fin 2) × (Fin n × Fin n)

private theorem squareStencil_quadratic_le (n : ℕ) (x : Fin n × Fin n → ℝ) :
    x ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ x) ≤ 4 * (x ⬝ᵥ x) := by
  let K := poissonSquareQ1Stencil n
  have hK := poissonSquareQ1Stencil_posDef n
  have hLin := hK.isSymmetricCoercive_toEuclideanLin
  have hbd : (K.toEuclideanLin).IsSymmetricBoundedBy 0 4 := by
    refine (hLin.isSymmetric.isSymmetricBoundedBy_iff_forall_hasEigenvalue 0 4).mpr
      (fun μ hμ => ⟨(hLin.re_pos_of_hasEigenvalue hμ).le, ?_⟩)
    have he : Module.End.HasEigenvalue K.mulVecLin μ := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum]
      change μ ∈ spectrum ℝ K.toLin'
      rw [Matrix.spectrum_toLin']
      exact (Matrix.hasEigenvalue_toEuclideanLin_iff K μ).mp hμ
    obtain ⟨i, hi⟩ := (poissonSquareQ1_hasEigenvalue_iff n μ).mp he
    rw [RCLike.re_to_real, ← hi, poissonSquareQ1Eigenvalue]
    have hmin (j : Fin n) : -1 ≤ poissonSineCos j := Real.neg_one_le_cos _
    have hmax (j : Fin n) : poissonSineCos j ≤ 1 := Real.cos_le_one _
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hmax i.1)) (sub_nonneg.mpr (hmax i.2)),
      mul_nonneg (by linarith only [hmin i.1] : 0 ≤ 1 + poissonSineCos i.1)
        (by linarith only [hmin i.2] : 0 ≤ 1 + poissonSineCos i.2)]
  have h := hbd.re_inner_le (WithLp.toLp 2 x)
  rw [RCLike.re_to_real, Matrix.toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real,
    dotProduct_comm, EuclideanSpace.real_norm_sq_eq] at h
  simpa only [K, dotProduct, pow_two] using h

private theorem squareVelocity_quadratic_sum (n : ℕ) (z : V[n] → ℝ) :
    z ⬝ᵥ (stokesQ1P0SquareVelocity n *ᵥ z) =
      ∑ a : Fin 2, (fun i => z ⟨a, i⟩) ⬝ᵥ
        (poissonSquareQ1Stencil n *ᵥ fun i => z ⟨a, i⟩) := by
  simp only [stokesQ1P0SquareVelocity, dotProduct, Fintype.sum_sigma, blockDiagonal'_mulVec]

private theorem squareVelocity_posDef (n : ℕ) : (stokesQ1P0SquareVelocity n).PosDef := by
  have hK := poissonSquareQ1Stencil_posDef n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · change (stokesQ1P0SquareVelocity n)ᵀ = stokesQ1P0SquareVelocity n
    simp only [stokesQ1P0SquareVelocity, blockDiagonal'_transpose, hK.isSymm.eq]
  · intro z hz
    rw [star_trivial, squareVelocity_quadratic_sum]
    have h : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext fun i => h i)
    obtain ⟨⟨a, i⟩, hi⟩ := h
    have hne : (fun j => z ⟨a, j⟩) ≠ 0 := fun h => hi (congrFun h i)
    exact Finset.sum_pos' (fun b _ => by simpa using
      hK.posSemidef.dotProduct_mulVec_nonneg (fun j => z ⟨b, j⟩))
      ⟨a, Finset.mem_univ _, by simpa using hK.dotProduct_mulVec_pos hne⟩

private theorem squareVelocity_quadratic_le (n : ℕ) (z : V[n] → ℝ) :
    z ⬝ᵥ (stokesQ1P0SquareVelocity n *ᵥ z) ≤ 4 * (z ⬝ᵥ z) := by
  rw [squareVelocity_quadratic_sum]
  simp only [dotProduct, Fintype.sum_sigma]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact squareStencil_quadratic_le n (fun i => z ⟨a, i⟩)

private theorem squareSchur_ge_transpose_quad {n : ℕ} (h : ℝ) (p : P[n] → ℝ) :
    let A := stokesQ1P0SquareVelocity n
    let B := stokesQ1P0SquareDivergence n h
    let g := Bᵀ *ᵥ p
    (g ⬝ᵥ g) / 4 ≤ p ⬝ᵥ (stokesPressureSchur A B *ᵥ p) := by
  intro A B g
  let S := stokesPressureSchur A B
  have hA : A.PosDef := squareVelocity_posDef n
  have hS : 0 ≤ p ⬝ᵥ (S *ᵥ p) := by
    simpa only [star_trivial] using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg p
  by_cases hg : g = 0
  · simpa [hg] using hS
  have hgp : 0 < g ⬝ᵥ g := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hg
  have hgA : 0 < g ⬝ᵥ (A *ᵥ g) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hg
  have hpB : p ⬝ᵥ (B *ᵥ g) = g ⬝ᵥ g := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec]
  have hv := (stokesPressureSchur_isGreatest hA B p).2 (Set.mem_range_self g)
  change |p ⬝ᵥ (B *ᵥ g)| / Real.sqrt (g ⬝ᵥ (A *ᵥ g)) ≤ Real.sqrt (p ⬝ᵥ (S *ᵥ p)) at hv
  rw [hpB, abs_of_pos hgp] at hv
  have he := (div_le_iff₀ (Real.sqrt_pos.mpr hgA)).mp hv
  have hsq := pow_le_pow_left₀ hgp.le he 2
  rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hgA.le, pow_two] at hsq
  have hc := hsq.trans (mul_le_mul_of_nonneg_left (squareVelocity_quadratic_le n g) hS)
  rw [← mul_assoc] at hc
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ((mul_le_mul_iff_left₀ hgp).mp hc)

/-- On the orthogonal complement of the constant and checkerboard
pressures, the assembled Schur form is at least $h^2/200$ times
the physical pressure mass form. -/
theorem stokesQ1P0SquareSchur_quadratic_lower {n m : ℕ} (hn : n + 1 = 2 * m)
    (p : P[n] → ℝ) (h₀ : p ⬝ᵥ (1 : P[n] → ℝ) = 0)
    (h₁ : p ⬝ᵥ q1p0CartesianCheckerboard n n = 0) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    h ^ 2 / 200 * (p ⬝ᵥ (stokesQ1P0SquareMass n h *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) := by
  intro h S
  let g := (stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p
  rw [stokesQ1P0SquareMass, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  calc
    _ = (h ^ 4 / 50 * (p ⬝ᵥ p)) / 4 := by ring
    _ ≤ (g ⬝ᵥ g) / 4 :=
      div_le_div_of_nonneg_right
        (stokesQ1P0SquareDivergence_transpose_sq_lower hn p h₀ h₁) (by norm_num)
    _ ≤ _ := squareSchur_ge_transpose_quad h p

/-- Every positive eigenvalue of the physical enclosed-square pressure
pencil is bounded below by $h^2/200$ on an even grid. -/
theorem stokesQ1P0SquareSchur_pos_eigenvalue_lower {n m : ℕ} (hn : n + 1 = 2 * m)
    {t : ℝ} (ht : 0 < t) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    t ∈ pencilSpectrum S (stokesQ1P0SquareMass n h) → h ^ 2 / 200 ≤ t := by
  intro h S hspec
  let B := stokesQ1P0SquareDivergence n h
  let Q := stokesQ1P0SquareMass n h
  have hh : 0 < h := by dsimp only [h]; positivity
  have hQ : Q.PosDef := by
    change (h ^ 2 • (1 : Matrix P[n] P[n] ℝ)).PosDef
    exact Matrix.PosDef.one.smul (pow_pos hh 2)
  have hS : S.IsSymm :=
    (stokesPressureSchur_posSemidef (squareVelocity_posDef n) B).isHermitian.isSymm
  obtain ⟨p, hp, hpEq⟩ := (mem_pencilSpectrum_iff_exists S Q t).mp hspec
  have hmass : Q *ᵥ p = h ^ 2 • p := by
    change (h ^ 2 • (1 : Matrix P[n] P[n] ℝ)) *ᵥ p = _
    rw [smul_mulVec, one_mulVec]
  have hgauge (q : P[n] → ℝ) (hB : Bᵀ *ᵥ q = 0) : p ⬝ᵥ q = 0 := by
    have hSq : S *ᵥ q = 0 := by
      change (B * (stokesQ1P0SquareVelocity n)⁻¹ * Bᵀ) *ᵥ q = _
      simp only [← mulVec_mulVec, hB, mulVec_zero]
    have h := dotProduct_transpose_mulVec S q p
    rw [hS.eq, hSq, dotProduct_zero, hpEq, hmass, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h
    have hz := (mul_eq_zero.mp h).resolve_left ht.ne'
    exact (dotProduct_comm p q).trans ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hh.ne'))
  have h₀ : p ⬝ᵥ (1 : P[n] → ℝ) = 0 := by
    apply hgauge
    funext z
    rcases z with ⟨a, i, j⟩
    rw [stokesQ1P0SquareDivergence_transpose_apply]
    fin_cases a <;> simp [q1p0CartesianPressureTranspose]
  have h₁ : p ⬝ᵥ q1p0CartesianCheckerboard n n = 0 := by
    apply hgauge
    funext z
    rcases z with ⟨a, i, j⟩
    rw [stokesQ1P0SquareDivergence_transpose_apply, q1p0CartesianPressureTranspose_checkerboard]
    simp
  have hm : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  have hb := stokesQ1P0SquareSchur_quadratic_lower hn p h₀ h₁
  change h ^ 2 / 200 * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) at hb
  rw [hpEq, dotProduct_smul, smul_eq_mul] at hb
  exact (mul_le_mul_iff_left₀ hm).mp hb

/-- The least positive unstabilized pressure eigenvalue on the enclosed
uniform square has matching quadratic bounds in the physical mesh width. -/
theorem remark_3_31_square_leastPositive_quadratic {n m : ℕ} (hn : n + 1 = 2 * m) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    let Q := stokesQ1P0SquareMass n h
    ∃ μ : ℝ, IsLeast {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t} μ ∧
      h ^ 2 / 200 ≤ μ ∧ μ ≤ 9 * h ^ 2 := by
  intro h S Q
  obtain ⟨μ, _, hμ, _, hu, _, _⟩ :=
    remark_3_31_square_quadratic_condition (n := n) (m := m) (by omega)
  exact ⟨μ, hμ, stokesQ1P0SquareSchur_pos_eigenvalue_lower hn hμ.1.2 hμ.1.1, hu⟩

private theorem sortedPencil_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q : Matrix ι ι ℝ} (hS : S.PosSemidef) (hQ : Q.PosDef) (i : Fin (Fintype.card ι)) :
    0 ≤ pencilEigenvalues hS.1 hQ i := by
  let v := pencilEigenvalues hS.1 hQ i
  have hv : v ∈ pencilSpectrum S Q := by
    rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
    exact ⟨i, rfl⟩
  obtain ⟨x, hx, he⟩ := (mem_pencilSpectrum_iff_exists S Q v).mp hv
  have hmass : 0 < x ⬝ᵥ (Q *ᵥ x) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx
  have hn : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
  rw [he, dotProduct_smul, smul_eq_mul] at hn
  exact (mul_le_mul_iff_left₀ hmass).mp (by simpa only [zero_mul] using hn)

private theorem sortedPencil_zero_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q : Matrix ι ι ℝ} (hS : S.PosSemidef) (hQ : Q.PosDef) :
    (Finset.univ.filter (fun i => pencilEigenvalues hS.1 hQ i = 0)).card =
      Module.finrank ℝ S.mulVecLin.ker := by
  let W := hQ.exists_isUnit_conj_eq_one.choose
  let hA := isHermitian_star_mul_mul hS.1 W
  have he : hA.inertia = hS.1.inertia :=
    Matrix.IsHermitian.inertia_conj hS.1 hQ.exists_isUnit_conj_eq_one.choose_spec.1
  have hz := congrArg (fun n : ℕ × ℕ × ℕ => n.2.1) he
  rw [Matrix.IsHermitian.inertia_eq_eigenvalues₀ hA,
    Matrix.IsHermitian.inertia_of_posSemidef hS] at hz
  exact hz

private theorem squarePencil_positive_before_kernel {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (i : Fin (Fintype.card P[n])) (hi : i.val + 2 < Fintype.card P[n]) :
    have hS := stokesPressureSchur_posSemidef (squareVelocity_posDef n)
      (stokesQ1P0SquareDivergence n h)
    have hQ := (Matrix.PosDef.one.smul (pow_pos hh 2) : (stokesQ1P0SquareMass n h).PosDef)
    0 < pencilEigenvalues hS.1 hQ i := by
  intro hS hQ
  let ev := pencilEigenvalues hS.1 hQ
  have hc : (Finset.univ.filter (fun j => ev j = 0)).card = 2 :=
    (sortedPencil_zero_count hS hQ).trans (stokesQ1P0SquareSchur_kernel_finrank hn.ne' hh.ne')
  by_contra! hnpos
  have h₀ : ev i = 0 := le_antisymm hnpos (sortedPencil_nonneg hS hQ i)
  let i₁ : Fin (Fintype.card P[n]) := ⟨i.val + 1, by omega⟩
  let i₂ : Fin (Fintype.card P[n]) := ⟨i.val + 2, hi⟩
  have hz (j : Fin (Fintype.card P[n])) (hj : i ≤ j) : ev j = 0 :=
    le_antisymm ((pencilEigenvalues_antitone hS.1 hQ hj).trans_eq h₀)
      (sortedPencil_nonneg hS hQ j)
  have h₁ : ev i₁ = 0 := hz _ (by change i.val ≤ i.val + 1; omega)
  have h₂ : ev i₂ = 0 := hz _ (by change i.val ≤ i.val + 2; omega)
  have hne₀ : i ≠ i₁ := fun h => by
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  have hne₁ : i ≠ i₂ := fun h => by
    have hv := congrArg Fin.val h
    change i.val = i.val + 2 at hv
    omega
  have hne₂ : i₁ ≠ i₂ := fun h => by
    have hv := congrArg Fin.val h
    change i.val + 1 = i.val + 2 at hv
    omega
  have hsub : ({i, i₁, i₂} : Finset _) ⊆ Finset.univ.filter (fun j => ev j = 0) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [h₀, h₁, h₂]
  have hcard := Finset.card_le_card hsub
  rw [hc] at hcard
  simp [hne₀, hne₁, hne₂] at hcard

/-- With $k$ blocks of $4r$ columns, the first $k-1$ positive
enclosed-square pressure eigenvalues have two-sided quadratic bounds.
The two zero modes are excluded by the exact kernel count. -/
theorem remark_3_31_square_tentEnvelope_quadratic {n k r : ℕ}
    (hgrid : n + 1 = k * (4 * r)) (hk : 2 ≤ k) (hr : 0 < r) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let hS := stokesPressureSchur_posSemidef (squareVelocity_posDef n)
      (stokesQ1P0SquareDivergence n h)
    let hQ := (Matrix.PosDef.one.smul (by positivity) : (stokesQ1P0SquareMass n h).PosDef)
    ∃ i : Fin (Fintype.card P[n]), i.val + (k + 1) = Fintype.card P[n] ∧
      ∀ j, i ≤ j → j.val + 2 < Fintype.card P[n] →
        h ^ 2 / 200 ≤ pencilEigenvalues hS.1 hQ j ∧
          pencilEigenvalues hS.1 hQ j ≤ 24 * (k : ℝ) ^ 2 * h ^ 2 := by
  intro h hS hQ
  have he : n + 1 = 2 * (k * (2 * r)) := by rw [hgrid]; ring
  have hev : Even (n + 1) := ⟨k * (2 * r), by omega⟩
  have hpos : 0 < n := by
    have hb : 4 * r ≤ k * (4 * r) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hh : 0 < h := by dsimp only [h]; positivity
  obtain ⟨E, hE, htest⟩ := exists_q1p0SquareTentEnvelopeSubspace hgrid (by omega) hr
  obtain ⟨i, hi, hib⟩ := q1p0SquareEnvelopePressure_minmax hev E
    (show 0 ≤ 2 / (r : ℝ) ^ 2 by positivity) (fun f hf => (htest f hf).2.1)
    (fun f hf => (htest f hf).2.2)
  change i.val + (Module.finrank ℝ E + 2) = Fintype.card P[n] at hi
  refine ⟨i, by omega, fun j hj hn => ⟨?_, ?_⟩⟩
  · let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    let Q := stokesQ1P0SquareMass n h
    have hjr : pencilEigenvalues hS.1 hQ j ∈ Set.range (pencilEigenvalues hS.1 hQ) := ⟨j, rfl⟩
    have hjs : pencilEigenvalues hS.1 hQ j ∈ pencilSpectrum S Q :=
      (pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ).symm ▸ hjr
    exact stokesQ1P0SquareSchur_pos_eigenvalue_lower he
      (squarePencil_positive_before_kernel hpos hh j hn) hjs
  · refine ((pencilEigenvalues_antitone hS.1 hQ hj).trans hib).trans_eq ?_
    have hc : (n : ℝ) + 1 = (k : ℝ) * (4 * (r : ℝ)) := by exact_mod_cast hgrid
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    dsimp only [h]
    rw [hc]
    field_simp [hk'.ne', hr'.ne']
    ring


end

end ElmanSilvesterWathen.Chapter03
