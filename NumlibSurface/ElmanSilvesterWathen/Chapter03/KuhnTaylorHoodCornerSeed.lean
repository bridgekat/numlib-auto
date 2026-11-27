/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralHierarchy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.KuhnTaylorHoodMoments

/-! # A physical boundary pressure test on the nested Kuhn cube hierarchy -/

namespace ElmanSilvesterWathen.Chapter03.KuhnTaylorHood

open Approximation Approximation.SimplexLagrange Chapter01 Chapter02.KuhnTetrahedra
  EuclideanSpace MeasureTheory Set SobolevMultiIndex
open scoped ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => unitCube
local notation "H" => SobolevEuclidean 3 1 2
local notation "M[" hN "]" => mesh hN

private theorem refNode_succ (k : Fin 3) :
    (WithLp.toLp 2 (p1Node k.succ) : V) = single k 1 := by
  ext j
  by_cases h : j = k <;> simp [p1Node, point, EuclideanSpace.single, h]

private theorem scaled_linear_entry {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    (r k : Fin 3) : (N : ℝ) * linear hN i (single k 1) (i.2 r) = if k ≤ r then 1 else 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hv := relativeCoord_vertex hN i k.succ r
  change relativeCoord i.1 (linear hN i (WithLp.toLp 2 (p1Node k.succ)) + origin i) (i.2 r) =
    _ at hv
  rw [refNode_succ, relativeCoord, PiLp.add_apply, mul_add] at hv
  change (N : ℝ) * linear hN i (single k 1) (i.2 r) +
    (N : ℝ) * (((i.1 (i.2 r) : ℕ) : ℝ) / (N : ℝ)) - (i.1 (i.2 r) : ℕ) = _ at hv
  rw [mul_div_cancel₀ _ hn, add_sub_cancel_right] at hv
  have h₀ : (k.succ : ℕ) ≠ 0 := by
    rw [Fin.val_succ]
    omega
  have h₁ : (k.succ : ℕ) ≤ (r : ℕ) + 1 ↔ k ≤ r := by
    change (k : ℕ) + 1 ≤ (r : ℕ) + 1 ↔ (k : ℕ) ≤ (r : ℕ)
    omega
  have htest : ((k.succ : ℕ) ≠ 0 ∧ (k.succ : ℕ) ≤ (r : ℕ) + 1) ↔ k ≤ r :=
    (and_iff_right h₀).trans h₁
  by_cases hk : k ≤ r
  · rw [ite_eq_left (htest.2 hk)] at hv
    rw [ite_eq_left hk]
    exact hv
  · rw [ite_eq_right (fun h => hk (htest.1 h))] at hv
    rw [ite_eq_right hk]
    exact hv

/-- The physical Kuhn tetrahedra all have volume $1/(6N^3)$. -/
theorem cell_volume {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    volume.real (cell hN i : Set V) = 1 / (6 * (N : ℝ) ^ 3) := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let T := (linear hN i).toLinearEquiv.toLinearMap
  let A := LinearMap.toMatrix B B T
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he (r k : Fin 3) : A.submatrix i.2 id r k = if k ≤ r then (N : ℝ)⁻¹ else 0 := by
    change LinearMap.toMatrix B B T (i.2 r) k = _
    rw [LinearMap.toMatrix_apply]
    change (B.repr (T (B k))) (i.2 r) = _
    simp only [B, EuclideanSpace.basisFun_toBasis_apply]
    change linear hN i (single k 1) (i.2 r) = _
    apply mul_left_cancel₀ hn
    rw [scaled_linear_entry hN i r k]
    by_cases h : k ≤ r <;> simp [h, hn]
  have hdet : (A.submatrix i.2 id).det = ((N : ℝ)⁻¹) ^ 3 := by
    rw [Matrix.det_fin_three]
    simp only [he]
    norm_num
    ring
  have hsign : |((i.2.sign : ℤ) : ℝ)| = 1 := by
    exact_mod_cast Equiv.Perm.sign_abs i.2
  have habs : |(A.submatrix i.2 id).det| = |A.det| := by
    rw [Matrix.det_permute, abs_mul, hsign, one_mul]
  have h := stokesTetrahedronCell_volume_real M[hN] i
  change volume.real (cell hN i : Set V) = |LinearMap.det T| / 6 at h
  rw [h, ← LinearMap.det_toMatrix B T]
  change |A.det| / 6 = _
  rw [← habs, hdet, abs_of_nonneg (by positivity)]
  field_simp

private theorem incident_count :
    (Finset.univ.filter (fun s : Equiv.Perm (Fin 3) => s 2 = 0)).card = 2 := by
  decide

/-- The first-coordinate transverse test of the shifted mixed-corner
pressure is exactly $-1/(15N^2)$ in the positive divergence convention. -/
theorem mixedHat_bodyVelocity_pressureForm {N : ℕ} (hN : 0 < N) (c : ℝ) (w : H Ω)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)]
      M[hN].p1Interpolate (fun x => mixedHatData x - c)) :
    stokesPressureForm Ω (weakDeriv w 0) (bodyVelocity hN (mixedBox hN) (single 0 1)).val =
      -(1 / (15 * (N : ℝ) ^ 2)) := by
  classical
  rw [bodyVelocity_pressureForm hN (mixedBox hN) (single 0 1)
    (fun x => mixedHatData x - c) w hw]
  simp_rw [cell_volume hN, mixedHat_derivative hN]
  congr 1
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, incident_count, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  norm_num

/-- The mixed-corner hat, after subtracting its physical mean, belongs to
the actual affine pressure space and has the exact nonzero transverse row. -/
theorem mixedCorner_pressure_test {N : ℕ} (hN : 0 < N) :
    ∃ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure M[hN] q ∧
      stokesPressureForm Ω q (bodyVelocity hN (mixedBox hN) (single 0 1)).val =
        -(1 / (15 * (N : ℝ) ^ 2)) := by
  let M := M[hN]
  let μ := volume.restrict (Ω : Set V)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let c := (∫ x, M.p1Interpolate mixedHatData x ∂μ) / (volume (Ω : Set V)).toReal
  let p (x : V) := mixedHatData x - c
  obtain ⟨w, hw⟩ := exists_stokesTetrahedronP1Pressure M p
  let q : StokesPressure Ω := weakDeriv w 0
  have hq : (q : V → ℝ) =ᵐ[μ] M.p1Interpolate p := hw
  have hd : M.p1Interpolate p =ᵐ[μ] (fun x => M.p1Interpolate mixedHatData x - c) := by
    filter_upwards [ae_restrict_mem unitCube.isOpen.measurableSet] with x hx
    have hc : x ∈ closure (Ω : Set V) := subset_closure hx
    rw [M.partition.closure_eq] at hc
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    rw [M.p1Interpolate_eqOn p j hj, M.p1Interpolate_eqOn mixedHatData j hj]
    simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
      nodalInterp, p, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_bary, one_mul]
  have hmean : q ∈ stokesMeanZeroPressure Ω := by
    apply (mem_stokesMeanZeroPressure Ω q).2
    have hvol : (volume (Ω : Set V)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(unitCube.isOpen.measure_pos volume unitCube_nonempty).ne',
        M.bounded.measure_lt_top.ne⟩
    have hf := (M.p1Interpolate_memSobolev mixedHatData 2).memLp.integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [integral_congr_ae (hq.trans hd), integral_sub hf (integrable_const c),
      integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    dsimp only [c]
    rw [mul_div_cancel₀ _ hvol, sub_self]
  exact ⟨q, ⟨hmean, p, hq⟩, mixedHat_bodyVelocity_pressureForm hN c w hw⟩

/-- On the one-sided Cartesian boxes, the squared physical cell gradient
times the squared grid width is bounded by 27 times the free-edge chord energy. -/
theorem one_sided_box_weighted_gradient_le {N : ℕ} (hN : 0 < N)
    (i : CellIndex N) (p : V → ℝ)
    (hi : (∀ k, (i.1 k : ℕ) + 1 < N) ∨ (∀ k, 0 < (i.1 k : ℕ))) :
    ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin 3,
      (stokesTetrahedronP1Derivative M[hN] p i (single k 1)) ^ 2) ≤
      27 * stokesTetrahedronCellChordEnergy M[hN] p i := by
  let E := stokesTetrahedronCellChordEnergy M[hN] p i
  let D := stokesTetrahedronP1Derivative M[hN] p i
  let G := stokesTetrahedronFreeEdgeGraph M[hN] i
  have hE : 0 ≤ E := stokesTetrahedronCellChordEnergy_nonneg M[hN] p i
  have hpath : G.Preconnected := freeEdgeGraph_preconnected_of_one_sided_box hN i hi
  have hedge {a b : Fin 4} (h : G.Adj a b) :
      dist (p (vertex hN i a)) (p (vertex hN i b)) ≤ Real.sqrt E := by
    obtain ⟨hne, hm⟩ := h
    rw [dist_comm, Real.dist_eq]
    exact stokesTetrahedron_abs_edgeDifference_le M[hN] p i hm hne rfl
  have hcomp (k : Fin 3) : (((N : ℝ)⁻¹) * D (single k 1)) ^ 2 ≤ 9 * E := by
    let r := i.2.symm k
    obtain ⟨w, hw⟩ := (hpath r.succ (stepBefore r)).exists_isPath
    have hl : w.length ≤ 3 := by
      simpa only [Fintype.card_fin, Nat.lt_succ_iff] using hw.length_lt
    have hb : |p (vertex hN i r.succ) - p (vertex hN i (stepBefore r))| ≤ 3 * Real.sqrt E := by
      rw [← Real.dist_eq]
      exact (stokesPressureDist_le_walk_length_mul (fun a => p (vertex hN i a))
        (fun {_ _} e => hedge e) w).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.sqrt_nonneg _))
    have hd := stokesTetrahedronP1Derivative_chord M[hN] p i (stepBefore r) r.succ
    change D (vertex hN i r.succ - vertex hN i (stepBefore r)) =
      p (vertex hN i r.succ) - p (vertex hN i (stepBefore r)) at hd
    have hr : i.2 r = k := i.2.apply_symm_apply k
    rw [coordinateChord hN i r, map_smul, smul_eq_mul, hr] at hd
    rw [hd]
    have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg E))).2 hb
    rw [sq_abs, mul_pow, Real.sq_sqrt hE] at hs
    norm_num at hs
    exact hs
  change ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin 3, (D (single k 1)) ^ 2) ≤ 27 * E
  calc
    _ = ∑ k : Fin 3, (((N : ℝ)⁻¹) * D (single k 1)) ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ ∑ _ : Fin 3, 9 * E := Finset.sum_le_sum fun k _ => hcomp k
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The actual nested Kuhn hierarchy has the transverse boundary pressure
test at every level with the exact level-width-squared factor. -/
theorem hierarchy_mixedCorner_pressure_test {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (n : ℕ) :
    ∃ q : StokesPressure Ω,
      IsTetrahedronTaylorHoodPressure ((hierarchy hN hm).level n) q ∧
      stokesPressureForm Ω q
        (bodyVelocity (levelCount_pos hN hm n) (mixedBox (levelCount_pos hN hm n))
          (single 0 1)).val = -(1 / (15 * (levelCount N m n : ℝ) ^ 2)) :=
  mixedCorner_pressure_test (levelCount_pos hN hm n)

end
end ElmanSilvesterWathen.Chapter03.KuhnTaylorHood
