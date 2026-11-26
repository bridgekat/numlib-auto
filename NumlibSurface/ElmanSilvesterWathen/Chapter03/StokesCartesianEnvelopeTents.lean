/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletMatrices

/-! # Slowly varying checkerboard amplitudes on fitted Cartesian grids -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
private abbrev OutletCellIndex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

private def tentProfile {m : ℕ} (j : Fin m) : ℝ :=
  (min j.val (m - 1 - j.val) : ℕ)

private theorem tentProfile_zero {m : ℕ} (j : Fin m) (h : j.val = 0) : tentProfile j = 0 := by
  simp [tentProfile, h]

private theorem tentProfile_last {m : ℕ} (j : Fin m) (h : j.val + 1 = m) : tentProfile j = 0 := by
  have h' : m - 1 - j.val = 0 := by omega
  simp [tentProfile, h']

private theorem tentProfile_jump {m : ℕ} {i j : Fin m} (h : j.val = i.val + 1) :
    (tentProfile i - tentProfile j) ^ 2 ≤ 1 := by
  have hj := j.isLt
  have ha : min i.val (m - 1 - i.val) ≤ min j.val (m - 1 - j.val) + 1 := by omega
  have hb : min j.val (m - 1 - j.val) ≤ min i.val (m - 1 - i.val) + 1 := by omega
  have ha' : tentProfile i ≤ tentProfile j + 1 := by unfold tentProfile; exact_mod_cast ha
  have hb' : tentProfile j ≤ tentProfile i + 1 := by unfold tentProfile; exact_mod_cast hb
  have hab : |tentProfile i - tentProfile j| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2

private theorem tentProfile_mass_lower (r : ℕ) :
    2 * (r : ℝ) ^ 3 ≤ ∑ j : Fin (4 * r), (tentProfile j) ^ 2 := by
  let E (i : Fin (2 * r)) : Fin (4 * r) := ⟨r + i.val, by have := i.isLt; omega⟩
  have he : Function.Injective E := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  have hval (i : Fin (2 * r)) : (r : ℝ) ≤ tentProfile (E i) := by
    have hi := i.isLt
    apply Nat.cast_le.mpr
    change r ≤ min (r + i.val) (4 * r - 1 - (r + i.val))
    omega
  calc
    _ = ∑ _ : Fin (2 * r), (r : ℝ) ^ 2 := by
      simp [nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ ∑ i : Fin (2 * r), (tentProfile (E i)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hval i) 2
    _ ≤ _ := by
      rw [← Finset.sum_image (f := fun j => (tentProfile j) ^ 2)
        (fun i _ j _ h => he h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private def columnCoordinates {n k m : ℕ} (h : n + 1 = k * m) :
    Fin (n + 1) ≃ Fin k × Fin m := (finCongr h).trans finProdFinEquiv.symm

private def tentAmplitude {n k m : ℕ} (h : n + 1 = k * m) :
    (Fin k → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun a i := a ((columnCoordinates h) i).1 * tentProfile ((columnCoordinates h) i).2
  map_add' a b := by ext i; simp [add_mul]
  map_smul' c a := by ext i; simp [mul_assoc]

private theorem tentAmplitude_injective {n k r : ℕ}
    (h : n + 1 = k * (4 * r)) (hr : 0 < r) :
    Function.Injective (tentAmplitude h) := by
  let t : Fin (4 * r) := ⟨r, by omega⟩
  have ht : tentProfile t = (r : ℝ) := by
    unfold tentProfile
    apply congrArg (fun a : ℕ => (a : ℝ))
    change min r (4 * r - 1 - r) = r
    omega
  intro a b hab
  funext j
  have he := congrFun hab ((columnCoordinates h).symm (j, t))
  change a ((columnCoordinates h) ((columnCoordinates h).symm (j, t))).1 *
    tentProfile ((columnCoordinates h) ((columnCoordinates h).symm (j, t))).2 = _ at he
  simpa only [tentAmplitude, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
    ht, mul_left_inj' (show (r : ℝ) ≠ 0 by positivity)] using he

private theorem tentAmplitude_sum {n k m : ℕ} (h : n + 1 = k * m) (a : Fin k → ℝ) :
    (∑ i, tentAmplitude h a i) = (∑ j, a j) * ∑ t : Fin m, tentProfile t := by
  change (∑ i, a ((columnCoordinates h) i).1 * tentProfile ((columnCoordinates h) i).2) = _
  rw [Equiv.sum_comp (columnCoordinates h) (fun p => a p.1 * tentProfile p.2),
    Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem tentAmplitude_mass {n k m : ℕ} (h : n + 1 = k * m) (a : Fin k → ℝ) :
    (∑ i, (tentAmplitude h a i) ^ 2) = (∑ j, (a j) ^ 2) * ∑ t : Fin m, (tentProfile t) ^ 2 := by
  change (∑ i, (a ((columnCoordinates h) i).1 * tentProfile ((columnCoordinates h) i).2) ^ 2) = _
  rw [Equiv.sum_comp (columnCoordinates h) (fun p => (a p.1 * tentProfile p.2) ^ 2),
    Fintype.sum_prod_type]
  simp only [mul_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem mod_succ_last {i m : ℕ} (hm : 1 < m) (hd : m ∣ i + 1) : i % m + 1 = m := by
  have hf : ¬ m ∣ i := by
    intro he
    have h : m ∣ 1 := (Nat.dvd_add_iff_right (n := 1) he).mpr hd
    exact (Nat.ne_of_gt hm) (Nat.dvd_one.mp h)
  have hb := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd (a := i) (b := 1) (c := m) hd hf
  have he := Nat.add_mod_add_of_le_add_mod hb
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hm, zero_add] at he
  exact he.symm

private theorem tentAmplitude_right_zero {n k m : ℕ} (h : n + 1 = k * m) (hm : 1 < m)
    (a : Fin k → ℝ) : tentAmplitude h a (Fin.last n) = 0 := by
  let t := ((columnCoordinates h) (Fin.last n)).2
  have ht : t.val = n % m := rfl
  have hd : m ∣ n + 1 := by rw [h]; exact dvd_mul_left m k
  change a _ * tentProfile t = 0
  rw [tentProfile_last t (ht ▸ mod_succ_last hm hd), mul_zero]

private theorem tentAmplitude_edge {n k m : ℕ} (h : n + 1 = k * m) (hm : 1 < m)
    (a : Fin k → ℝ) (i : Fin n) :
    (tentAmplitude h a i.castSucc - tentAmplitude h a i.succ) ^ 2 ≤
      (a ((columnCoordinates h) i.castSucc).1) ^ 2 := by
  let p := (columnCoordinates h) i.castSucc
  let q := (columnCoordinates h) i.succ
  have hpre : p.2.val = i.val % m := rfl
  have hpost : q.2.val = (i.val + 1) % m := rfl
  have hpv : p.1.val = i.val / m := rfl
  have hqv : q.1.val = (i.val + 1) / m := rfl
  have hsmall : 1 % m = 1 := Nat.mod_eq_of_lt hm
  change (a p.1 * tentProfile p.2 - a q.1 * tentProfile q.2) ^ 2 ≤ (a p.1) ^ 2
  by_cases hd : m ∣ i.val + 1
  · have hzero : q.2.val = 0 := hpost.trans (Nat.mod_eq_zero_of_dvd hd)
    have hlast : p.2.val + 1 = m := hpre ▸ mod_succ_last hm hd
    rw [tentProfile_last p.2 hlast, tentProfile_zero q.2 hzero, mul_zero, mul_zero,
      sub_self, zero_pow (by decide)]
    exact sq_nonneg _
  · have hsame : p.1 = q.1 := by
      apply Fin.ext
      rw [hpv, hqv, Nat.succ_div_of_not_dvd hd]
    have hr : i.val % m + 1 < m := by
      have hh := Nat.mod_lt i.val (zero_lt_one.trans hm)
      by_contra hab
      have hle : m ≤ i.val % m + 1 := by omega
      have he := Nat.add_mod_add_of_le_add_mod (a := i.val) (b := 1) (c := m)
        (by simpa only [hsmall] using hle)
      rw [hsmall] at he
      exact hd (Nat.dvd_of_mod_eq_zero (by omega))
    have hseq : q.2.val = p.2.val + 1 := by
      rw [hpre, hpost, Nat.add_mod_of_add_mod_lt (a := i.val) (b := 1) (c := m)
        (by simpa only [hsmall] using hr), hsmall]
    rw [← hsame, ← mul_sub, mul_pow]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tentProfile_jump hseq) (sq_nonneg (a p.1))

private theorem tentAmplitude_edgeSum {n k r : ℕ}
    (h : n + 1 = k * (4 * r)) (hr : 0 < r) (a : Fin k → ℝ) :
    (∑ i : Fin n, (tentAmplitude h a i.castSucc - tentAmplitude h a i.succ) ^ 2) ≤
      (2 / (r : ℝ) ^ 2) * ∑ i, (tentAmplitude h a i) ^ 2 := by
  let b (i : Fin (n + 1)) := (a ((columnCoordinates h) i).1) ^ 2
  let S := ∑ j, (a j) ^ 2
  have hm : 1 < 4 * r := by omega
  have he : (∑ i, b i) = (4 * (r : ℝ)) * S := by
    change (∑ i, (a ((columnCoordinates h) i).1) ^ 2) = _
    rw [Equiv.sum_comp (columnCoordinates h) (fun p => (a p.1) ^ 2), Fintype.sum_prod_type]
    simp [nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, S]
  calc
    _ ≤ ∑ i : Fin n, b i.castSucc :=
      Finset.sum_le_sum fun i _ => tentAmplitude_edge h hm a i
    _ ≤ ∑ i : Fin (n + 1), b i := by
      rw [Fin.sum_univ_castSucc b]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = 4 * (r : ℝ) * S := he
    _ = (2 / (r : ℝ) ^ 2) * (S * (2 * (r : ℝ) ^ 3)) := by
      have hr' : (r : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := by
      rw [tentAmplitude_mass]
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (tentProfile_mass_lower r) hS) (by positivity)

private def amplitudeMean (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ j, a j
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

private theorem amplitudeMean_ker_finrank {k : ℕ} (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.ker (amplitudeMean k)) = k - 1 := by
  have hsurj : Function.Surjective (amplitudeMean k) := by
    intro b
    refine ⟨fun _ => b / (k : ℝ), ?_⟩
    have hk₀ : (k : ℝ) ≠ 0 := by positivity
    simp [amplitudeMean, nsmul_eq_mul, div_eq_mul_inv, hk₀, mul_left_comm]
  have hd := LinearMap.finrank_range_add_finrank_ker (amplitudeMean k)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hd
  simp at hd
  omega

/-- A $k$-block square grid has $k-1$ independent mean-zero amplitudes with
zero value at the outlet and a squared jump-to-mass ratio of order $r^{-2}$,
where each block has $4r$ columns. -/
theorem exists_q1p0SquareTentEnvelopeSubspace {n k r : ℕ}
    (h : n + 1 = k * (4 * r)) (hk : 0 < k) (hr : 0 < r) :
    ∃ E : Submodule ℝ (Fin (n + 1) → ℝ), Module.finrank ℝ E = k - 1 ∧
      ∀ f ∈ E, f (Fin.last n) = 0 ∧ (∑ i, f i) = 0 ∧
        (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤
          (2 / (r : ℝ) ^ 2) * ∑ i, (f i) ^ 2 := by
  let E := (LinearMap.ker (amplitudeMean k)).map (tentAmplitude h)
  let equiv := Submodule.equivMapOfInjective _ (tentAmplitude_injective h hr)
    (LinearMap.ker (amplitudeMean k))
  refine ⟨E, equiv.finrank_eq.symm.trans (amplitudeMean_ker_finrank hk), ?_⟩
  intro f hf
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ LinearMap.ker (amplitudeMean k), tentAmplitude h a = f := hf
  change (∑ j, a j) = 0 at ha
  exact ⟨tentAmplitude_right_zero h (by omega) a,
    by rw [tentAmplitude_sum, ha, zero_mul], tentAmplitude_edgeSum h hr a⟩

set_option maxHeartbeats 1200000 in
-- The trial space has an even total column count and positive dimension.
/-- **Remark 3.31** on an outlet square with $k$ blocks of $4r$ columns.
The lowest $k-1$ positive physical pressure Schur eigenvalues are bounded by
$3/r^2$. For fixed $k$ this is quadratic in the mesh width. -/
theorem remark_3_31_squareOutlet_tentEnvelope_lowEigenvalue
    {D : Opens V} {n k r : ℕ}
    (hgrid : n + 1 = k * (4 * r)) (hk : 2 ≤ k) (hr : 0 < r)
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have he : Even (n + 1) := ⟨k * (2 * r), by rw [hgrid]; ring⟩
    have hs := stokesQ1P0CartesianOutletSchur_posDef
      (by obtain ⟨m, h⟩ := he; omega : n ≠ 0) M R P hP (by positivity : 0 < h) hw hh hcorner
    have hq : (stokesQ1P0SquareMass n h).PosDef := Matrix.PosDef.one.smul (by positivity)
    ∃ i : Fin (Fintype.card (OutletCellIndex n)),
      i.val + (k - 1) = Fintype.card (OutletCellIndex n) ∧
      0 < pencilEigenvalues hs.1 hq i ∧ pencilEigenvalues hs.1 hq i ≤ 3 / (r : ℝ) ^ 2 := by
  have he : Even (n + 1) := ⟨k * (2 * r), by rw [hgrid]; ring⟩
  obtain ⟨E, hE, henv⟩ := exists_q1p0SquareTentEnvelopeSubspace hgrid (by omega) hr
  have hdim : 0 < Module.finrank ℝ E := by omega
  obtain ⟨i, hi, hp, hbound⟩ :=
    q1p0SquareOutlet_envelope_minmax he M R P hP hw hh hcorner E hdim henv
  rw [hE] at hi
  exact ⟨i, hi, hp, hbound.trans_eq (by ring)⟩

end

end ElmanSilvesterWathen.Chapter03
