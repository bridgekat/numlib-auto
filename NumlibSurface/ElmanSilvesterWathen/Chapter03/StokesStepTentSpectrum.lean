/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCartesian
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletEnergy

/-!
# Small physical pressure Schur eigenvalues on the backward-facing step

The trial pressures have alternating sign and tensor products of cell
averages of vertex tents. Their disjoint square blocks lie strictly
inside the downstream rectangle of Example 3.1.2. The alternating
cell averages convert the flux work to mixed corner differences of the
actual fitted velocity. The exact local gradient stiffness controls
those differences.

## Deviations from the source

* **Remark 3.31** of [elman2014finite]. This realizes a quadratic upper
  estimate for the bottom eigenvalues of the actual nonenclosed step
  pencil. The rate refers to an upper bound.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix Set MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

private def tentMean {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  (t i.castSucc + t i.succ) / 2

private def tentJump {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  t i.succ - t i.castSucc

private def alternating (i : ℕ) : ℝ := (-1 : ℝ) ^ i

private theorem alternating_sq (i : ℕ) : alternating i ^ 2 = 1 := by
  rw [alternating, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem alternating_pair {n : ℕ} (t u : Fin (n + 1) → ℝ)
    (hl : t 0 = 0) (hr : t (Fin.last n) = 0) :
    (∑ i : Fin n, alternating i.val * tentMean t i * (u i.castSucc + u i.succ)) =
      -(1 / 2 : ℝ) * (∑ i : Fin n, alternating i.val * tentJump t i *
        (u i.succ - u i.castSucc)) := by
  let f (i : Fin (n + 1)) := alternating i.val * t i * u i
  have hl' : f 0 = 0 := by simp [f, hl]
  have hr' : f (Fin.last n) = 0 := by simp [f, hr]
  have he : (∑ i : Fin n, f i.castSucc) = ∑ i : Fin n, f i.succ := by
    have hc := Fin.sum_univ_castSucc f
    have hs := Fin.sum_univ_succ f
    rw [hr', add_zero] at hc
    rw [hl', zero_add] at hs
    exact hc.symm.trans hs
  have ht : (∑ i : Fin n, (f i.castSucc - f i.succ)) = 0 := by
    rw [Finset.sum_sub_distrib, he, sub_self]
  rw [neg_mul]
  apply eq_neg_of_add_eq_zero_left
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← ht]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tentMean, tentJump, f, Fin.val_succ, Fin.val_castSucc, alternating, pow_succ]
  ring

private def blockPressure {n : ℕ} (b c : Fin (n + 1) → ℝ) (ij : Fin n × Fin n) : ℝ :=
  alternating (ij.1.val + ij.2.val) * (tentMean b ij.1 * tentMean c ij.2)

private def blockMixed {n : ℕ} (u : Fin 2 → Fin (n + 1) → Fin (n + 1) → ℝ)
    (a : Fin 2) (ij : Fin n × Fin n) : ℝ :=
  u a ij.1.succ ij.2.succ - u a ij.1.succ ij.2.castSucc -
    u a ij.1.castSucc ij.2.succ + u a ij.1.castSucc ij.2.castSucc

private def blockFlux {n : ℕ} (h : ℝ) (u : Fin 2 → Fin (n + 1) → Fin (n + 1) → ℝ)
    (ij : Fin n × Fin n) : ℝ :=
  h / 2 *
    (u 0 ij.1.succ ij.2.castSucc + u 0 ij.1.succ ij.2.succ -
      u 0 ij.1.castSucc ij.2.castSucc - u 0 ij.1.castSucc ij.2.succ +
      (u 1 ij.1.castSucc ij.2.succ + u 1 ij.1.succ ij.2.succ -
        u 1 ij.1.castSucc ij.2.castSucc - u 1 ij.1.succ ij.2.castSucc))

private def blockWeight {n : ℕ} (b c : Fin (n + 1) → ℝ) (a : Fin 2) (ij : Fin n × Fin n) : ℝ :=
  alternating (ij.1.val + ij.2.val) *
    (if a = 0 then tentMean b ij.1 * tentJump c ij.2 else tentJump b ij.1 * tentMean c ij.2)

private theorem blockWork_x {n : ℕ} (b c : Fin (n + 1) → ℝ)
    (c₀ : c 0 = 0) (c₁ : c (Fin.last n) = 0)
    (u : Fin 2 → Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ j : Fin n, blockPressure b c (i, j) *
      (u 0 i.succ j.castSucc + u 0 i.succ j.succ -
        u 0 i.castSucc j.castSucc - u 0 i.castSucc j.succ)) =
      -(1 / 2 : ℝ) * ∑ j : Fin n, blockWeight b c 0 (i, j) * blockMixed u 0 (i, j) := by
  let w (j : Fin (n + 1)) := u 0 i.succ j - u 0 i.castSucc j
  let a := alternating i.val * tentMean b i
  calc
    _ = a * ∑ j : Fin n, alternating j.val * tentMean c j * (w j.castSucc + w j.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [blockPressure, a, w, alternating, pow_add]
      ring
    _ = a * (-(1 / 2 : ℝ) * ∑ j : Fin n, alternating j.val * tentJump c j *
        (w j.succ - w j.castSucc)) := by rw [alternating_pair c w c₀ c₁]
    _ = _ := by
      rw [← mul_assoc, mul_comm a, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [blockWeight, blockMixed, ite_true, a, w, alternating, pow_add]
      ring

private theorem blockWork_y {n : ℕ} (b c : Fin (n + 1) → ℝ)
    (b₀ : b 0 = 0) (b₁ : b (Fin.last n) = 0)
    (u : Fin 2 → Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    (∑ i : Fin n, blockPressure b c (i, j) *
      (u 1 i.castSucc j.succ + u 1 i.succ j.succ -
        u 1 i.castSucc j.castSucc - u 1 i.succ j.castSucc)) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, blockWeight b c 1 (i, j) * blockMixed u 1 (i, j) := by
  let w (i : Fin (n + 1)) := u 1 i j.succ - u 1 i j.castSucc
  let a := alternating j.val * tentMean c j
  calc
    _ = a * ∑ i : Fin n, alternating i.val * tentMean b i * (w i.castSucc + w i.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [blockPressure, a, w, alternating, pow_add]
      ring
    _ = a * (-(1 / 2 : ℝ) * ∑ i : Fin n, alternating i.val * tentJump b i *
        (w i.succ - w i.castSucc)) := by rw [alternating_pair b w b₀ b₁]
    _ = _ := by
      rw [← mul_assoc, mul_comm a, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [blockWeight, blockMixed, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), a, w,
        alternating, pow_add]
      ring

private theorem blockWork {n : ℕ} (h : ℝ) (b c : Fin (n + 1) → ℝ)
    (b₀ : b 0 = 0) (b₁ : b (Fin.last n) = 0) (c₀ : c 0 = 0) (c₁ : c (Fin.last n) = 0)
    (u : Fin 2 → Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ ij, blockPressure b c ij * blockFlux h u ij) =
      -(h / 4) * ∑ ij : Fin n × Fin n, ∑ a : Fin 2, blockWeight b c a ij * blockMixed u a ij := by
  let X (i j : Fin n) := blockPressure b c (i, j) *
    (u 0 i.succ j.castSucc + u 0 i.succ j.succ -
      u 0 i.castSucc j.castSucc - u 0 i.castSucc j.succ)
  let Y (i j : Fin n) := blockPressure b c (i, j) *
    (u 1 i.castSucc j.succ + u 1 i.succ j.succ -
      u 1 i.castSucc j.castSucc - u 1 i.succ j.castSucc)
  let W (a : Fin 2) (i j : Fin n) := blockWeight b c a (i, j) * blockMixed u a (i, j)
  have hsplit (i j : Fin n) : blockPressure b c (i, j) * blockFlux h u (i, j) =
      h / 2 * (X i j + Y i j) := by simp only [blockFlux, X, Y]; ring
  have hX : (∑ i, ∑ j, X i j) = -(1 / 2 : ℝ) * ∑ i, ∑ j, W 0 i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [X, W, Finset.mul_sum] using blockWork_x b c c₀ c₁ u i
  have hY : (∑ i, ∑ j, Y i j) = -(1 / 2 : ℝ) * ∑ i, ∑ j, W 1 i j := by
    rw [Finset.sum_comm (f := Y), Finset.sum_comm (f := W 1)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simpa only [Y, W, Finset.mul_sum] using blockWork_y b c b₀ b₁ u j
  have hW : (∑ ij : Fin n × Fin n, ∑ a : Fin 2, blockWeight b c a ij * blockMixed u a ij) =
      (∑ i, ∑ j, W 0 i j) + ∑ i, ∑ j, W 1 i j := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, W, Finset.sum_add_distrib]
  rw [hW]
  simp_rw [Fintype.sum_prod_type, hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, hX, hY]
  ring

private def vertexTent (r : ℕ) (i : Fin (4 * r + 1)) : ℝ :=
  (min i.val (4 * r - i.val) : ℕ)

private theorem vertexTent_zero (r : ℕ) : vertexTent r 0 = 0 := by simp [vertexTent]

private theorem vertexTent_last (r : ℕ) : vertexTent r (Fin.last (4 * r)) = 0 := by
  simp [vertexTent]

private theorem vertexTent_mean_lower {r : ℕ} (i : Fin (4 * r))
    (hl : r ≤ i.val) (hr : i.val < 3 * r) : (r : ℝ) ≤ tentMean (vertexTent r) i := by
  have h₀ : (r : ℝ) ≤ vertexTent r i.castSucc := by
    apply Nat.cast_le.mpr
    change r ≤ min i.val (4 * r - i.val)
    omega
  have h₁ : (r : ℝ) ≤ vertexTent r i.succ := by
    apply Nat.cast_le.mpr
    change r ≤ min (i.val + 1) (4 * r - (i.val + 1))
    omega
  unfold tentMean
  linarith

private theorem vertexTent_jump_sq (r : ℕ) (i : Fin (4 * r)) :
    tentJump (vertexTent r) i ^ 2 ≤ 1 := by
  have hi := i.isLt
  have h₀ : min i.val (4 * r - i.val) ≤ min (i.val + 1) (4 * r - (i.val + 1)) + 1 := by omega
  have h₁ : min (i.val + 1) (4 * r - (i.val + 1)) ≤ min i.val (4 * r - i.val) + 1 := by omega
  have ha : vertexTent r i.castSucc ≤ vertexTent r i.succ + 1 := by
    unfold vertexTent
    exact_mod_cast h₀
  have hb : vertexTent r i.succ ≤ vertexTent r i.castSucc + 1 := by
    unfold vertexTent
    exact_mod_cast h₁
  have ht : |tentJump (vertexTent r) i| ≤ 1 := by
    unfold tentJump
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2

private def tentMass (r : ℕ) : ℝ := ∑ i : Fin (4 * r), tentMean (vertexTent r) i ^ 2
private def tentEnergy (r : ℕ) : ℝ := ∑ i : Fin (4 * r), tentJump (vertexTent r) i ^ 2

private theorem tentMass_lower (r : ℕ) : 2 * (r : ℝ) ^ 3 ≤ tentMass r := by
  let E : Fin (2 * r) ↪ Fin (4 * r) :=
    ⟨fun i => ⟨r + i.val, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have he : ∀ i : Fin (2 * r), (r : ℝ) ≤ tentMean (vertexTent r) (E i) := by
    intro i
    apply vertexTent_mean_lower
    · change r ≤ r + i.val
      omega
    · change r + i.val < 3 * r
      omega
  calc
    _ = ∑ _ : Fin (2 * r), (r : ℝ) ^ 2 := by simp [nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ ∑ i : Fin (2 * r), tentMean (vertexTent r) (E i) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (he i) 2
    _ ≤ _ := by
      rw [← Finset.sum_map Finset.univ E (fun j => tentMean (vertexTent r) j ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private theorem tentEnergy_le (r : ℕ) : tentEnergy r ≤ 4 * (r : ℝ) := by
  calc
    _ ≤ ∑ _ : Fin (4 * r), (1 : ℝ) := Finset.sum_le_sum fun i _ => vertexTent_jump_sq r i
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_mul]

private theorem tentEnergy_le_mass {r : ℕ} (hr : 0 < r) :
    tentEnergy r ≤ (2 / (r : ℝ) ^ 2) * tentMass r := by
  calc
    _ ≤ 4 * (r : ℝ) := tentEnergy_le r
    _ = (2 / (r : ℝ) ^ 2) * (2 * (r : ℝ) ^ 3) := by
      have hn : (r : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tentMass_lower r) (by positivity)

private abbrev TentCells (k r : ℕ) := Fin k × (Fin (4 * r) × Fin (4 * r))

private def tentColumn (r : ℕ) {k : ℕ} (s : Fin k) (i : ℕ) : ℕ := i + (4 * r) * s.val

private theorem tent_width_le {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m) : 4 * r ≤ m :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 1)).trans hfit

private def tentEmbedding {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m) :
    TentCells k r ↪ StokesStepCell m where
  toFun t :=
    let i := 2 * m + tentColumn r t.1 t.2.1.val
    let j := m + t.2.2.val
    ⟨(⟨i, by
      have hd : tentColumn r t.1 t.2.1.val < k * (4 * r) :=
        (finProdFinEquiv (t.1, t.2.1)).isLt
      have hfit' : k * (4 * r) + 4 * r ≤ m := by simpa only [Nat.add_mul, one_mul] using hfit
      dsimp [i]
      omega⟩, ⟨j, by have := t.2.2.isLt; have := tent_width_le hfit; dsimp [j]; omega⟩),
        Or.inl (by dsimp [i]; omega)⟩
  inj' := by
    intro s t h
    have hx := congrArg (fun c : StokesStepCell m => c.val.1.val) h
    have hy := congrArg (fun c : StokesStepCell m => c.val.2.val) h
    have he : (s.1, s.2.1) = (t.1, t.2.1) :=
      finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel hx))
    have h₁ : s.1 = t.1 := congrArg (fun p : Fin k × Fin (4 * r) => p.1) he
    have h₂ : s.2.1 = t.2.1 := congrArg (fun p : Fin k × Fin (4 * r) => p.2) he
    exact Prod.ext h₁ (Prod.ext h₂ (Fin.ext (Nat.add_left_cancel hy)))

private theorem tentEmbedding_coords {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m)
    (t : TentCells k r) :
    (tentEmbedding hfit t).val.1.val = 2 * m + tentColumn r t.1 t.2.1.val ∧
    (tentEmbedding hfit t).val.2.val = m + t.2.2.val := ⟨rfl, rfl⟩

private def tentBlockPressure {r : ℕ} (ij : Fin (4 * r) × Fin (4 * r)) : ℝ :=
  blockPressure (vertexTent r) (vertexTent r) ij

private def tentBlockWeight {r : ℕ} (a : Fin 2) (ij : Fin (4 * r) × Fin (4 * r)) : ℝ :=
  blockWeight (vertexTent r) (vertexTent r) a ij

/-- The trial pressures are the signed tensor averages of one vertex tent
on each of $k$ disjoint downstream blocks, extended by zero to the fitted step. -/
def stokesStepTentPressure {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m) :
    (Fin k → ℝ) →ₗ[ℝ] StokesStepCell m → ℝ where
  toFun a := Function.extend (tentEmbedding hfit) (fun t => a t.1 * tentBlockPressure t.2) 0
  map_add' a b := by
    classical
    funext c
    by_cases hc : ∃ t, tentEmbedding hfit t = c
    · obtain ⟨t, rfl⟩ := hc
      simp [Function.Injective.extend_apply (tentEmbedding hfit).injective, add_mul]
    · simp [Function.extend_apply' _ _ _ hc]
  map_smul' b a := by
    classical
    funext c
    by_cases hc : ∃ t, tentEmbedding hfit t = c
    · obtain ⟨t, rfl⟩ := hc
      simp [Function.Injective.extend_apply (tentEmbedding hfit).injective, mul_assoc]
    · simp [Function.extend_apply' _ _ _ hc]

private theorem tentPressure_apply {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m)
    (a : Fin k → ℝ) (t : TentCells k r) :
    stokesStepTentPressure hfit a (tentEmbedding hfit t) = a t.1 * tentBlockPressure t.2 := by
  simpa only [stokesStepTentPressure, LinearMap.coe_mk, AddHom.coe_mk] using
    Function.Injective.extend_apply (tentEmbedding hfit).injective
      (fun t => a t.1 * tentBlockPressure t.2) 0 t

private theorem tentPressure_zero {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m)
    (a : Fin k → ℝ) (c : StokesStepCell m) (hc : ¬ ∃ t, tentEmbedding hfit t = c) :
    stokesStepTentPressure hfit a c = 0 := by
  simpa only [stokesStepTentPressure, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using
    Function.extend_apply' (fun t => a t.1 * tentBlockPressure t.2) (0 : StokesStepCell m → ℝ) c hc

/-- Nonzero block amplitudes are detected at the center of each subset of
physical cells. The pressure trial dimension is therefore the number of blocks. -/
theorem stokesStepTentPressure_injective {m k r : ℕ} (hr : 0 < r)
    (hfit : (k + 1) * (4 * r) ≤ m) : Function.Injective (stokesStepTentPressure hfit) := by
  let i : Fin (4 * r) := ⟨r, by omega⟩
  have hi : 0 < tentMean (vertexTent r) i := by
    have h : (r : ℝ) ≤ tentMean (vertexTent r) i :=
      vertexTent_mean_lower i le_rfl (by dsimp [i]; omega)
    exact (by positivity : (0 : ℝ) < r).trans_le h
  have hp : tentBlockPressure (i, i) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hi.ne' hi.ne')
  intro a b hab
  funext t
  have h := congrFun hab (tentEmbedding hfit (t, (i, i)))
  rw [tentPressure_apply hfit, tentPressure_apply hfit] at h
  exact mul_right_cancel₀ hp h

private theorem sum_tentPressure {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m)
    (a : Fin k → ℝ) (F : StokesStepCell m → ℝ → ℝ) (hF : ∀ c, F c 0 = 0) :
    (∑ c, F c (stokesStepTentPressure hfit a c)) =
      ∑ t, F (tentEmbedding hfit t) (a t.1 * tentBlockPressure t.2) := by
  classical
  let E := tentEmbedding hfit
  have hs : (∑ c ∈ Finset.univ.map E, F c (stokesStepTentPressure hfit a c)) =
      ∑ c, F c (stokesStepTentPressure hfit a c) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    have hout : ¬ ∃ t, E t = c := fun ⟨t, ht⟩ => hc (Finset.mem_map.mpr ⟨t, by simp, ht⟩)
    rw [tentPressure_zero hfit a c hout, hF]
  rw [← hs, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => by rw [tentPressure_apply hfit]

private theorem tensor_sum {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) :
    (∑ ij : I × J, f ij.1 * g ij.2) = (∑ i, f i) * ∑ j, g j := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, Finset.sum_mul]

private theorem blockPressure_sq_sum (r : ℕ) :
    (∑ ij : Fin (4 * r) × Fin (4 * r), tentBlockPressure ij ^ 2) = tentMass r ^ 2 := by
  simp only [tentBlockPressure, blockPressure, mul_pow, alternating_sq, one_mul]
  rw [tensor_sum (fun (i : Fin (4 * r)) => tentMean (vertexTent r) i ^ 2)
    (fun (j : Fin (4 * r)) => tentMean (vertexTent r) j ^ 2), pow_two]
  rfl

private theorem blockWeight_sq_sum (r : ℕ) :
    (∑ ij : Fin (4 * r) × Fin (4 * r), ∑ a : Fin 2, tentBlockWeight a ij ^ 2) =
      2 * (tentMass r * tentEnergy r) := by
  simp only [Fin.sum_univ_two, tentBlockWeight, blockWeight, ite_true,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), mul_pow, alternating_sq, one_mul,
    Finset.sum_add_distrib]
  rw [tensor_sum (fun (i : Fin (4 * r)) => tentMean (vertexTent r) i ^ 2)
    (fun (j : Fin (4 * r)) => tentJump (vertexTent r) j ^ 2),
    tensor_sum (fun (i : Fin (4 * r)) => tentJump (vertexTent r) i ^ 2)
      (fun (j : Fin (4 * r)) => tentMean (vertexTent r) j ^ 2)]
  change tentMass r * tentEnergy r + tentEnergy r * tentMass r = _
  ring

private theorem stepTentPressure_mass {m k r : ℕ} (hfit : (k + 1) * (4 * r) ≤ m)
    (a : Fin k → ℝ) :
    let p := stokesStepTentPressure hfit a
    p ⬝ᵥ (stokesStepPressureMass m *ᵥ p) =
      stokesStepWidth m ^ 2 * ((∑ s, a s ^ 2) * tentMass r ^ 2) := by
  intro p
  rw [stokesStepPressureMass, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  change (∑ c, p c * p c) = _
  simp only [← pow_two, p]
  rw [sum_tentPressure hfit a (fun _ z => z ^ 2) (fun _ => by norm_num), Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, blockPressure_sq_sum, Finset.sum_mul]

private theorem stepTentWeight_mass {k r : ℕ} (a : Fin k → ℝ) :
    (∑ t : TentCells k r, ∑ b : Fin 2, (a t.1 * tentBlockWeight b t.2) ^ 2) =
      (∑ s, a s ^ 2) * (2 * (tentMass r * tentEnergy r)) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, blockWeight_sq_sum, Finset.sum_mul]

/-- The closed cells carrying a nonzero trial pressure lie in the fixed
interior box $[1,2]\times[0,1/2]$ of the downstream rectangle. -/
theorem stokesStepTentPressure_support_box {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hfit : (k + 1) * (4 * r) ≤ m) (a : Fin k → ℝ) (c : StokesStepCell m)
    (hc : stokesStepTentPressure hfit a c ≠ 0) :
    closure ((stokesStepRectangle hm c).cell : Set V) ⊆
      {x : V | x 0 ∈ Icc 1 2 ∧ x 1 ∈ Icc 0 (1 / 2)} := by
  classical
  have him : ∃ t, tentEmbedding hfit t = c := by
    by_contra h
    exact hc (tentPressure_zero hfit a c h)
  obtain ⟨t, rfl⟩ := him
  have hw : 2 * (4 * r) ≤ m :=
    (Nat.mul_le_mul_right (4 * r) (show 2 ≤ k + 1 by omega)).trans hfit
  have hpos : 0 < stokesStepWidth m := by unfold stokesStepWidth; positivity
  have hmul : (m : ℝ) * stokesStepWidth m = 1 := mul_inv_cancel₀ (by positivity)
  have htwo (i : ℕ) : ((i * m : ℕ) : ℝ) * stokesStepWidth m = i := by
    rw [Nat.cast_mul, mul_assoc, hmul, mul_one]
  have hd : tentColumn r t.1 t.2.1.val < k * (4 * r) :=
    (finProdFinEquiv (t.1, t.2.1)).isLt
  have hcX := (tentEmbedding_coords hfit t).1
  have hcY := (tentEmbedding_coords hfit t).2
  have hf : k * (4 * r) + 4 * r ≤ m := by simpa only [Nat.add_mul, one_mul] using hfit
  have hxL : 2 * m ≤ (tentEmbedding hfit t).val.1.val := by omega
  have hxU : (tentEmbedding hfit t).val.1.val + 1 ≤ 3 * m := by omega
  have hyL : m ≤ (tentEmbedding hfit t).val.2.val := by omega
  have hyU : 2 * ((tentEmbedding hfit t).val.2.val + 1) ≤ 3 * m := by
    have := t.2.2.isLt
    omega
  intro x hx
  have h := (stokesStepRectangle_mem_closure_iff hm _ x).mp hx
  dsimp only at h
  have hL := mul_le_mul_of_nonneg_right (show ((2 * m : ℕ) : ℝ) ≤
    ((tentEmbedding hfit t).val.1.val : ℝ) by exact_mod_cast hxL) hpos.le
  have hR := mul_le_mul_of_nonneg_right (show ((tentEmbedding hfit t).val.1.val : ℝ) + 1 ≤
    ((3 * m : ℕ) : ℝ) by exact_mod_cast hxU) hpos.le
  have hB := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ ((tentEmbedding hfit t).val.2.val : ℝ)
    by exact_mod_cast hyL) hpos.le
  have hT := mul_le_mul_of_nonneg_right (show
    2 * (((tentEmbedding hfit t).val.2.val : ℝ) + 1) ≤
      ((3 * m : ℕ) : ℝ) by exact_mod_cast hyU) hpos.le
  rw [htwo 2] at hL
  rw [htwo 3] at hR hT
  rw [hmul] at hB
  norm_num at hL hR hT
  exact ⟨⟨by linarith only [hL, h.1.1], by linarith only [hR, h.1.2]⟩,
    ⟨by linarith only [hB, h.2.1], by linarith only [hT, h.2.2]⟩⟩

/-- In particular, each closed support cell lies strictly within the
open downstream rectangle, away from both the wall and the outlet. -/
theorem stokesStepTentPressure_support {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hfit : (k + 1) * (4 * r) ≤ m) (a : Fin k → ℝ) (c : StokesStepCell m)
    (hc : stokesStepTentPressure hfit a c ≠ 0) :
    closure ((stokesStepRectangle hm c).cell : Set V) ⊆
      (EuclideanSpace.rect 0 5 (-1) 1 : Set V) := by
  intro x hx
  have h := stokesStepTentPressure_support_box hm hk hfit a c hc hx
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := h
  exact EuclideanSpace.mem_rect.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The actual piecewise constant pressure expansion vanishes almost
everywhere away from the fixed interior tent box. -/
theorem stokesStepTentPressure_ae_zero_outside {m k r : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hfit : (k + 1) * (4 * r) ≤ m) (a : Fin k → ℝ) :
    let K : Set V := {x | x 0 ∈ Icc 1 2 ∧ x 1 ∈ Icc 0 (1 / 2)}
    (stokesRectanglePZeroExpansion (stokesStepQ1Mesh hm) (stokesStepTentPressure hfit a) : V → ℝ)
      =ᵐ[volume.restrict (stepDomain \ K)] 0 := by
  classical
  intro K
  let M := stokesStepQ1Mesh hm
  let p := stokesStepTentPressure hfit a
  let μ := volume.restrict (stepDomain \ K)
  let f (c : StokesStepCell m) := p c • stokesRectanglePressureBasis M c
  have hμ : μ ≤ volume.restrict stepDomain := Measure.restrict_mono Set.sdiff_subset le_rfl
  have hK : IsClosed K :=
    (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hmeas : MeasurableSet (stepDomain \ K) :=
    isOpen_stepDomain.measurableSet.diff hK.measurableSet
  have hlocal (c : StokesStepCell m) : (f c : V → ℝ) =ᵐ[μ]
      fun x => p c * ((M.cells c).cell : Set V).indicator (fun _ => 1) x := by
    have hs := (Lp.coeFn_smul (p c) (stokesRectanglePressureBasis M c)).filter_mono (ae_mono hμ)
    filter_upwards [hs, (stokesRectanglePressureBasis_ae M c).filter_mono (ae_mono hμ)] with x hs he
    rw [hs, Pi.smul_apply, smul_eq_mul, he]
  rw [stokesRectanglePZeroExpansion_apply]
  change (((∑ c, f c) : StokesPressure (⟨stepDomain, isOpen_stepDomain⟩ : Opens V)) : V → ℝ)
    =ᵐ[μ] 0
  filter_upwards [(Lp.coeFn_fun_finsetSum Finset.univ f).filter_mono (ae_mono hμ),
    ae_all_iff.mpr hlocal, ae_restrict_mem hmeas] with x hx hloc hout
  rw [hx]
  change (∑ c, (f c : V → ℝ) x) = 0
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hloc c]
  by_cases hc : p c = 0
  · rw [hc, zero_mul]
  have hxc : x ∉ ((M.cells c).cell : Set V) := fun h =>
    hout.2 (stokesStepTentPressure_support_box hm hk hfit a c hc (subset_closure h))
  rw [Set.indicator_of_notMem hxc, mul_zero]

private def stepBlockVelocity {m k r : ℕ} (z : StokesStepVelocityIndex m → ℝ)
    (s : Fin k) (b : Fin 2) (i j : Fin (4 * r + 1)) : ℝ :=
  stokesStepVelocityNodalData z b (stokesStepVertex m (2 * m + tentColumn r s i.val) (m + j.val))

private theorem tentColumn_next {k r : ℕ} (s : Fin k) (i : ℕ) :
    tentColumn r s (i + 1) = tentColumn r s i + 1 := by
  unfold tentColumn
  omega

private theorem stepBlock_flux {m k r : ℕ} (hm : 0 < m) (hfit : (k + 1) * (4 * r) ≤ m)
    (z : StokesStepVelocityIndex m → ℝ) (t : TentCells k r) :
    (stokesStepDivergence m *ᵥ z) (tentEmbedding hfit t) =
      blockFlux (stokesStepWidth m) (stepBlockVelocity z t.1) t.2 := by
  rw [stokesStepDivergence_mulVec_cellFlux hm]
  simp only [blockFlux, stepBlockVelocity, Fin.val_succ, Fin.val_castSucc,
    (tentEmbedding_coords hfit t).1, (tentEmbedding_coords hfit t).2,
    Nat.add_assoc, tentColumn_next]

private def stepLocalVelocity {m : ℕ} (hm : 0 < m) (z : StokesStepVelocityIndex m → ℝ)
    (b : Fin 2) (c : StokesStepCell m) (i : Fin 4) : ℝ :=
  stokesStepVelocityNodalData z b ((stokesStepRectangle hm c).vertex i)

private def stepLocalEnergy {m : ℕ} (hm : 0 < m) (z : StokesStepVelocityIndex m → ℝ)
    (b : Fin 2) (c : StokesStepCell m) : ℝ :=
  stepLocalVelocity hm z b c ⬝ᵥ (rectangleQ1Stiffness (stokesStepRectangle hm c) *ᵥ
    stepLocalVelocity hm z b c)

private theorem stepLocalEnergy_nonneg {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) (b : Fin 2) (c : StokesStepCell m) :
    0 ≤ stepLocalEnergy hm z b c :=
  squareQ1_cellEnergy_nonneg _ rfl _

private theorem stepCellEnergy_sum {m : ℕ} (hm : 0 < m) (z : StokesStepVelocityIndex m → ℝ) :
    z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z) =
      ∑ b : Fin 2, ∑ c, stepLocalEnergy hm z b c := by
  rw [stokesStepVelocityStiffness_quadratic]
  exact Finset.sum_congr rfl fun b _ =>
    stokesRectangleQ1_gradNorm_sq_eq_cellEnergy_sum
      (stokesStepQ1Mesh hm) (stokesStepVelocityNodalData z b)

private theorem stepBlock_mixed_sq {m k r : ℕ} (hm : 0 < m) (hfit : (k + 1) * (4 * r) ≤ m)
    (z : StokesStepVelocityIndex m → ℝ) (b : Fin 2) (t : TentCells k r) :
    blockMixed (stepBlockVelocity z t.1) b t.2 ^ 2 ≤
      6 * stepLocalEnergy hm z b (tentEmbedding hfit t) := by
  let c := tentEmbedding hfit t
  have h := squareQ1_mixedDifference_sq_le_cellEnergy (stokesStepRectangle hm c) rfl
    (stepLocalVelocity hm z b c)
  change _ ≤ 6 * stepLocalEnergy hm z b c at h
  norm_num [stepLocalVelocity, stokesStepRectangle_vertex, c, (tentEmbedding_coords hfit t).1,
    (tentEmbedding_coords hfit t).2] at h
  simpa only [blockMixed, stepBlockVelocity, Fin.val_succ, Fin.val_castSucc,
    Nat.add_assoc, tentColumn_next] using h

private theorem stepBlock_mixed_sum {m k r : ℕ} (hm : 0 < m) (hfit : (k + 1) * (4 * r) ≤ m)
    (z : StokesStepVelocityIndex m → ℝ) :
    (∑ t : TentCells k r, ∑ b : Fin 2, blockMixed (stepBlockVelocity z t.1) b t.2 ^ 2) ≤
      6 * (z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z)) := by
  classical
  have hle (b : Fin 2) : (∑ t, stepLocalEnergy hm z b (tentEmbedding hfit t)) ≤
      ∑ c, stepLocalEnergy hm z b c := by
    rw [← Finset.sum_map Finset.univ (tentEmbedding hfit) (stepLocalEnergy hm z b)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ =>
      stepLocalEnergy_nonneg hm z b c)
  calc
    _ ≤ ∑ t : TentCells k r, ∑ b : Fin 2, 6 * stepLocalEnergy hm z b (tentEmbedding hfit t) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun b _ => stepBlock_mixed_sq hm hfit z b t
    _ = 6 * ∑ b : Fin 2, ∑ t : TentCells k r, stepLocalEnergy hm z b (tentEmbedding hfit t) := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [stepCellEnergy_sum hm z]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hle b) (by norm_num)

private theorem stepTent_work {m k r : ℕ} (hm : 0 < m) (hfit : (k + 1) * (4 * r) ≤ m)
    (z : StokesStepVelocityIndex m → ℝ) (a : Fin k → ℝ) :
    stokesStepTentPressure hfit a ⬝ᵥ (stokesStepDivergence m *ᵥ z) =
      -(stokesStepWidth m / 4) * ∑ t : TentCells k r, ∑ b : Fin 2,
        (a t.1 * tentBlockWeight b t.2) * blockMixed (stepBlockVelocity z t.1) b t.2 := by
  classical
  rw [dotProduct, sum_tentPressure hfit a
    (fun c p => p * (stokesStepDivergence m *ᵥ z) c) (fun _ => zero_mul _)]
  simp only [stepBlock_flux hm hfit, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let u := stepBlockVelocity (r := r) z s
  let h := stokesStepWidth m
  calc
    _ = a s * ∑ ij, tentBlockPressure ij * blockFlux h u ij := by
      simp only [Finset.mul_sum, mul_assoc, u, h, Fintype.sum_prod_type]
    _ = a s * (-(h / 4) * ∑ ij, ∑ b : Fin 2, tentBlockWeight b ij * blockMixed u b ij) := by
      exact congrArg (fun d : ℝ => a s * d) (blockWork h (vertexTent r) (vertexTent r)
        (vertexTent_zero r) (vertexTent_last r) (vertexTent_zero r) (vertexTent_last r) u)
    _ = -(h / 4) * (a s * ∑ ij, ∑ b : Fin 2, tentBlockWeight b ij * blockMixed u b ij) := by
      ring
    _ = _ := by simp only [Finset.mul_sum, mul_assoc, u, h, Fintype.sum_prod_type]

private theorem stepTentWeight_bound {k r : ℕ} (hr : 0 < r) (a : Fin k → ℝ) :
    (∑ t : TentCells k r, ∑ b : Fin 2, (a t.1 * tentBlockWeight b t.2) ^ 2) ≤
      (4 / (r : ℝ) ^ 2) * ((∑ s, a s ^ 2) * tentMass r ^ 2) := by
  rw [stepTentWeight_mass]
  have hp : 0 ≤ tentMass r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : 0 ≤ ∑ s, a s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ s, a s ^ 2) * (2 * (tentMass r * ((2 / (r : ℝ) ^ 2) * tentMass r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (tentEnergy_le_mass hr) hp) (by norm_num)) hsum
    _ = _ := by ring

/-- A trial pressure has squared divergence work at most $3/(2r^2)$ times
its exact physical pressure mass and the exact velocity gradient energy. -/
theorem stokesStepTentPressure_work_sq {m k r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hfit : (k + 1) * (4 * r) ≤ m) (a : Fin k → ℝ) (z : StokesStepVelocityIndex m → ℝ) :
    let p := stokesStepTentPressure hfit a
    (p ⬝ᵥ (stokesStepDivergence m *ᵥ z)) ^ 2 ≤
      (3 / (2 * (r : ℝ) ^ 2)) * (p ⬝ᵥ (stokesStepPressureMass m *ᵥ p)) *
        (z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z)) := by
  intro p
  let W (t : TentCells k r × Fin 2) := a t.1.1 * tentBlockWeight t.2 t.1.2
  let G (t : TentCells k r × Fin 2) := blockMixed (stepBlockVelocity z t.1.1) t.2 t.1.2
  let P := (∑ s, a s ^ 2) * tentMass r ^ 2
  let A := z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z)
  have hP : 0 ≤ P := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hW : (∑ t, W t ^ 2) ≤ (4 / (r : ℝ) ^ 2) * P := by
    rw [Fintype.sum_prod_type]
    exact stepTentWeight_bound hr a
  have hG : (∑ t, G t ^ 2) ≤ 6 * A := by
    rw [Fintype.sum_prod_type]
    exact stepBlock_mixed_sum hm hfit z
  have hwork : p ⬝ᵥ (stokesStepDivergence m *ᵥ z) =
      -(stokesStepWidth m / 4) * ∑ t, W t * G t := by
    rw [Fintype.sum_prod_type]
    exact stepTent_work hm hfit z a
  calc
    _ = (stokesStepWidth m / 4) ^ 2 * (∑ t, W t * G t) ^ 2 := by rw [hwork, mul_pow, neg_sq]
    _ ≤ (stokesStepWidth m / 4) ^ 2 * ((∑ t, W t ^ 2) * ∑ t, G t ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ W G) (sq_nonneg _)
    _ ≤ (stokesStepWidth m / 4) ^ 2 * (((4 / (r : ℝ) ^ 2) * P) * (6 * A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hW hG (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (by positivity) hP)) (sq_nonneg _)
    _ = _ := by
      rw [stepTentPressure_mass hfit a]
      change _ = (3 / (2 * (r : ℝ) ^ 2)) * (stokesStepWidth m ^ 2 * P) * A
      ring

/-- The physical pressure Schur quadratic satisfies the quadratic tent
bound on every trial vector, with the mass of the unstabilized step pencil. -/
theorem stokesStepTentPressure_schur_le {m k r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hfit : (k + 1) * (4 * r) ≤ m) (a : Fin k → ℝ) :
    let p := stokesStepTentPressure hfit a
    let S := stokesPressureSchur (stokesStepVelocityStiffness hm) (stokesStepDivergence m)
    p ⬝ᵥ (S *ᵥ p) ≤ (3 / (2 * (r : ℝ) ^ 2)) * (p ⬝ᵥ (stokesStepPressureMass m *ᵥ p)) := by
  intro p S
  let A := stokesStepVelocityStiffness hm
  let B := stokesStepDivergence m
  let g := Bᵀ *ᵥ p
  let z := A⁻¹ *ᵥ g
  have hA : A.PosDef := stokesStepVelocityStiffness_posDef hm
  have hSchur : p ⬝ᵥ (S *ᵥ p) = g ⬝ᵥ z := stokesPressureSchur_quadratic A B p
  rw [hSchur]
  by_cases hg : g = 0
  · rw [hg, zero_dotProduct, stepTentPressure_mass hfit a]
    have hm' : 0 ≤ (∑ s, a s ^ 2) * tentMass r ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hm')
  have hz : A *ᵥ z = g := by
    dsimp only [z]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hpos : 0 < g ⬝ᵥ z := by
    simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hg
  have hw := stokesStepTentPressure_work_sq hm hr hfit a z
  change (p ⬝ᵥ (B *ᵥ z)) ^ 2 ≤
    (3 / (2 * (r : ℝ) ^ 2)) * (p ⬝ᵥ (stokesStepPressureMass m *ᵥ p)) *
      (z ⬝ᵥ (A *ᵥ z)) at hw
  rw [← transpose_transpose B, dotProduct_transpose_mulVec, hz, dotProduct_comm z g] at hw
  apply (mul_le_mul_iff_right₀ hpos).mp
  simpa only [pow_two, mul_comm (g ⬝ᵥ z)] using hw

private theorem stepPressureMass_posDef {m : ℕ} (hm : 0 < m) : (stokesStepPressureMass m).PosDef :=
  Matrix.PosDef.one.smul (by unfold stokesStepWidth; positivity)

/-- **Remark 3.31** on the actual fitted backward-facing step. The bottom
$k$ eigenvalues of the physical unstabilized pressure pencil lie in
$(0,3/(2r^2)]$ whenever $k$ interior tent blocks of width $4r$ fit. -/
theorem remark_3_31_step_tentEnvelope_lowEigenvalue {m k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hfit : (k + 1) * (4 * r) ≤ m) :
    have hm₂ : 2 ≤ m := by have := tent_width_le hfit; omega
    have hS := stokesStepSchur_posDef hm₂
    have hQ := stepPressureMass_posDef (show 0 < m by omega)
    ∃ i : Fin (Fintype.card (StokesStepCell m)), i.val + k = Fintype.card (StokesStepCell m) ∧
      ∀ j, i ≤ j → 0 < pencilEigenvalues hS.1 hQ j ∧
        pencilEigenvalues hS.1 hQ j ≤ 3 / (2 * (r : ℝ) ^ 2) := by
  intro hm₂ hS hQ
  have hm : 0 < m := by omega
  let S := stokesPressureSchur (stokesStepVelocityStiffness hm) (stokesStepDivergence m)
  let Q := stokesStepPressureMass m
  let L := stokesStepTentPressure hfit
  let U := LinearMap.range L
  have hu : Module.finrank ℝ U = k := by
    rw [LinearMap.finrank_range_of_inj (stokesStepTentPressure_injective hr hfit)]
    simp
  have hcard : k ≤ Fintype.card (StokesStepCell m) := by
    have h := Submodule.finrank_le U
    rw [hu] at h
    simpa [Module.finrank_pi_fintype] using h
  let i : Fin (Fintype.card (StokesStepCell m)) :=
    ⟨Fintype.card (StokesStepCell m) - k, by omega⟩
  have hpositive (j : Fin (Fintype.card (StokesStepCell m))) :
      0 < pencilEigenvalues hS.1 hQ j := by
    have hs : pencilEigenvalues hS.1 hQ j ∈ pencilSpectrum S Q := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
      exact ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := (mem_pencilSpectrum_iff_exists S Q _).mp hs
    have ha : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv.1
    have hb : 0 < v ⬝ᵥ (Q *ᵥ v) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hv.1
    rw [hv.2, dotProduct_smul, smul_eq_mul] at ha
    exact pos_of_mul_pos_left ha hb.le
  have hupper : pencilEigenvalues hS.1 hQ i ≤ 3 / (2 * (r : ℝ) ^ 2) := by
    apply (isLeast_pencilEigenvalues hS.1 hQ i).2
    refine ⟨U, ?_, ?_⟩
    · change Module.finrank ℝ U = Fintype.card (StokesStepCell m) - i.val
      rw [hu]
      dsimp [i]
      omega
    intro p hp hp₀
    obtain ⟨a, rfl⟩ : ∃ a, L a = p := hp
    have hpQ : 0 < L a ⬝ᵥ (Q *ᵥ L a) := by
      change L a ≠ 0 at hp₀
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp₀
    change (L a ⬝ᵥ (S *ᵥ L a)) / (L a ⬝ᵥ (Q *ᵥ L a)) ≤ 3 / (2 * (r : ℝ) ^ 2)
    rw [div_le_iff₀ hpQ]
    exact stokesStepTentPressure_schur_le hm hr hfit a
  exact ⟨i, by dsimp [i]; omega, fun j hij =>
    ⟨hpositive j, (pencilEigenvalues_antitone hS.1 hQ hij).trans hupper⟩⟩

/-- On the aligned refinement family $m=4(k+1)r$, the bottom $k$ eigenvalues
are bounded by $24(k+1)^2h^2$, where $h$ is the physical mesh width. -/
theorem remark_3_31_step_tentEnvelope_aligned {m k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hgrid : m = (k + 1) * (4 * r)) :
    have hm₂ : 2 ≤ m := by have := tent_width_le hgrid.ge; omega
    have hS := stokesStepSchur_posDef hm₂
    have hQ := stepPressureMass_posDef (show 0 < m by omega)
    ∃ i : Fin (Fintype.card (StokesStepCell m)), i.val + k = Fintype.card (StokesStepCell m) ∧
      ∀ j, i ≤ j → 0 < pencilEigenvalues hS.1 hQ j ∧
        pencilEigenvalues hS.1 hQ j ≤ 24 * ((k : ℝ) + 1) ^ 2 * stokesStepWidth m ^ 2 := by
  intro hm₂ hS hQ
  obtain ⟨i, hi, hs⟩ := remark_3_31_step_tentEnvelope_lowEigenvalue hk hr hgrid.ge
  have hreal : (m : ℝ) = ((k : ℝ) + 1) * (4 * (r : ℝ)) := by exact_mod_cast hgrid
  have he : 3 / (2 * (r : ℝ) ^ 2) =
      24 * ((k : ℝ) + 1) ^ 2 * stokesStepWidth m ^ 2 := by
    unfold stokesStepWidth
    rw [hreal]
    have hrN : (r : ℝ) ≠ 0 := by positivity
    have hkN : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨i, hi, fun j hij => ?_⟩
  simpa only [he] using hs j hij

/-- Every sufficiently fine fitted grid has the quadratic upper bound
$96(k+1)^2h^2$ for its bottom $k$ positive pressure eigenvalues. -/
theorem remark_3_31_step_tentEnvelope_quadratic {m k : ℕ} (hk : 0 < k)
    (hfine : 4 * (k + 1) ≤ m) :
    have hm₂ : 2 ≤ m := by omega
    have hS := stokesStepSchur_posDef hm₂
    have hQ := stepPressureMass_posDef (show 0 < m by omega)
    ∃ i : Fin (Fintype.card (StokesStepCell m)), i.val + k = Fintype.card (StokesStepCell m) ∧
      ∀ j, i ≤ j → 0 < pencilEigenvalues hS.1 hQ j ∧
        pencilEigenvalues hS.1 hQ j ≤ 96 * ((k : ℝ) + 1) ^ 2 * stokesStepWidth m ^ 2 := by
  intro hm₂ hS hQ
  let c := 4 * (k + 1)
  let r := m / c
  have hc : 0 < c := by dsimp [c]; omega
  have hr : 0 < r := Nat.div_pos hfine hc
  have hleft : c * r ≤ m := Nat.mul_div_le m c
  have hright : m ≤ 2 * (c * r) := by
    have hmod := Nat.mod_lt m hc
    have hdiv : m % c + c * r = m := Nat.mod_add_div m c
    have hcr : c ≤ c * r := Nat.le_mul_of_pos_right _ hr
    omega
  have hfit : (k + 1) * (4 * r) ≤ m := by
    calc
      _ = c * r := by dsimp only [c]; ac_rfl
      _ ≤ _ := hleft
  have hcast : (m : ℝ) ≤ 8 * ((k : ℝ) + 1) * (r : ℝ) := by
    have hb : (m : ℝ) ≤ 2 * ((c : ℝ) * (r : ℝ)) := by exact_mod_cast hright
    dsimp only [c] at hb
    push_cast at hb
    nlinarith only [hb]
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m) hcast 2
  have hrpos : (0 : ℝ) < r := by positivity
  have hmpos : (0 : ℝ) < m := by positivity
  have hrate : 3 / (2 * (r : ℝ) ^ 2) ≤
      96 * ((k : ℝ) + 1) ^ 2 * stokesStepWidth m ^ 2 := by
    unfold stokesStepWidth
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * (r : ℝ) ^ 2)
      (by positivity : 0 < (m : ℝ) ^ 2)).mpr
    nlinarith only [hsq]
  obtain ⟨i, hi, hs⟩ := remark_3_31_step_tentEnvelope_lowEigenvalue hk hr hfit
  exact ⟨i, hi, fun j hij => ⟨(hs j hij).1, (hs j hij).2.trans hrate⟩⟩

end
end ElmanSilvesterWathen.Chapter03
