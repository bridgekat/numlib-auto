/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianCheckerboard

/-! # Enclosed Cartesian Q₁–P₀ pressure modes

The two interior velocity tests on each four-cell square connect the
opposite pressure entries. The resulting two parity classes give the
exact constant and checkerboard nullspace.
-/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

private theorem grid_zero_of_diagonals {nx ny : ℕ} (r : ℕ → ℕ → ℝ)
    (hd : ∀ i j, i ≤ nx → j ≤ ny → r (i + 1) (j + 1) = r i j)
    (ha : ∀ i j, i ≤ nx → j ≤ ny → r i (j + 1) = r (i + 1) j)
    (h₀ : r 0 0 = 0) (h₁ : r 1 0 = 0) :
    ∀ i j, i ≤ nx + 1 → j ≤ ny + 1 → r i j = 0 := by
  have h01 : r 0 1 = 0 := (ha 0 0 (by omega) (by omega)).trans h₁
  suffices h : ∀ n i j, n = i + j → i ≤ nx + 1 → j ≤ ny + 1 → r i j = 0 by
    exact fun i j hi hj => h (i + j) i j rfl hi hj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hn hi hj
    rcases i with _ | i
    · rcases j with _ | _ | j
      · exact h₀
      · exact h01
      · rw [ha 0 (j + 1) (by omega) (by omega), hd 0 j (by omega) (by omega)]
        exact ih j (by omega) 0 j (by omega) (by omega) (by omega)
    · rcases j with _ | j
      · rcases i with _ | i
        · exact h₁
        · rw [← ha (i + 1) 0 (by omega) (by omega), hd i 0 (by omega) (by omega)]
          exact ih i (by omega) i 0 (by omega) (by omega) (by omega)
      · rw [hd i j (by omega) (by omega)]
        exact ih (i + j) (by omega) i j rfl (by omega) (by omega)

private theorem grid_of_diagonals {nx ny : ℕ} (p : ℕ → ℕ → ℝ)
    (hd : ∀ i j, i ≤ nx → j ≤ ny → p (i + 1) (j + 1) = p i j)
    (ha : ∀ i j, i ≤ nx → j ≤ ny → p i (j + 1) = p (i + 1) j) :
    ∀ i j, i ≤ nx + 1 → j ≤ ny + 1 →
      p i j = (p 0 0 + p 1 0) / 2 + (p 0 0 - p 1 0) / 2 * (-1 : ℝ) ^ (i + j) := by
  let a := (p 0 0 + p 1 0) / 2
  let b := (p 0 0 - p 1 0) / 2
  let r i j := p i j - (a + b * (-1 : ℝ) ^ (i + j))
  have hr := grid_zero_of_diagonals (nx := nx) (ny := ny) r
    (fun i j hi hj => by
      simp [r, hd i j hi hj, pow_add])
    (fun i j hi hj => by
      have h : i + (j + 1) = i + 1 + j := by omega
      simp only [r, ha i j hi hj, h])
    (by norm_num [r, a, b]; ring)
    (by norm_num [r, a, b]; ring)
  exact fun i j hi hj => sub_eq_zero.mp (hr i j hi hj)

/-- On a Cartesian grid with at least two cells in each direction, the
interior velocity transpose stencil has only the hydrostatic and
checkerboard modes in its kernel. The two mode amplitudes are determined
by the two leftmost pressures on the bottom row. -/
theorem q1p0CartesianPressureTranspose_kernel {nx ny : ℕ} {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (p : Fin (nx + 2) × Fin (ny + 2) → ℝ) :
    q1p0CartesianPressureTranspose hx hy p = 0 ↔
      ∀ i j, p (i, j) =
        (p (0, 0) + p (1, 0)) / 2 +
          (p (0, 0) - p (1, 0)) / 2 * q1p0CartesianCheckerboard (nx + 1) (ny + 1) (i, j) := by
  constructor
  · intro h
    let q (i j : ℕ) := p (Fin.ofNat (nx + 2) i, Fin.ofNat (ny + 2) j)
    have hq (i j : ℕ) (hi : i < nx + 2) (hj : j < ny + 2) :
        q i j = p (⟨i, hi⟩, ⟨j, hj⟩) := by
      dsimp [q]
      congr 1
      apply Prod.ext <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt, hi, hj]
    have he (i j : ℕ) (hi : i ≤ nx) (hj : j ≤ ny) :
        q (i + 1) (j + 1) = q i j ∧ q i (j + 1) = q (i + 1) j := by
      let v : Fin (nx + 1) × Fin (ny + 1) := (⟨i, by omega⟩, ⟨j, by omega⟩)
      have hs (a : Fin 2) : q1p0CartesianPressureTranspose hx hy p v a = 0 :=
        congrFun (congrFun h v) a
      have h0 : hy / 2 * (q i j + q i (j + 1) - q (i + 1) j - q (i + 1) (j + 1)) = 0 := by
        simp only [hq _ _ (by omega : i < nx + 2) (by omega : j < ny + 2),
          hq _ _ (by omega : i < nx + 2) (by omega : j + 1 < ny + 2),
          hq _ _ (by omega : i + 1 < nx + 2) (by omega : j < ny + 2),
          hq _ _ (by omega : i + 1 < nx + 2) (by omega : j + 1 < ny + 2)]
        exact hs 0
      have h1 : hx / 2 * (q i j + q (i + 1) j - q i (j + 1) - q (i + 1) (j + 1)) = 0 := by
        simp only [hq _ _ (by omega : i < nx + 2) (by omega : j < ny + 2),
          hq _ _ (by omega : i < nx + 2) (by omega : j + 1 < ny + 2),
          hq _ _ (by omega : i + 1 < nx + 2) (by omega : j < ny + 2),
          hq _ _ (by omega : i + 1 < nx + 2) (by omega : j + 1 < ny + 2)]
        exact hs 1
      have hz₀ := (mul_eq_zero.mp h0).resolve_left (div_ne_zero hhy two_ne_zero)
      have hz₁ := (mul_eq_zero.mp h1).resolve_left (div_ne_zero hhx two_ne_zero)
      constructor <;> linarith
    intro i j
    have hr := grid_of_diagonals q (fun i j hi hj => (he i j hi hj).1)
      (fun i j hi hj => (he i j hi hj).2) i.val j.val (by omega) (by omega)
    rw [hq _ _ i.isLt j.isLt, hq 0 0 (by omega) (by omega),
      hq 1 0 (by omega) (by omega)] at hr
    exact hr
  · intro h
    let A := (p (0, 0) + p (1, 0)) / 2
    let B := (p (0, 0) - p (1, 0)) / 2
    have hp : p = fun c => A + B * q1p0CartesianCheckerboard (nx + 1) (ny + 1) c :=
      funext fun c => h c.1 c.2
    rw [hp]
    funext v a
    rcases v with ⟨i, j⟩
    fin_cases a <;>
      simp [q1p0CartesianPressureTranspose, q1p0CartesianCheckerboard, pow_add,
        Fin.val_castSucc, Fin.val_succ]

section Physical

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

local notation "V" => FlowSpace 2

private abbrev interiorNode {n : ℕ} (i : Fin n) : Fin (n + 2) := i.succ.castSucc

private theorem adjacent_weighted_sum {n : ℕ} (c : Fin (n + 1) → ℝ)
    (f : Fin (n + 2) → ℝ) (hf₀ : f 0 = 0) (hfN : f (Fin.last (n + 1)) = 0)
    (r s : ℝ) :
    (∑ i : Fin (n + 1), c i * (r * f i.castSucc + s * f i.succ)) =
      ∑ i : Fin n, (c i.succ * r + c i.castSucc * s) * f (interiorNode i) := by
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have hleft : (∑ i : Fin (n + 1), c i * (r * f i.castSucc)) =
      ∑ i : Fin n, (c i.succ * r) * f (interiorNode i) := by
    rw [Fin.sum_univ_succ]
    simp [hf₀, mul_assoc]
  have hright : (∑ i : Fin (n + 1), c i * (s * f i.succ)) =
      ∑ i : Fin n, (c i.castSucc * s) * f (interiorNode i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_last, hfN, mul_zero, add_zero, ← mul_assoc]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun k => c i.castSucc * s * f k) (Fin.ext rfl)
  rw [hleft, hright, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

private theorem scalar_flux_rows {nx ny : ℕ}
    (p : Fin (nx + 1) → Fin (ny + 1) → ℝ)
    (u : Fin (nx + 2) → Fin (ny + 2) → ℝ)
    (h₀ : ∀ j, u 0 j = 0) (hN : ∀ j, u (Fin.last (nx + 1)) j = 0)
    (h'₀ : ∀ i, u i 0 = 0) (h'N : ∀ i, u i (Fin.last (ny + 1)) = 0) :
    (∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), p i j *
      (u i.succ j.castSucc - u i.castSucc j.castSucc + u i.succ j.succ - u i.castSucc j.succ)) =
      ∑ i : Fin nx, ∑ j : Fin ny,
        (p i.castSucc j.castSucc + p i.castSucc j.succ -
          p i.succ j.castSucc - p i.succ j.succ) * u (interiorNode i) (interiorNode j) := by
  have hx (j : Fin (ny + 1)) :
      (∑ i : Fin (nx + 1), p i j *
        (u i.succ j.castSucc - u i.castSucc j.castSucc + u i.succ j.succ - u i.castSucc j.succ)) =
        ∑ i : Fin nx, (p i.castSucc j - p i.succ j) *
          (u (interiorNode i) j.castSucc + u (interiorNode i) j.succ) := by
    convert adjacent_weighted_sum (fun i => p i j) (fun i => u i j.castSucc + u i j.succ)
      (by simp [h₀]) (by simp [hN]) (-1) 1 using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hy (i : Fin nx) :
      (∑ j : Fin (ny + 1), (p i.castSucc j - p i.succ j) *
        (u (interiorNode i) j.castSucc + u (interiorNode i) j.succ)) =
        ∑ j : Fin ny, (p i.castSucc j.castSucc + p i.castSucc j.succ -
          p i.succ j.castSucc - p i.succ j.succ) * u (interiorNode i) (interiorNode j) := by
    convert adjacent_weighted_sum (fun j => p i.castSucc j - p i.succ j) (u (interiorNode i))
      (h'₀ _) (h'N _) 1 1 using 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_comm]
  simp_rw [hx]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hy i

set_option maxHeartbeats 5000000 in
-- The fitted face fluxes are collected by interior node and component.
/-- The physical Cartesian Q₁–P₀ pressure work equals the transpose stencil
paired with the interior nodal velocities. The fitted corner labels are
ordered counterclockwise from the southwest corner. -/
theorem stokesQ1P0CartesianPressureForm_eq_stencil
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 1) × Fin (ny + 1)))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (nx + 2) → Fin (ny + 2) → V)
    {hx hy : ℝ}
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : Fin (nx + 1) × Fin (ny + 1) → ℝ) (v : Fin 2 → V → ℝ)
    (hbₓ : ∀ a j, v a (P 0 j) = 0 ∧ v a (P (Fin.last (nx + 1)) j) = 0)
    (hbᵧ : ∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (ny + 1))) = 0) :
    stokesPressureForm D (stokesRectanglePZeroExpansion M p)
      (WithLp.toLp 2 fun k => M.q1Interp (v k)) =
      ∑ i : Fin nx, ∑ j : Fin ny, ∑ a : Fin 2,
        q1p0CartesianPressureTranspose hx hy p (i, j) a *
          v a (P (interiorNode i) (interiorNode j)) := by
  let U : StokesVelocity D := WithLp.toLp 2 fun k => M.q1Interp (v k)
  let u (a : Fin 2) (i : Fin (nx + 2)) (j : Fin (ny + 2)) := v a (P i j)
  let X (i : Fin (nx + 1)) (j : Fin (ny + 1)) :=
    u 0 i.succ j.castSucc - u 0 i.castSucc j.castSucc + u 0 i.succ j.succ - u 0 i.castSucc j.succ
  let Y (i : Fin (nx + 1)) (j : Fin (ny + 1)) :=
    u 1 i.castSucc j.succ - u 1 i.castSucc j.castSucc + u 1 i.succ j.succ - u 1 i.succ j.castSucc
  have hlen (i : Fin (nx + 1) × Fin (ny + 1)) (a : Fin 4) :
      ‖(M.cells i).vertex (PoissonRectangle.edgeEnd a) -
        (M.cells i).vertex (PoissonRectangle.edgeStart a)‖ =
        poissonRectangleSideLength (M.cells i) a := by
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos _ _)]
    simp [EuclideanSpace.single]
  have hrows (i : Fin (nx + 1)) (j : Fin (ny + 1)) :
      (∫ x in ((M.cells (i, j)).cell : Set V), stokesDivergence D U x) =
        hy / 2 * X i j + hx / 2 * Y i j := by
    rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R (i, j) v]
    simp only [hlen]
    norm_num [Fin.sum_univ_succ, poissonRectangleSideNormalSign, poissonRectangleSideLength,
      poissonRectangleSideTangent, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hcorner, hw, hh, X, Y, u, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  let T := q1p0CartesianPressureTranspose hx hy p
  have hX :
      (∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), p (i, j) * (hy / 2 * X i j)) =
        ∑ i : Fin nx, ∑ j : Fin ny, T (i, j) 0 * u 0 (interiorNode i) (interiorNode j) := by
    convert scalar_flux_rows (fun i j => p (i, j) * (hy / 2)) (u 0)
      (fun j => (hbₓ 0 j).1) (fun j => (hbₓ 0 j).2)
      (fun i => (hbᵧ 0 i).1) (fun i => (hbᵧ 0 i).2) using 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [X]
        ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change hy / 2 * _ * _ = _
        ring
  have hY :
      (∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), p (i, j) * (hx / 2 * Y i j)) =
        ∑ i : Fin nx, ∑ j : Fin ny, T (i, j) 1 * u 1 (interiorNode i) (interiorNode j) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    convert scalar_flux_rows (fun j i => p (i, j) * (hx / 2)) (fun j i => u 1 i j)
      (fun i => (hbᵧ 1 i).1) (fun i => (hbᵧ 1 i).2)
      (fun j => (hbₓ 1 j).1) (fun j => (hbₓ 1 j).2) using 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        simp only [Y]
        ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        change hx / 2 * _ * _ = _
        ring
  change stokesPressureForm D (stokesRectanglePZeroExpansion M p) U =
    ∑ i : Fin nx, ∑ j : Fin ny, ∑ a : Fin 2, T (i, j) a * u a (interiorNode i) (interiorNode j)
  rw [stokesRectanglePZeroExpansion_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    stokesRectanglePressureBasis_pressureForm_eq_cellIntegral, Fintype.sum_prod_type,
    hrows, mul_add, Finset.sum_add_distrib, Fin.sum_univ_two]
  rw [hX, hY]

private theorem interiorNode_ne_zero {n : ℕ} (i : Fin n) : interiorNode i ≠ 0 := by
  intro he
  have hv := congrArg Fin.val he
  simp [interiorNode] at hv

private theorem interiorNode_ne_last {n : ℕ} (i : Fin n) :
    interiorNode i ≠ Fin.last (n + 1) := by
  intro he
  have hv := congrArg Fin.val he
  simp only [interiorNode, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv
  omega

private theorem interiorNode_injective (n : ℕ) : Function.Injective (@interiorNode n) :=
  (Fin.castSucc_injective _).comp (Fin.succ_injective _)

set_option maxHeartbeats 2600000 in
-- Interior nodal data test every row independently in the fitted space.
/-- On a fitted enclosed Cartesian mesh, the physical piecewise constant
pressures with zero work against all homogeneous nodal Q₁ velocities
are precisely the constant and checkerboard modes. -/
theorem stokesQ1P0CartesianPressureKernel
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 2) × Fin (ny + 2)))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (nx + 3) → Fin (ny + 3) → V)
    (hP : Function.Injective fun ij : Fin (nx + 3) × Fin (ny + 3) => P ij.1 ij.2)
    {hx hy : ℝ}
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : Fin (nx + 2) × Fin (ny + 2) → ℝ) :
    (∀ v : Fin 2 → V → ℝ,
      (∀ a j, v a (P 0 j) = 0 ∧ v a (P (Fin.last (nx + 2)) j) = 0) →
      (∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (ny + 2))) = 0) →
      stokesPressureForm D (stokesRectanglePZeroExpansion M p)
        (WithLp.toLp 2 fun k => M.q1Interp (v k)) = 0) ↔
      ∀ i j, p (i, j) =
        (p (0, 0) + p (1, 0)) / 2 +
          (p (0, 0) - p (1, 0)) / 2 * q1p0CartesianCheckerboard (nx + 1) (ny + 1) (i, j) := by
  classical
  have hxn : hx ≠ 0 := (hw (0, 0)) ▸ (M.cells (0, 0)).width_pos.ne'
  have hyn : hy ≠ 0 := (hh (0, 0)) ▸ (M.cells (0, 0)).height_pos.ne'
  rw [← q1p0CartesianPressureTranspose_kernel hxn hyn p]
  constructor
  · intro hv
    funext ij a
    rcases ij with ⟨i, j⟩
    let v (b : Fin 2) (x : V) := if x = P (interiorNode i) (interiorNode j) ∧ b = a then
      (1 : ℝ) else 0
    have vx (b : Fin 2) (l : Fin (ny + 3)) :
        v b (P 0 l) = 0 ∧ v b (P (Fin.last (nx + 2)) l) = 0 := by
      have h₀ : P 0 l ≠ P (interiorNode i) (interiorNode j) :=
        fun h => interiorNode_ne_zero i
          (congrArg Prod.fst (@hP (0, l) (interiorNode i, interiorNode j) h)).symm
      have hN : P (Fin.last (nx + 2)) l ≠ P (interiorNode i) (interiorNode j) :=
        fun h => interiorNode_ne_last i
          (congrArg Prod.fst (@hP (Fin.last (nx + 2), l) (interiorNode i, interiorNode j) h)).symm
      exact ⟨ite_eq_right (fun h => h₀ h.1), ite_eq_right (fun h => hN h.1)⟩
    have vy (b : Fin 2) (k : Fin (nx + 3)) :
        v b (P k 0) = 0 ∧ v b (P k (Fin.last (ny + 2))) = 0 := by
      have h₀ : P k 0 ≠ P (interiorNode i) (interiorNode j) :=
        fun h => interiorNode_ne_zero j
          (congrArg Prod.snd (@hP (k, 0) (interiorNode i, interiorNode j) h)).symm
      have hN : P k (Fin.last (ny + 2)) ≠ P (interiorNode i) (interiorNode j) :=
        fun h => interiorNode_ne_last j
          (congrArg Prod.snd (@hP (k, Fin.last (ny + 2)) (interiorNode i, interiorNode j) h)).symm
      exact ⟨ite_eq_right (fun h => h₀ h.1), ite_eq_right (fun h => hN h.1)⟩
    have he := hv v vx vy
    rw [stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p v vx vy] at he
    have hs (k : Fin (nx + 1)) (l : Fin (ny + 1)) (b : Fin 2) :
        v b (P (interiorNode k) (interiorNode l)) =
          if k = i then (if l = j then (if b = a then 1 else 0) else 0) else 0 := by
      have hp : P (interiorNode k) (interiorNode l) = P (interiorNode i) (interiorNode j) ↔
          k = i ∧ l = j := by
        constructor
        · intro h
          have hpairs := @hP (interiorNode k, interiorNode l) (interiorNode i, interiorNode j) h
          exact ⟨interiorNode_injective _ (congrArg Prod.fst hpairs),
            interiorNode_injective _ (congrArg Prod.snd hpairs)⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      simp only [v, hp, ite_and]
    have hout : q1p0CartesianPressureTranspose hx hy p (i, j) a = 0 := by
      simpa only [hs, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he
    exact hout
  · intro h v h₁ h₂
    rw [stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p v h₁ h₂, h]
    simp

end Physical

end

end ElmanSilvesterWathen.Chapter03
