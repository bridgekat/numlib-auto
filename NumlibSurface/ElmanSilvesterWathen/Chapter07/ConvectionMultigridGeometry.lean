/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Prod.Lex.Basic
import Numlib.Approximation.Partition
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03

/-!
# Elman, Silvester and Wathen, Chapter 7: Perturbation and sweep geometry for convection–diffusion multigrid

This module accompanies Chapter 7 of [elman2014finite]. The classical symmetric reference operator
and its lower-order perturbation in §7.3.4 of [elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian Prod.Lex

namespace ElmanSilvesterWathen.Chapter07

open Chapter06

noncomputable section

/-- The classical symmetric reference operator and its lower-order
perturbation in §7.3.4 of [elman2014finite]. -/
def convectionDiffusionPerturbation {n : ℕ} (ε : ℝ) (w : FlowSpace n → FlowSpace n)
    (u : FlowSpace n → ℝ) : (FlowSpace n → ℝ) × (FlowSpace n → ℝ) :=
  (fun x => -ε * Δ u x + u x, fun x => classicalConvection w u x - u x)

/-- The zero-order terms in the two parts cancel exactly. -/
theorem convectionDiffusionPerturbation_add {n : ℕ} (ε : ℝ) (w : FlowSpace n → FlowSpace n)
    (u : FlowSpace n → ℝ) :
    (convectionDiffusionPerturbation ε w u).1 +
      (convectionDiffusionPerturbation ε w u).2 = convectionDiffusionOperator ε w u := by
  funext x
  change (-ε * Δ u x + u x) + (classicalConvection w u x - u x) =
    -ε * Δ u x + classicalConvection w u x
  ring

section Variational

variable {n : ℕ} (Ω : Opens (FlowSpace n))

local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "ι₂" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)) 1 2 Ω volume

/-- The variational split uses a reaction–diffusion reference problem.
The same mass form is subtracted from the convection term. -/
theorem convectionDiffusionPerturbation_weak (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ (volume.restrict (Ω : Set (FlowSpace n)))) (u v : H) :
    let a (z t : H) := ε * Elliptic.dirichletForm Ω z t + ⟪ι₂ z, ι₂ t⟫_ℝ
    let g (z t : H) := convectionForm Ω w z t - ⟪ι₂ z, ι₂ t⟫_ℝ
    a u v = a v u ∧ a u v + g u v = convectionDiffusionForm Ω ε w u v := by
  dsimp only
  constructor
  · have hs : Elliptic.dirichletForm Ω u v = Elliptic.dirichletForm Ω v u := by
      simpa using (Elliptic.dirichletForm_isHermitian Ω u v)
    rw [real_inner_comm (ι₂ u), hs]
  · rw [convectionDiffusionForm_apply]
    ring

end Variational

private def sweepCoordinate (reverse : Bool) (x : ℝ) : ℝ := if reverse then -x else x

private theorem sweepCoordinate_injective (reverse : Bool) :
    Function.Injective (sweepCoordinate reverse) := by
  cases reverse
  · exact fun _ _ h => h
  · exact neg_injective

/-- **Remark 7.11** of [elman2014finite]. For a horizontal sweep sort by
$y$ first and $x$ second. For a vertical sweep exchange the priorities.
Either axis can be traversed in reverse. Distinct mesh nodes have distinct
coordinate pairs. -/
@[instance_reducible] def remark_7_11 {ι : Type*} (node : ι → Fin 2 → ℝ)
    (hn : Function.Injective node) (horizontal reverseX reverseY : Bool) : LinearOrder ι := by
  let key (i : ι) : ℝ ×ₗ ℝ :=
    let x := sweepCoordinate reverseX (node i 0)
    let y := sweepCoordinate reverseY (node i 1)
    toLex (if horizontal then (y, x) else (x, y))
  refine LinearOrder.lift' key (fun i j h => hn ?_)
  have he := toLex.injective h
  have h0 : node i 0 = node j 0 := by
    apply sweepCoordinate_injective reverseX
    cases horizontal
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have h1 : node i 1 = node j 1 := by
    apply sweepCoordinate_injective reverseY
    cases horizontal
    · exact congrArg Prod.snd he
    · exact congrArg Prod.fst he
  funext k
  fin_cases k
  · exact h0
  · exact h1

/-- Forward horizontal ordering uses increasing $y$, breaking ties by
increasing $x$. -/
theorem remark_7_11_horizontal_lt {ι : Type*} (node : ι → Fin 2 → ℝ)
    (hn : Function.Injective node) (i j : ι) :
    letI : LinearOrder ι := remark_7_11 node hn true false false
    i < j ↔ node i 1 < node j 1 ∨ node i 1 = node j 1 ∧ node i 0 < node j 0 := by
  exact Prod.Lex.toLex_lt_toLex

/-- The geometrical strip convention includes each right endpoint and
assigns the first endpoint to the first strip. -/
def convectionDiffusionStrip (x : ℕ → ℝ) {n : ℕ} (i : Fin n) : Set ℝ :=
  {t | t ∈ Icc (x i) (x (i + 1)) ∧ (x i < t ∨ i.val = 0)}

/-- Every coordinate in the partition belongs to exactly one strip.
This gives a disjoint block grouping even when a mesh point lies on a divider. -/
theorem existsUnique_convectionDiffusionStrip {a b t : ℝ} {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition a b n x) (hn : 1 ≤ n) (ht : t ∈ Icc a b) :
    ∃! i : Fin n, t ∈ convectionDiffusionStrip x i := by
  obtain ⟨k, hk, hkn, ht', hfirst⟩ := hx.exists_mem_panel hn ht
  let i : Fin n := ⟨k - 1, by omega⟩
  have hik : i.val + 1 = k := by dsimp [i]; omega
  have hi : t ∈ convectionDiffusionStrip x i := by
    change t ∈ Icc (x (k - 1)) (x (i.val + 1)) ∧ (x (k - 1) < t ∨ k - 1 = 0)
    rw [hik]
    exact ⟨ht', hfirst.imp_right (by omega)⟩
  refine ⟨i, hi, fun j hj => ?_⟩
  have hdisjoint (u v : Fin n) (hu : t ∈ convectionDiffusionStrip x u)
      (hv : t ∈ convectionDiffusionStrip x v) (h : u < v) : False := by
    rcases hv.2 with hlow | hzero
    · have hm := hx.mono (i := u.val + 1) (j := v.val) (by omega) v.isLt.le
      exact (not_lt_of_ge (hu.1.2.trans hm)) hlow
    · change u.val < v.val at h
      omega
  rcases lt_trichotomy j i with h | h | h
  · exact (hdisjoint j i hj hi h).elim
  · exact h
  · exact (hdisjoint i j hi hj h).elim

end
end ElmanSilvesterWathen.Chapter07
