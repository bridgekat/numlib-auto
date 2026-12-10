/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LineSearch

/-!
# Existence of modified smoothing cycles
-/

open Set Filter
open scoped Topology

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A modified inner cycle beginning at a nonsolution reaches an exit
in finitely many steps, as in Proposition 11.8.7 of [facchinei2003finite]. -/
theorem exists_smoothingCycle (s : SmoothingSearchParameters) (hρ₁ : 0 < s.ρ₁)
    (G F : E → E) {ε : P} (hε : ε ≠ 0) (x : E) (hx : G x ≠ 0) (hF : ContDiff ℝ 1 F) :
    ∃ z, smoothingCycle s G F ε x z := by
  classical
  have hex (y : E) : ∃ zdi : E × E × ℕ, smoothingInnerStep s G F x y zdi.1 zdi.2.1 zdi.2.2 := by
    obtain ⟨z, d, i, h⟩ := exists_smoothingInnerStep s G F x y (hF.differentiable one_ne_zero y)
    exact ⟨(z, d, i), h⟩
  let next (y : E) := Classical.choose (hex y)
  let y : ℕ → E := Nat.rec x (fun _ z => (next z).1)
  let d (j : ℕ) := (next (y j)).2.1
  let i (j : ℕ) := (next (y j)).2.2
  have hs (j : ℕ) : smoothingInnerStep s G F x (y j) (y (j + 1)) (d j) (i j) :=
    Classical.choose_spec (hex (y j))
  have hev := proposition_11_8_7 s hρ₁ G F hε x hF hs
  let j := Nat.find hev
  have hno (k : ℕ) (hk₁ : 0 < k) (hk₂ : k < j + 1) : ¬ smoothingInnerExit s G F ε x (y k) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁.ne'
    exact Nat.find_min hev (Nat.lt_of_succ_lt_succ hk₂)
  refine ⟨y (j + 1), j + 1, y, d, i, Nat.succ_pos _, rfl, rfl, ?_, hno, Nat.find_spec hev⟩
  intro k hk
  refine ⟨?_, hs k⟩
  by_cases hk₀ : k = 0
  · rw [hk₀]
    exact hx
  · intro hzero
    apply hno k (Nat.pos_of_ne_zero hk₀) hk
    right
    unfold smoothingHalves
    rw [hzero, norm_zero]
    positivity

/-- With the modified safeguard, every initialized smoothing problem
without an exact solution admits an infinite outer run. -/
theorem exists_algorithm_11_8_6_of_no_zero (s : SmoothingSearchParameters) (hρ₁ : 0 < s.ρ₁)
    {G : E → E} {S : P → E → E} {P₀ : Set P} (hS : IsSmoothingOn S G P₀ univ)
    (hG : ∀ x, G x ≠ 0) (x₀ : E) (ε₀ : P) (hp₀ : ε₀ ∈ P₀) (hne : ε₀ ≠ 0) :
    ∃ (x : ℕ → E) (ε : ℕ → P), x 0 = x₀ ∧ ε 0 = ε₀ ∧ algorithm_11_8_6 s G S P₀ x ε := by
  classical
  let State := E × {p : P // p ∈ P₀ ∧ p ≠ 0}
  have hex (z : State) : ∃ w : State,
      smoothingCycle s G (S z.2.1) z.2.1 z.1 w.1 ∧
      ‖w.2.1‖ ≤ min ((1 / 2) * ‖z.2.1‖) (squaredResidualMerit G w.1) := by
    have hs := contDiffOn_univ.mp (hS.contDiffOn z.2.2.1 z.2.2.2)
    obtain ⟨w, hw⟩ := exists_smoothingCycle s hρ₁ G (S z.2.1) z.2.2.2 z.1 (hG z.1) hs
    have hb : 0 < min ((1 / 2) * ‖z.2.1‖) (squaredResidualMerit G w) :=
      lt_min (mul_pos (by norm_num) (norm_pos_iff.mpr z.2.2.2))
        (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (hG w))))
    obtain ⟨p, hp, ht⟩ := hS.exists_nonzero_sequence
    have ht' : Tendsto (fun k => ‖p k‖) atTop (𝓝 0) := by simpa using ht.norm
    obtain ⟨k, hk⟩ := (ht'.eventually (ge_mem_nhds hb)).exists
    exact ⟨(w, ⟨p k, hp k⟩), hw, hk⟩
  let next (z : State) := Classical.choose (hex z)
  let z : ℕ → State := Nat.rec (x₀, ⟨ε₀, hp₀, hne⟩) (fun _ z => next z)
  exact ⟨fun k => (z k).1, fun k => (z k).2.1, rfl, rfl,
    fun k => ⟨(z k).2.2.1, (z k).2.2.2, hG _⟩,
    fun k => Classical.choose_spec (hex (z k))⟩

end FacchineiPang.Chapter11
