/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAttachmentGeometry

/-! # The alternating pressure of a Taylor–Hood brick attached through one face -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace Matrix Set

noncomputable section

/-- The cell divergence rows with the common sixfold interval normalization
in each coordinate. This sign gives the positive derivative pairing. -/
def stokesUnitBrickQ2Q1PressureRow (a : Fin 3 → Fin 3) (j : Fin 3)
    (p : (Fin 3 → Fin 2) → ℝ) : ℝ :=
  ∑ b, (∏ i, if i = j then stokesUnitP2P1Derivative (a i) (b i)
    else stokesUnitP2P1Mass (a i) (b i)) * p b

private def extensionPressureFactor (i : Fin 3) (b : Fin 2) : ℝ :=
  if i = 0 then (if b = 0 then 0 else 1) else (if b = 0 then 1 else -1)

/-- Zero pressure coefficients on the attached face and alternating
coefficients at the four opposite vertices. -/
def stokesBrickFaceExtensionPressure (b : Fin 3 → Fin 2) : ℝ :=
  ∏ i, extensionPressureFactor i (b i)

/-- The pressure on the attached face has all four nodal values zero. -/
theorem stokesBrickFaceExtensionPressure_zero_on_attachedFace (b : Fin 3 → Fin 2)
    (hb : b 0 = 0) : stokesBrickFaceExtensionPressure b = 0 := by
  unfold stokesBrickFaceExtensionPressure
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
  simp [extensionPressureFactor, hb]

/-- The attached pressure is a genuine alternating mode. -/
theorem stokesBrickFaceExtensionPressure_nonconstant :
    ¬ ∃ r : ℝ, ∀ b, stokesBrickFaceExtensionPressure b = r := by
  rintro ⟨r, hr⟩
  have hzero := hr (fun _ => 0)
  have hone := hr (fun i => if i = 0 then 1 else 0)
  norm_num [stokesBrickFaceExtensionPressure, extensionPressureFactor, Fin.prod_univ_succ]
    at hzero hone
  exact zero_ne_one (hzero.trans hone.symm)

/-- Every quadratic velocity node whose two tangential coordinates are
midpoints is blind to this pressure, for all three velocity components. -/
theorem stokesUnitBrickQ2Q1PressureRow_faceExtension (a : Fin 3 → Fin 3) (j : Fin 3)
    (h₁ : a 1 = 1) (h₂ : a 2 = 1) :
    stokesUnitBrickQ2Q1PressureRow a j stokesBrickFaceExtensionPressure = 0 := by
  classical
  unfold stokesUnitBrickQ2Q1PressureRow stokesBrickFaceExtensionPressure
  simp_rw [← Finset.prod_mul_distrib]
  let f (i : Fin 3) (b : Fin 2) : ℝ :=
    (if i = j then stokesUnitP2P1Derivative (a i) b else stokesUnitP2P1Mass (a i) b) *
      extensionPressureFactor i b
  change (∑ b : Fin 3 → Fin 2, ∏ i, f i (b i)) = 0
  rw [← Fintype.prod_sum f]
  obtain ⟨d, hdj, hd0, ha⟩ : ∃ d : Fin 3, d ≠ j ∧ d ≠ 0 ∧ a d = 1 := by
    fin_cases j
    · exact ⟨1, by decide, by decide, h₁⟩
    · exact ⟨2, by decide, by decide, h₂⟩
    · exact ⟨1, by decide, by decide, h₁⟩
  apply Finset.prod_eq_zero (Finset.mem_univ d)
  norm_num [f, ite_eq_right hdj, ha, Fin.sum_univ_two, stokesUnitP2P1Mass,
    extensionPressureFactor, hd0]

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The physical continuous pressure that vanishes on the old plate and is
trilinear on the attached brick. -/
def stokesBrickPlateAppendPressure (x : V) : ℝ :=
  max (x 0 - 1) 0 * (1 - 2 * x 1) * (1 - 2 * x 2)

/-- The old plate pressure and the attached trilinear pressure agree across
all contacts, including along the attaching face. -/
theorem stokesBrickPlateAppendPressure_continuous : Continuous stokesBrickPlateAppendPressure := by
  have h (a : Fin 3) : Continuous (fun x : V => x a) := (EuclideanSpace.proj a).continuous
  unfold stokesBrickPlateAppendPressure
  exact ((((h 0).sub continuous_const).max continuous_const).mul
    (continuous_const.sub (continuous_const.mul (h 1)))).mul
    (continuous_const.sub (continuous_const.mul (h 2)))

/-- The pressure supported on the attachment vanishes on the closed old plate. -/
theorem stokesBrickPlateAppendPressure_zero_of_le (x : V) (hx : x 0 ≤ 1) :
    stokesBrickPlateAppendPressure x = 0 := by
  rw [stokesBrickPlateAppendPressure, max_eq_right (sub_nonpos.mpr hx), zero_mul, zero_mul]

/-- The alternating array contains the values of the physical pressure at
the eight vertices of the attached brick. -/
theorem stokesBrickFaceExtensionPressure_eq_physical (b : Fin 3 → Fin 2) :
    stokesBrickFaceExtensionPressure b = stokesBrickPlateAppendPressure
      (stokesBrickAppendNode (fun i => if b i = 0 then 0 else 2)) := by
  let a (i : Fin 3) : Fin 3 := if b i = 0 then 0 else 2
  change stokesBrickFaceExtensionPressure b =
    stokesBrickPlateAppendPressure (stokesBrickAppendNode a)
  have hx (i : Fin 3) : stokesBrickAppendNode a i =
      (if i = 0 then 1 else 0) + (if b i = 0 then 0 else 1) := by
    by_cases h : b i = 0 <;> norm_num [stokesBrickAppendNode, a, h, stokesUnitIntervalQ2Node]
  by_cases h₀ : b 0 = 0 <;> by_cases h₁ : b 1 = 0 <;> by_cases h₂ : b 2 = 0 <;>
    norm_num [stokesBrickFaceExtensionPressure, Fin.prod_univ_succ,
      stokesBrickPlateAppendPressure, extensionPressureFactor, hx, h₀, h₁, h₂]

/-- Only the pressure on the new cell contributes to the weak pairing. This
is the sum over its incidences with an assembled velocity test node. -/
def stokesBrickPlateAppendPressureRow (x : V) (j : Fin 3) : ℝ :=
  ∑ a : Fin 3 → Fin 3, if stokesBrickAppendNode a = x then
    stokesUnitBrickQ2Q1PressureRow a j stokesBrickFaceExtensionPressure else 0

/-- The appended pressure lies in the kernel of every free velocity row of
the combined patch. -/
theorem stokesBrickPlateAppendPressureRow_eq_zero (x : V)
    (hx : x ∈ (stokesBrickPlateAppendDomain : Set V)) (j : Fin 3) :
    stokesBrickPlateAppendPressureRow x j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : stokesBrickAppendNode a = x
  · rw [ite_eq_left ha]
    obtain ⟨_, h₁, h₂⟩ := (stokesBrickAppendNode_mem_domain_iff a).1 (ha.symm ▸ hx)
    exact stokesUnitBrickQ2Q1PressureRow_faceExtension a j h₁ h₂
  · rw [ite_eq_right ha]

end
end ElmanSilvesterWathen.Chapter03
