/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Mass matrices on homogeneous conforming nodal spaces

This module accompanies Chapter 1 of [elman2014finite]. View a homogeneous finite element basis as a
basis of its image in $H^1$.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set TopologicalSpace Matrix SobolevMultiIndex
open scoped Matrix InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)}

local notation "V" => FlowSpace d
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "H₀" => SobolevEuclideanZero d 1 2 Ω

/-- View a homogeneous finite element basis as a basis of its image in $H^1$. -/
def poissonHomogeneousBasis {N : Type*} {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S) :
    Module.Basis N ℝ (S.map (H₀).subtype) :=
  B.map (Submodule.equivMapOfInjective (H₀).subtype Subtype.val_injective S)

/-- The volume Gram matrix of a basis of the homogeneous energy space. -/
def poissonHomogeneousMassMatrix {N : Type*} {S : Submodule ℝ H₀}
    (B : Module.Basis N ℝ S) : Matrix N N ℝ :=
  poissonMassMatrix (poissonHomogeneousBasis B)

/-- Expansion through the ambient basis gives the corresponding homogeneous expansion. -/
theorem poissonHomogeneousBasis_sum {N : Type*} [Fintype N] [DecidableEq N]
    {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S) (F : (N → ℝ) →ₗ[ℝ] H₀)
    (hb : ∀ i, (B i).val = F (Pi.single i 1)) (a : N → ℝ) :
    (∑ i, a i • (poissonHomogeneousBasis B i : H)) = (F a).val := by
  have ha : (∑ i, a i • Pi.single i (1 : ℝ)) = a := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ N).sum_repr a
  let L := (H₀).subtype.comp F
  calc
    _ = ∑ i, a i • L (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      change a i • (B i).val.val = a i • (F (Pi.single i 1)).val
      rw [hb]
    _ = L a := by simp only [← map_smul, ← map_sum, ha]
    _ = _ := rfl

/-- Integrate the squared physical representative of a homogeneous
nodal coefficient expansion to obtain its mass quadratic form. -/
theorem poissonHomogeneousMassMatrix_quadratic {N : Type*} [Fintype N] [DecidableEq N]
    {S : Submodule ℝ H₀} (B : Module.Basis N ℝ S) (F : (N → ℝ) →ₗ[ℝ] H₀)
    (hb : ∀ i, (B i).val = F (Pi.single i 1)) (a : N → ℝ) (g : V → ℝ)
    (hg : fn (F a).val =ᵐ[volume.restrict (Ω : Set V)] g) :
    a ⬝ᵥ (poissonHomogeneousMassMatrix B *ᵥ a) = ∫ x in (Ω : Set V), g x ^ 2 := by
  have he := poissonHomogeneousBasis_sum B F hb a
  rw [poissonHomogeneousMassMatrix, poissonMassMatrix_quadratic, he,
    ← real_inner_self_eq_norm_sq, poissonL2_inner]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  change fn (F a).val x * fn (F a).val x = _
  rw [hx, pow_two]

end
end ElmanSilvesterWathen.Chapter01
