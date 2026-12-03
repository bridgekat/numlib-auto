/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity

/-!
# The dimensions in the vertical complementarity corollary
-/

open Bornology Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "W" => WithLp 2 (V × V)

/-- If the free block and complementarity block can have different
dimensions, the product-existence conclusion of **Corollary 11.4.19(b)**
of [facchinei2003finite] can fail. Both maps are continuous and jointly
monotone, and the pair is injective, norm-coercive and strictly feasible. -/
theorem corollary_11_4_19_b_counterexample_of_unequal_dimensions :
    ∃ F G : ℝ → V, Continuous F ∧ Continuous G ∧
      (∀ z z', 0 ≤ ⟪F z - F z', G z - G z'⟫) ∧
      Function.Injective (fun z => (F z, G z)) ∧
      (∀ R : ℝ, IsBounded {z | ‖(WithLp.toLp 2 (F z, G z) : W)‖ ≤ R}) ∧
      (∃ z, (∀ i, 0 < F z i) ∧ (∀ i, 0 < G z i)) ∧
      (∃ a ∈ nonnegOrthant (Fin 2), ∀ z, coordProduct (F z) (G z) ≠ a) := by
  let F (z : ℝ) : V := WithLp.toLp 2 ![z, 1]
  have hc : Continuous F := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  refine ⟨F, F, hc, hc, fun z z' => real_inner_self_nonneg, ?_, ?_, ?_, ?_⟩
  · intro z w hw
    exact congrArg (fun q : V × V => q.1 0) hw
  · intro R
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
    change ‖(WithLp.toLp 2 (F z, F z) : W)‖ ≤ R at hz
    calc
      ‖z‖ = ‖F z 0‖ := rfl
      _ ≤ ‖F z‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖(WithLp.toLp 2 (F z, F z) : W)‖ := WithLp.norm_fst_le V (WithLp.toLp 2 (F z, F z))
      _ ≤ R := hz
  · have hp (i : Fin 2) : 0 < F 1 i := by
      fin_cases i <;> exact one_pos
    exact ⟨1, hp, hp⟩
  · let a : V := WithLp.toLp 2 ![1, 2]
    refine ⟨a, ?_, fun z he => ?_⟩
    · intro i
      fin_cases i
      · exact zero_le_one
      · exact (by norm_num : (0 : ℝ) ≤ 2)
    · have hh := congrArg (fun w : V => w 1) he
      change (1 : ℝ) * 1 = 2 at hh
      norm_num at hh

end FacchineiPang.Chapter11
