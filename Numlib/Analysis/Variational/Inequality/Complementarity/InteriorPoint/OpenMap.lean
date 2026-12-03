/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone
import Numlib.Topology.Degree.InvarianceOfDomainTransport

/-!
# Openness for equi-monotone interior-point complementarity maps
-/

open Module Set

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "I" => ι ⊕ (ι ⊕ Fin (finrank ℝ Z))
local notation "C" => EuclideanSpace ℝ I

/-- The positive restriction of the interior-point map is open when the
field is equi-monotone, injective in its free block, and the target has the
same dimension as the domain. -/
theorem IsEquiMonotoneOn.isOpenMap_interiorMap_of_product_degree
    (d : BrouwerDegree C) (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I)))
    (hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z)
    {H : E → W} (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hH : ContinuousOn H (domain ι Z))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι)) :
    IsOpenMap ((interior (domain ι Z)).domRestrict (interiorMap H)) := by
  have hX : finrank ℝ C = finrank ℝ E := by
    simp [Module.finrank_prod, finrank_euclideanSpace]
  have hY : finrank ℝ C = finrank ℝ (V × W) := by
    rw [hX, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      finrank_euclideanSpace, hW]
  let eX : C ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hX
  let eY : C ≃L[ℝ] (V × W) := ContinuousLinearEquiv.ofFinrankEq hY
  exact d.isOpenMap_domRestrict_of_product_degree d₂ eX.toHomeomorph eY.toHomeomorph
    isOpen_interior ((continuousOn_interiorMap hH).mono interior_subset) (hm.injOn_interiorMap hi)

end Complementarity.InteriorPoint
