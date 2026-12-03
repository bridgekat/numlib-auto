/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Persistent spanning blocks of continuously varying gradients
-/

open Filter Set Topology

namespace Constrained

variable {ι X E : Type*} [Finite ι] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A basis selected from a family at the base point continues to span
that family nearby. -/
def persistentGradientBasis (a : ι → X → E) (q₀ : X) (I : Set ι) : Prop :=
  ∃ J : Finset ι, (J : Set ι) ⊆ I ∧ LinearIndependent ℝ (fun j : J => a j q₀) ∧
    ∀ᶠ q in 𝓝 q₀, ∀ i ∈ I, a i q ∈ Submodule.span ℝ (range fun j : J => a j q)

/-- A basis picked at the base point spans on any filter converging there
along which the rank is eventually constant. -/
theorem exists_persistentGradientBasis_of_eventually_finrank_eq
    {a : ι → X → E} {q₀ : X} {I : Set ι}
    {l : Filter X} (hl : l ≤ 𝓝 q₀) (ha : ∀ i ∈ I, ContinuousAt (a i) q₀)
    (hrank : ∀ᶠ q in l,
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q₀))) :
    ∃ J : Finset ι, (J : Set ι) ⊆ I ∧ LinearIndependent ℝ (fun j : J => a j q₀) ∧
      ∀ᶠ q in l, ∀ i ∈ I, a i q ∈ Submodule.span ℝ (range fun j : J => a j q) := by
  classical
  obtain ⟨S, hS, hspan, hind⟩ := exists_linearIndependent ℝ (range fun i : I => a i q₀)
  let _ := ((finite_range fun i : I => a i q₀).subset hS).fintype
  choose f hf using fun s : S => hS s.2
  let J : Finset ι := Finset.univ.image (fun s : S => (f s : ι))
  let e : S ≃ J := Equiv.ofBijective
    (fun s => ⟨f s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun s t h => by
      apply Subtype.ext
      have he := congrArg (fun j : J => a j q₀) h
      exact (hf s).symm.trans (he.trans (hf t)),
      fun j => by
        obtain ⟨s, _, he⟩ := Finset.mem_image.mp j.2
        exact ⟨s, Subtype.ext he⟩⟩
  have hJ : (J : Set ι) ⊆ I := by
    intro i hi
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
    exact (f s).2
  have hrep (j : J) : a j q₀ = (e.symm j : E) := by
    have he := congrArg (fun i : J => a i q₀) (e.apply_symm_apply j)
    exact he.symm.trans (hf (e.symm j))
  have hJind : LinearIndependent ℝ (fun j : J => a j q₀) := by
    rw [show (fun j : J => a j q₀) = ((↑) : S → E) ∘ e.symm from funext hrep]
    exact hind.comp e.symm e.symm.injective
  have hrank₀ : Fintype.card J =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q₀)) := by
    rw [← hspan, finrank_span_set_eq_card hind, Set.toFinset_card]
    exact (Fintype.card_congr e).symm
  have hcont : ContinuousAt (fun q => fun j : J => a j q) q₀ :=
    continuousAt_pi.mpr fun j => ha j (hJ j.2)
  refine ⟨J, hJ, hJind, ?_⟩
  filter_upwards [hrank, (hcont.tendsto.mono_left hl).eventually hJind.eventually] with q hq hJq
  have hsub : Submodule.span ℝ (range fun j : J => a j q) ≤
      Submodule.span ℝ (range fun i : I => a i q) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, hJ j.2⟩, rfl⟩
  have he := Submodule.eq_of_le_of_finrank_le hsub (by
    rw [finrank_span_eq_card hJq, hq, hrank₀])
  intro i hi
  rw [he]
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- When the rank is locally constant, a basis formed by a subfamily at
the base point continues to span the nearby family. -/
theorem persistentGradientBasis_of_eventually_finrank_eq
    {a : ι → X → E} {q₀ : X} {I : Set ι}
    (ha : ∀ i ∈ I, ContinuousAt (a i) q₀)
    (hrank : ∀ᶠ q in 𝓝 q₀,
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q₀))) :
    persistentGradientBasis a q₀ I :=
  exists_persistentGradientBasis_of_eventually_finrank_eq le_rfl ha hrank

end Constrained
