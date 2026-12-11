/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarPolynomialStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical planar Stokes velocity stiffness bounds

Theorem 3.21 of [elman2014finite] transfers the scalar stiffness estimates to the two components of
the actual homogeneous nodal velocity basis. The same argument applies to each fixed positive
polynomial degree.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter10 EuclideanSpace Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

private def planarComponentIndices (ι : Type*) : ι ⊕ ι ≃ ι × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun := fun ia => Fin.cases (Sum.inl ia.1) (fun _ => Sum.inr ia.1) ia.2
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> rfl

variable {D : Opens V}

/-- Each scalar nodal basis function contributes one basis vector in each
velocity component, ordered first by component as in (3.156). -/
def stokesPlanarComponentBasis {ι : Type*} [Finite ι]
    {S : Submodule ℝ (SobolevEuclidean 2 1 2 D)} (φ : Basis ι ℝ S) :
    Basis (ι ⊕ ι) ℝ (unsteadyComponentVelocitySpace D S) :=
  (unsteadyComponentVelocityBasis D φ).reindex (planarComponentIndices ι).symm

/-- The assembled Stokes velocity stiffness in the physical component basis. -/
def stokesPlanarNodalStiffness {ι : Type*} [Finite ι]
    {S : Submodule ℝ (SobolevEuclidean 2 1 2 D)} (φ : Basis ι ℝ S) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  mixedStokesStiffness D (stokesPlanarComponentBasis φ)

/-- The component basis gives two copies of the scalar Galerkin stiffness. -/
theorem stokesPlanarNodalStiffness_eq_blocks {ι : Type*} [Finite ι]
    {S : Submodule ℝ (SobolevEuclidean 2 1 2 D)} (φ : Basis ι ℝ S) :
    stokesPlanarNodalStiffness φ =
      fromBlocks (poissonStiffness φ) 0 0 (poissonStiffness φ) := by
  apply stokesComponentStiffness D (stokesPlanarComponentBasis φ) (fun i => (φ i).val)
  · intro i
    rw [stokesPlanarComponentBasis, Basis.reindex_apply]
    exact unsteadyComponentVelocityBasis_apply D φ i 0
  · intro i
    rw [stokesPlanarComponentBasis, Basis.reindex_apply]
    exact unsteadyComponentVelocityBasis_apply D φ i 1

/-- The componentwise Rayleigh interval of (3.157) on nonzero velocity vectors. -/
def StokesPlanarStiffnessBounds {ι : Type*} [Fintype ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (c C h : ℝ) : Prop :=
  ∀ z : ι ⊕ ι → ℝ, z ≠ 0 →
    c * h ^ 2 ≤ (z ⬝ᵥ (A *ᵥ z)) / (z ⬝ᵥ z) ∧
      (z ⬝ᵥ (A *ᵥ z)) / (z ⬝ᵥ z) ≤ C

/-- Scalar stiffness estimates pass to the Stokes Rayleigh interval with
the same pair of uniform constants. -/
theorem stokesPlanarNodalStiffness_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℝ (SobolevEuclidean 2 1 2 D)} (φ : Basis ι ℝ S)
    {c C h : ℝ} (hφ : PlanarStiffnessBounds (poissonStiffness φ) c C h) :
    StokesPlanarStiffnessBounds (stokesPlanarNodalStiffness φ) c C h := by
  intro z hz
  rw [stokesPlanarNodalStiffness_eq_blocks]
  have hdot : 0 < z ⬝ᵥ z := by
    have hne : ∃ j, z j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hz (funext hn)
    obtain ⟨j, hj⟩ := hne
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hb := stokesComponentStiffness_scaling (poissonStiffness φ)
    (fun x => (hφ.quadratic x).1) (fun x => (hφ.quadratic x).2) z
  exact ⟨(le_div_iff₀ hdot).mpr hb.1, (div_le_iff₀ hdot).mpr hb.2⟩

open scoped Classical in
/-- **Theorem 3.21** of [elman2014finite] for conforming physical triangular
velocity, including both $P_1$ and $P_2$. The free basis is obtained by
deleting the nodes on the fixed Dirichlet part. -/
theorem theorem_3_21 {k : ℕ} (hk : 1 ≤ k) {G : Type*} (M : G → Triangulation D)
    [∀ g, Nonempty (M g).elems] (hM : definition_1_15 M) (hMq : definition_1_31 M)
    {B : BoundaryData D} (tr : B.TraceFamily) {Γ : Set V} (hΓ : B.σ Γ ≠ 0)
    (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (edges : ∀ g, Finset ((M g).elems × Fin 3))
    (he : ∀ g, triangleEssentialEdgeUnion (M g) (edges g) = Γ)
    (hT : ∀ g, Nonempty {i : TriangleGlobalNode (M g) (conformingTrianglePk (M g) hk).node //
      i.val ∉ Γ}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, StokesPlanarStiffnessBounds
      (stokesPlanarNodalStiffness (poissonFreeNodalBasis
        (globalNodalBasis (conformingTrianglePk (M g) hk))
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (M g).meshSize := by
  let := hT
  obtain ⟨K, _, hInv⟩ := poissonPk_inverse_family hk M hM hMq
  obtain ⟨θ, hθ, hθall⟩ := hM
  obtain ⟨ρ, hρ, hq⟩ := hMq
  let t := min θ (Real.pi / 3)
  have ht : 0 < t := lt_min hθ (by positivity)
  obtain ⟨a, b, ha, hb, hmass⟩ := quasiUniformMassBounds_pk hk ht (min_le_right _ _) hρ
  obtain ⟨p, hp, hP⟩ := lemma_1_2 tr hΓ hD hcpt
  refine ⟨a / p ^ 2, max (K ^ 2) 1 * b, by positivity, by positivity, fun g => ?_⟩
  let T := M g
  let φ := globalNodalBasis (conformingTrianglePk T hk)
  let ip : {i : TriangleGlobalNode T (conformingTrianglePk T hk).node // i.val ∉ Γ} ↪
      TriangleGlobalNode T (conformingTrianglePk T hk).node := Function.Embedding.subtype _
  have hf (j : {i : TriangleGlobalNode T (conformingTrianglePk T hk).node // i.val ∉ Γ}) :
      (φ (ip j) : H[D]) ∈ (poissonBoundaryTrace tr Γ).ker := by
    have hj : j.val.val ∉ triangleEssentialEdgeUnion T (edges g) :=
      fun h => j.property (he g ▸ h)
    have hz := poissonPkNodalBasis_mem_traceKer tr hk T (edges g) j.val hj
    rwa [he g] at hz
  have hm := hmass T (fun i => (min_le_left _ _).trans (hθall g i)) (hq g)
  obtain ⟨hpos, hquad, hcond⟩ := planarStiffness_of_mass_and_inverse φ ip tr hp ha hb
    (poissonTriangleMeshSize_pos T) hP hf hm (hInv g)
  exact stokesPlanarNodalStiffness_bounds _ ⟨hpos, hquad, hcond⟩

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

open scoped Classical in
/-- **Theorem 3.21** of [elman2014finite] for conforming physical rectangular
velocity, including both $Q_1$ and $Q_2$, with the fixed essential sides. -/
theorem theorem_3_21_rectangular {k : ℕ} (A : PoissonRectangleNodalGrid k)
    {G : Type*} {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, Nonempty (I g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (I g)) (hs : definition_1_18 (fun g => (M g).cells))
    {ρ : ℝ} (hρ : 0 < ρ) (hq : ∀ g i, ρ * (M g).meshSize ≤ ((M g).cells i).size)
    {B : BoundaryData D} (tr : B.TraceFamily) {Γ : Set V} (hΓ : B.σ Γ ≠ 0)
    (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (sides : ∀ g, Finset (I g × Fin 4)) (hside : ∀ g, (M g).essentialSides (sides g) = Γ)
    (hQ : ∀ g, Nonempty {i : (M g).TensorNode A // i.val ∉ Γ}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, StokesPlanarStiffnessBounds
      (stokesPlanarNodalStiffness (poissonFreeNodalBasis ((M g).tensorNodalBasis A)
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (M g).meshSize := by
  let := hQ
  obtain ⟨K, _, hInv⟩ := poissonQk_inverse_family A M hs hρ hq
  obtain ⟨β₀, hβ₀⟩ := hs
  let β := max β₀ 1
  have hβ : 0 < β := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨a, b, ha, hb, hmass⟩ := quasiUniformMassBounds_qk A hβ hρ
  obtain ⟨p, hp, hP⟩ := lemma_1_2 tr hΓ hD hcpt
  refine ⟨a / p ^ 2, max (K ^ 2) 1 * b, by positivity, by positivity, fun g => ?_⟩
  let T := M g
  let φ := T.tensorNodalBasis A
  let ip : {i : T.TensorNode A // i.val ∉ Γ} ↪ T.TensorNode A := Function.Embedding.subtype _
  have hf (j : {i : T.TensorNode A // i.val ∉ Γ}) :
      (φ (ip j) : H[D]) ∈ (poissonBoundaryTrace tr Γ).ker := by
    have hj : j.val.val ∉ T.essentialSides (sides g) :=
      fun h => j.property (hside g ▸ h)
    have hz := poissonQkNodalBasis_mem_traceKer tr A T (sides g) j.val hj
    rwa [hside g] at hz
  have hm := hmass T (fun i => (hβ₀ g i).2.trans (le_max_left _ _)) (hq g)
  obtain ⟨hpos, hquad, hcond⟩ := planarStiffness_of_mass_and_inverse φ ip tr hp ha hb
    (poissonRectangleMeshSize_pos T) hP hf hm (hInv g)
  exact stokesPlanarNodalStiffness_bounds _ ⟨hpos, hquad, hcond⟩

end

end ElmanSilvesterWathen.Chapter03
