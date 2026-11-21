/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleNodalEnergyLower
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section02

/-! # Mesh-size growth of the Poisson-control Rayleigh maximum in (5.13) -/

open EuclideanSpace Matrix TopologicalSpace

namespace ElmanSilvesterWathen.Chapter05

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

open Classical in
private theorem controlRayleigh_lower_of_stiffness_diagonal {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty J] (free : J ↪ I)
    (A₀ Q₀ : Matrix I I ℝ) {A Q : Matrix J J ℝ}
    (hA : A = A₀.submatrix free free) (hQ : Q = Q₀.submatrix free free)
    (hAp : A.PosDef) (hQp : Q.PosDef)
    {β h a b c : ℝ} (hβ : 0 < β) (hh : 0 < h) (hb : 0 < b) (hc : 0 ≤ c)
    (hMass : ∀ x : I → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q₀ *ᵥ x) ∧
      x ⬝ᵥ (Q₀ *ᵥ x) ≤ b * h ^ 2 * (x ⬝ᵥ x))
    (hStiff : ∀ j, c ≤ A₀ (free j) (free j)) :
    c / (b * h ^ 2) ≤ sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  apply poissonControlRayleigh_mesh_lower hQp hAp hβ hh hb hc
  · intro x
    rw [hQ]
    exact (planarMassScaling_submatrix Q₀ free hMass x).2
  · obtain ⟨j⟩ := (inferInstance : Nonempty J)
    let e : J → ℝ := Pi.single j 1
    have he : e ≠ 0 := by
      intro hz
      have hcontr : (1 : ℝ) = 0 := by
        simpa only [e, Pi.single_eq_same, Pi.zero_apply] using congrFun hz j
      exact one_ne_zero hcontr
    refine ⟨e, he, ?_⟩
    simpa only [e, single_one_dotProduct, Pi.single_eq_same, mul_one, mulVec_single_one,
      Matrix.col_apply, hA, Matrix.submatrix_apply] using hStiff j

open Classical in
private theorem controlRayleigh_lower_of_free_stiffness_diagonal {D : Opens V}
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {S : Submodule ℝ H[D]} (φ : Module.Basis I ℝ S) (free : J ↪ I)
    {β h a b c : ℝ} (hβ : 0 < β) (hh : 0 < h) (hb : 0 < b) (hc : 0 ≤ c)
    (hMass : ∀ x : I → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (poissonMassMatrix φ *ᵥ x) ∧
      x ⬝ᵥ (poissonMassMatrix φ *ᵥ x) ≤ b * h ^ 2 * (x ⬝ᵥ x))
    (hStiff : ∀ j, c ≤ poissonStiffness φ (free j) (free j))
    (ha : (poissonStiffness (poissonFreeNodalBasis φ free)).PosDef) :
    let ψ := poissonFreeNodalBasis φ free
    let A := poissonStiffness ψ
    let Q := poissonMassMatrix ψ
    c / (b * h ^ 2) ≤ sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A) :=
  controlRayleigh_lower_of_stiffness_diagonal free (poissonStiffness φ) (poissonMassMatrix φ)
    (poissonFreeNodalStiffness_eq_submatrix φ free) (poissonFreeNodalMass_eq_submatrix φ free)
    ha (poissonMassMatrix_posDef (poissonFreeNodalBasis φ free)) hβ hh hb hc hMass hStiff

open Classical in
/-- The upper Rayleigh endpoint in (5.13) grows at least as $h^{-2}$
for shape-regular quasi-uniform conforming triangular P1 discretizations.
A free nodal stiffness diagonal supplies the witness uniformly in $eta$. -/
theorem poissonControlRayleigh_planar_nodal_lower {D : Opens V} {G : Type*} {J : G → Type*}
    [∀ g, Nonempty (J g)] [∀ g, Fintype (J g)]
    (M : G → Triangulation D) [∀ g, Nonempty (M g).elems]
    (hs : definition_1_15 M) (hq : definition_1_31 M)
    (free : ∀ g, J g ↪ TriangleGlobalNode (M g) (conformingTriangleP1 (M g)).node)
    (hA : ∀ g, (poissonStiffness
      (poissonFreeNodalBasis (globalNodalBasis (conformingTriangleP1 (M g))) (free g))).PosDef) :
    ∃ c > 0, ∀ (g : G) (β : ℝ), 0 < β →
      let ψ := poissonFreeNodalBasis (globalNodalBasis (conformingTriangleP1 (M g))) (free g)
      let A := poissonStiffness ψ
      let Q := poissonMassMatrix ψ
      c / (M g).meshSize ^ 2 ≤
        sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  obtain ⟨cA, hcA, hd⟩ := exists_poissonP1Stiffness_diagonal_lower M hs
  obtain ⟨a, b, _, hb, hm⟩ := quasiUniformMassBounds M hs hq
  refine ⟨cA / b, by positivity, fun g β hβ => ?_⟩
  have hsize : 0 < (M g).meshSize := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (M g).elems)
    let T := poissonTriangleSimplex (M g) e
    have ht : 0 < poissonTriangleSize T :=
      (dist_pos.mpr (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))).trans_le
        (T.dist_le_diam 0 1)
    exact ht.trans_le ((poissonTriangleSize_eq_diam_K (M g) e).trans_le ((M g).diam_le_meshSize e))
  have h := controlRayleigh_lower_of_free_stiffness_diagonal
    (globalNodalBasis (conformingTriangleP1 (M g))) (free g) hβ hsize hb hcA.le
    (hm g) (fun j => hd g (free g j)) (hA g)
  dsimp only at h ⊢
  rwa [div_div]

open Classical in
/-- The fitted Q1 rectangular family has the explicit Rayleigh lower bound
$2/(3h^2)$. Each free nodal stiffness receives this energy from one cell. -/
theorem poissonControlRayleigh_rectangular_nodal_lower {D : Opens V} {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (M : PoissonRectangleQ1Mesh D I) {ρ : ℝ} (hρ : 0 < ρ)
    (hshape : ∀ e, (M.cells e).aspect ≤ ρ)
    (free : J ↪ M.Vertex)
    {β : ℝ} (hβ : 0 < β)
    (hA : (poissonStiffness (poissonFreeNodalBasis (poissonQ1MassBasis M) free)).PosDef) :
    let ψ := poissonFreeNodalBasis (poissonQ1MassBasis M) free
    let A := poissonStiffness ψ
    let Q := poissonMassMatrix ψ
    (2 / 3 : ℝ) / M.meshSize ^ 2 ≤
      sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  have hh : 0 < M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.trans_le (le_max_left _ _)).trans_le (M.size_le_meshSize i)
  have hm (x : M.Vertex → ℝ) := proposition_1_30_rectangular M hρ (hmin := 0) le_rfl
    (fun i => (M.cells i).width_pos.le.trans (le_max_left _ _)) hshape x
  let _ : Fintype M.Vertex := M.vertexFintype
  have hlower := controlRayleigh_lower_of_free_stiffness_diagonal _ free hβ hh
    (show (0 : ℝ) < 1 from zero_lt_one) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (fun x => by simpa only [one_mul] using hm x)
    (fun j => two_thirds_le_poissonQ1Stiffness_diagonal M (free j)) hA
  simpa only [one_mul] using hlower


end
end ElmanSilvesterWathen.Chapter05
