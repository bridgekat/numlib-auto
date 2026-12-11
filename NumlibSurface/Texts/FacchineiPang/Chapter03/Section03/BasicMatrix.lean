/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.VerticalIsolation

/-!
# Section 3.3. The basic matrix and b-regularity
-/

open Filter Matrix Set
open scoped Matrix Topology

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "J" => Matrix (Fin n) (Fin n) ℝ

/-- The index set of the positive coordinates of a complementarity solution. -/
noncomputable def ncpSupport (x : E) : Finset (Fin n) := Finset.univ.filter (fun i => 0 < x i)

/-- The degenerate coordinates of a nonlinear complementarity solution. -/
noncomputable def ncpDegenerate (F : E → E) (x : E) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = 0 ∧ F x i = 0)

/-- The Jacobian of a map between Euclidean spaces in the standard coordinates. -/
noncomputable def ncpJacobian (F : E → E) (x : E) : J :=
  Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap

/-- The basic matrix in **Definition 3.3.10** is the principal Jacobian
block on the positive primal coordinates. -/
noncomputable def ncpBasicMatrix (F : E → E) (x : E) : Matrix (ncpSupport x) (ncpSupport x) ℝ :=
  (ncpJacobian F x).submatrix Subtype.val Subtype.val

/-- **Definition 3.3.10** of [facchinei2003finite]. At a b-regular solution,
every principal Jacobian block formed by adding any degenerate coordinates
to the support is nonsingular. -/
def definition_3_3_10 (F : E → E) (x : E) : Prop :=
  definition_1_1_5 F x ∧
    ∀ I : Finset (Fin n), ncpSupport x ⊆ I → I ⊆ ncpSupport x ∪ ncpDegenerate F x →
      IsUnit ((ncpJacobian F x).submatrix (Subtype.val : I → Fin n) Subtype.val : Matrix I I ℝ)

/-- The Schur and principal-block tests in **Corollary 3.3.9(a)–(b)**.
The Schur test takes all principal restrictions of the degenerate block
after eliminating the basic block. -/
theorem corollary_3_3_9_schur {A : J} {γ β : Finset (Fin n)} (hgb : Disjoint γ β) :
    (IsUnit (A.submatrix (Subtype.val : γ → Fin n) Subtype.val : Matrix γ γ ℝ) ∧
      ∀ r : Finset (Fin n), r ⊆ β → IsUnit (A.principalSchur γ r)) ↔
      ∀ I : Finset (Fin n), γ ⊆ I → I ⊆ γ ∪ β →
        IsUnit (A.submatrix (Subtype.val : I → Fin n) Subtype.val : Matrix I I ℝ) := by
  have hdet (s : Finset (Fin n)) (hgs : γ ⊆ s)
      (hu : IsUnit (A.submatrix (Subtype.val : γ → Fin n) Subtype.val : Matrix γ γ ℝ)) :
      IsUnit (A.submatrix (Subtype.val : s → Fin n) Subtype.val : Matrix s s ℝ) ↔
        IsUnit (A.principalSchur γ (s \ γ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_principal_eq_det_mul_det_principalSchur A γ s hgs hu]
    have hut := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨And.right, fun hr => ⟨hut.ne_zero, hr⟩⟩
  constructor
  · rintro ⟨hu, hsch⟩ I hgi hib
    exact (hdet I hgi hu).mpr (hsch _ (fun i hi => by
      obtain ⟨hiI, hig⟩ := Finset.mem_sdiff.mp hi
      exact (Finset.mem_union.mp (hib hiI)).resolve_left hig))
  · intro h
    have hu := h γ (Finset.Subset.refl _) Finset.subset_union_left
    refine ⟨hu, fun r hr => ?_⟩
    have he : (γ ∪ r) \ γ = r := by
      ext i
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hi =>
        ⟨Or.inr hi, fun hg => (Finset.disjoint_left.mp hgb hg (hr hi)).elim⟩⟩
    have hsub : γ ∪ r ⊆ γ ∪ β := Finset.union_subset_union (Finset.Subset.refl _) hr
    have hs := (hdet (γ ∪ r) Finset.subset_union_left hu).mp
      (h _ Finset.subset_union_left hsub)
    rwa [he] at hs

/-- The mixed homogeneous complementarity system on the support and
degeneracy coordinates, written with the omitted coordinates set to zero. -/
def ncpHomogeneousSystem (F : E → E) (A : J) (x v : E) : Prop :=
  (∀ i, 0 < x i → (A *ᵥ WithLp.ofLp v) i = 0) ∧
  (∀ i, x i = 0 → F x i = 0 → min ((A *ᵥ WithLp.ofLp v) i) (v i) = 0) ∧
  ∀ i, 0 < F x i → v i = 0

private theorem ncpHomogeneousSystem_iff_min {F : E → E} {A : J} {x v : E}
    (hx : ∀ i, 0 ≤ F x i ∧ 0 ≤ x i ∧ F x i * x i = 0) :
    ncpHomogeneousSystem F A x v ↔
      ∀ i, minimumDirectionalModel (fun y => F y i) (fun y => y i)
        (fun d => (A *ᵥ WithLp.ofLp d) i) (fun d => d i) x v = 0 := by
  constructor
  · rintro ⟨hγ, hβ, hα⟩ i
    rcases mul_eq_zero.mp (hx i).2.2 with hf | hx₀
    · rcases eq_or_lt_of_le (hx i).2.1 with hz | hp
      · have hz' : x i = 0 := hz.symm
        simp [minimumDirectionalModel, hf, hz', hβ i hz' hf]
      · simpa [minimumDirectionalModel, hf, hp] using hγ i hp
    · rcases eq_or_lt_of_le (hx i).1 with hz | hp
      · have hz' : F x i = 0 := hz.symm
        simp [minimumDirectionalModel, hx₀, hz', hβ i hx₀ hz']
      · have hlt : ¬ F x i < x i := by rw [hx₀]; exact not_lt_of_ge (hx i).1
        simpa [minimumDirectionalModel, hx₀, hp, hp.not_gt, hlt] using hα i hp
  · intro hh
    refine ⟨fun i hi => ?_, fun i hxi hfi => ?_, fun i hi => ?_⟩
    · have hz : F x i = 0 := (mul_eq_zero.mp (hx i).2.2).resolve_right hi.ne'
      simpa [minimumDirectionalModel, hz, hi] using hh i
    · simpa [minimumDirectionalModel, hxi, hfi] using hh i
    · have hz : x i = 0 := (mul_eq_zero.mp (hx i).2.2).resolve_left hi.ne'
      have hlt : ¬ F x i < x i := by rw [hz]; exact not_lt_of_ge (hx i).1
      simpa [minimumDirectionalModel, hz, hi, hi.not_gt, hlt] using hh i

/-- Extending the positive-primal block by arbitrary degenerate rows
gives the determinant test for uniqueness of the homogeneous system. -/
theorem ncpHomogeneousSystem_eq_zero_of_isUnit_principalExtensions
    {F : E → E} {A : J} {x v : E}
    (hx : ∀ i, 0 ≤ F x i ∧ 0 ≤ x i ∧ F x i * x i = 0)
    (hU : ∀ I : Finset (Fin n), ncpSupport x ⊆ I → I ⊆ ncpSupport x ∪ ncpDegenerate F x →
      IsUnit (A.submatrix (Subtype.val : I → Fin n) Subtype.val : Matrix I I ℝ))
    (hv : ncpHomogeneousSystem F A x v) : v = 0 := by
  classical
  let w := WithLp.ofLp v
  let S := ncpSupport x ∪ (ncpDegenerate F x).filter (fun i => (A *ᵥ w) i = 0)
  have hsup : ncpSupport x ⊆ S := Finset.subset_union_left
  have hsub : S ⊆ ncpSupport x ∪ ncpDegenerate F x :=
    Finset.union_subset_union (Finset.Subset.refl _) (Finset.filter_subset _ _)
  let B : J := Matrix.of (S.piecewise A.row (1 : J).row)
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, show B.det =
      (A.submatrix (Subtype.val : S → Fin n) Subtype.val : Matrix S S ℝ).det from
      Matrix.det_piecewise_one_eq_submatrix_det A S]
    exact Matrix.isUnit_iff_isUnit_det _ |>.mp (hU S hsup hsub)
  have hw : B *ᵥ w = 0 := by
    funext i
    by_cases hi : i ∈ S
    · have hBr : B i = A.row i := by
        change S.piecewise A.row (1 : J).row i = A.row i
        simp only [Finset.piecewise, hi, ite_true]
      have hz : (A *ᵥ w) i = 0 := by
        rcases Finset.mem_union.mp hi with hs | hs
        · exact hv.1 i (by simpa [ncpSupport] using hs)
        · exact (Finset.mem_filter.mp hs).2
      change B i ⬝ᵥ w = 0
      rw [hBr]
      exact hz
    · have hBr : B i = (1 : J).row i := by
        change S.piecewise A.row (1 : J).row i = (1 : J).row i
        simp only [Finset.piecewise, hi, ite_false]
      have hvz : w i = 0 := by
        have hle : ¬ 0 < x i := fun h => hi (hsup (by simpa [ncpSupport] using h))
        have hxi := le_antisymm (le_of_not_gt hle) (hx i).2.1
        rcases eq_or_lt_of_le (hx i).1 with heq | hgt
        · have hfi : F x i = 0 := heq.symm
          have hAd : (A *ᵥ w) i ≠ 0 := by
            intro hz
            exact hi (Finset.mem_union_right _ (by simp [ncpDegenerate, hxi, hfi, hz]))
          have hmul := ((Complementarity.isComplementarityFunction_min ((A *ᵥ w) i) (w i)).mp
            (hv.2.1 i hxi hfi)).2.2
          exact (mul_eq_zero.mp hmul).resolve_left hAd
        · exact hv.2.2 i hgt
      change B i ⬝ᵥ w = 0
      rw [hBr]
      change ((1 : J) *ᵥ w) i = 0
      rw [one_mulVec]
      exact hvz
  exact WithLp.ofLp_injective 2
    ((Matrix.mulVec_injective_iff_isUnit.mpr hB) (hw.trans (Matrix.mulVec_zero B).symm))

/-- **Corollary 3.3.9** of [facchinei2003finite]. The Schur and
principal-block criteria are equivalent. Both give uniqueness of the
homogeneous mixed system, which implies local uniqueness of the NCP.
For an affine field, the homogeneous criterion is also necessary. -/
theorem corollary_3_3_9 {F : E → E} {A : J} {x : E}
    (hx : definition_1_1_5 F x)
    (hL : ∃ K, ∃ W ∈ 𝓝 x, LipschitzOnWith K F W)
    (hF : HasFDerivAt F (A.toEuclideanLin.toContinuousLinearMap) x) :
    let γ := ncpSupport x
    let β := ncpDegenerate F x
    let blocks := ∀ I : Finset (Fin n), γ ⊆ I → I ⊆ γ ∪ β →
      IsUnit (A.submatrix (Subtype.val : I → Fin n) Subtype.val : Matrix I I ℝ)
    let hom := ∀ v, ncpHomogeneousSystem F A x v → v = 0
    let isolated := ∃ U ∈ 𝓝 x, {y | definition_1_1_5 F y} ∩ U = {x}
    ((IsUnit (A.submatrix (Subtype.val : γ → Fin n) Subtype.val : Matrix γ γ ℝ) ∧
       ∀ r : Finset (Fin n), r ⊆ β → IsUnit (A.principalSchur γ r)) ↔ blocks) ∧
      (blocks → hom) ∧ (hom → isolated) ∧
      ((∀ y, F y = F x + A.toEuclideanLin (y - x)) → isolated → hom) := by
  dsimp only
  let Γ := ncpSupport x
  let Β := ncpDegenerate F x
  let E₀ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hx₀ : ∀ i, 0 ≤ F x i ∧ 0 ≤ x i ∧ F x i * x i = 0 := by
    intro i
    obtain ⟨hx', hf', he⟩ := equation_1_1_5.mp hx i
    exact ⟨hf', hx', by rwa [mul_comm]⟩
  have hgb : Disjoint Γ Β := by
    apply Finset.disjoint_left.mpr
    intro i hi hdeg
    have hpos : 0 < x i := by simpa [Γ, ncpSupport] using hi
    have h0 : x i = 0 := ((Finset.mem_filter.mp hdeg).2).1
    exact hpos.ne' h0
  have hvert :
      {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ y i ∧ F y i * y i = 0} = {y | definition_1_1_5 F y} := by
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, equation_1_1_5]
    constructor <;> intro hv i <;> obtain ⟨h₁, h₂, h₃⟩ := hv i <;>
      exact ⟨h₂, h₁, by rwa [mul_comm]⟩
  refine ⟨corollary_3_3_9_schur hgb, fun h v hv =>
    ncpHomogeneousSystem_eq_zero_of_isUnit_principalExtensions hx₀ h hv, ?_, ?_⟩
  · intro hh
    obtain ⟨K, W, hW, hK⟩ := hL
    have hFb (i : Fin n) :
        HasBouligandDerivativeAt (fun y => F y i) (fun d => (A *ᵥ WithLp.ofLp d) i) x := by
      let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
      exact (P.hasFDerivAt.comp x hF).hasBouligandDerivativeAt_of_lipschitzOnWith hW
        (P.lipschitzWith.comp_lipschitzOnWith hK)
    have hGb (i : Fin n) : HasBouligandDerivativeAt (fun y : E => y i) (fun d => d i) x :=
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i).hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
    have hsol := corollary_3_3_22 hFb hGb hx₀ fun d hd =>
      hh d (ncpHomogeneousSystem_iff_min hx₀ |>.mpr hd)
    rwa [hvert] at hsol
  · intro hAff hiso d hd
    rw [← hvert] at hiso
    let F₀ (y : E) := WithLp.ofLp (F y)
    let G₀ (y : E) := WithLp.ofLp y
    let T := E₀.toContinuousLinearMap.comp A.toEuclideanLin.toContinuousLinearMap
    have hFa (y : E) : F₀ y = F₀ x + T (y - x) := by
      change E₀ (F y) = E₀ (F x) + E₀ (A.toEuclideanLin (y - x))
      rw [hAff y, map_add]
    have hGa (y : E) : G₀ y = G₀ x + E₀.toContinuousLinearMap (y - x) := by
      change E₀ y = E₀ x + E₀ (y - x)
      rw [map_sub]
      abel
    exact corollary_3_3_22_affine hFa hGa hx₀ hiso (ncpHomogeneousSystem_iff_min hx₀ |>.mp hd)

end FacchineiPang.Chapter03
