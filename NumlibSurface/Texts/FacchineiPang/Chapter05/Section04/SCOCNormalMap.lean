/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentDegree
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Optimization.Constrained.DirectionalPrimalDual
import Numlib.Optimization.Constrained.DirectionalCriticalSet
import Numlib.Optimization.Constrained.ExtremeMultiplierSupport
import Numlib.Optimization.Constrained.SCOCNormalMap
import Numlib.Optimization.Constrained.VICriticalCone
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section03.NormalInjective
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQDirectionalAVI

/-!
# The directional normal-map argument for strong coherent orientation
-/

open Constrained ConvexAnalysis Matrix Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

omit [DecidableEq κ] in
private theorem directional_set_eq_support_rows
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) {ell : M}
    (hell : ell ∈ directionalCriticalMultipliers A a b f) :
    let S := multiplierSupport ell
    directionalCriticalPrimalSet A a b f = {z | (∀ i : S, ⟪z, a i⟫ + b i = 0) ∧
      ∀ i : ↥(A \ S), ⟪z, a i⟫ + b i ≤ 0} := by
  let S := multiplierSupport ell
  have hSA : S ⊆ A := fun i hi => by
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (hell.1.2.1 i hn)
  dsimp only
  ext z
  constructor
  · intro hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [real_inner_comm]
      exact directional_primal_complementary_of_dual_optimal hell hz
        (lt_of_le_of_ne (hell.1.1 i) fun h => (mem_multiplierSupport.mp i.2) h.symm)
    · rw [real_inner_comm]
      exact hz.1 i (Finset.mem_sdiff.mp i.2).1
  · intro hz
    change (∀ i : S, ⟪z, a i⟫ + b i = 0) ∧
      (∀ i : ↥(A \ S), ⟪z, a i⟫ + b i ≤ 0) at hz
    have hFeas : z ∈ directionalLinearizedFeasible A a b := by
      intro i hi
      rw [real_inner_comm]
      by_cases hs : i ∈ S
      · exact (hz.1 ⟨i, hs⟩).le
      · exact hz.2 ⟨i, Finset.mem_sdiff.mpr ⟨hi, hs⟩⟩
    have hstation (w : E) : ⟪f, w⟫ + ∑ i, ell i * ⟪a i, w⟫ = 0 := by
      simpa only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] using
        congrArg (fun u => ⟪u, w⟫) hell.1.2.2
    have hz0 : ∑ i, ell i * (⟪a i, z⟫ + b i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · rw [real_inner_comm, hz.1 ⟨i, hi⟩, mul_zero]
      · rw [show ell i = 0 from not_ne_iff.mp (mt mem_multiplierSupport.mpr hi), zero_mul]
    refine ⟨hFeas, isMinOn_iff.mpr fun w hw => ?_⟩
    have hw0 : ∑ i, ell i * (⟪a i, w⟫ + b i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : i ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (hell.1.1 i) (hw i (hSA hi))
      · rw [show ell i = 0 from not_ne_iff.mp (mt mem_multiplierSupport.mpr hi), zero_mul]
    simp only [mul_add, Finset.sum_add_distrib] at hz0 hw0
    linarith [hstation z, hstation w]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem polyhedral_directional_set
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) {ell : M}
    (hell : ell ∈ directionalCriticalMultipliers A a b f) :
    Polyhedral (directionalCriticalPrimalSet A a b f) := by
  classical
  rw [directional_set_eq_support_rows A a b f hell]
  let S := multiplierSupport ell
  let T := A \ S
  have hE : {z : E | ∀ i : S, ⟪z, a i⟫ + b i = 0} =
      ⋂ i : S, ((innerₗ E).flip (a i)) ⁻¹' {-b i} := by
    ext z
    simp [add_eq_zero_iff_eq_neg, real_inner_comm]
  have hI : {z : E | ∀ i : T, ⟪z, a i⟫ + b i ≤ 0} =
      ⋂ i : T, {z : E | ((innerₗ E).flip (a i)) z ≤ -b i} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, LinearMap.flip_apply, innerₗ_apply_apply]
    exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩
  change Polyhedral ({z : E | ∀ i : S, ⟪z, a i⟫ + b i = 0} ∩
    {z : E | ∀ i : T, ⟪z, a i⟫ + b i ≤ 0})
  rw [hE, hI]
  exact (polyhedral_iInter fun i : S => (polyhedral_singleton (-b i)).comap
    ((innerₗ E).flip (a i))).inter
    (polyhedral_iInter fun i : T => polyhedral_halfSpace ((innerₗ E).flip (a i)) (-b i))

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
private theorem sum_supported {W : Type*} [AddCommMonoid W] (A : Finset ι)
    (u : ι → W) (hu : ∀ i ∉ A, u i = 0) : ∑ i : A, u i = ∑ i, u i := by
  change (∑ i ∈ A.attach, u i) = ∑ i, u i
  rw [Finset.sum_attach A u]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hu i hi

omit [DecidableEq ι] [DecidableEq κ] in
private theorem directional_primal_nonempty
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) {ell : M}
    (hell : ell ∈ directionalCriticalMultipliers A a b f) :
    (directionalCriticalPrimalSet A a b f).Nonempty := by
  classical
  let l : EuclideanSpace ℝ A := WithLp.toLp 2 (fun i : A => ell i)
  let β : EuclideanSpace ℝ A := WithLp.toLp 2 (fun i : A => b i)
  have hl : ∑ i : A, l i • a i = -f := by
    change ∑ i : A, ell i • a i = -f
    rw [sum_supported A (fun i => ell i • a i) (fun i hi => by simp [hell.1.2.1 i hi])]
    exact eq_neg_of_add_eq_zero_right hell.1.2.2
  have hopt : IsMaxOn (fun z : EuclideanSpace ℝ A => ⟪β, z⟫)
      {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i • a i = -f} l := by
    apply isMaxOn_iff.mpr
    intro z hz
    let Z : M := WithLp.toLp 2 (fun i => if hi : i ∈ A then z ⟨i, hi⟩ else 0)
    have hZ₀ (i : ι) (hi : i ∉ A) : Z i = 0 := by simp [Z, hi]
    have hZ : Z ∈ inequalityMultiplierSet A a f := by
      refine ⟨fun i => ?_, hZ₀, ?_⟩
      · by_cases hi : i ∈ A
        · simpa [Z, hi] using hz.1 ⟨i, hi⟩
        · rw [hZ₀ i hi]
      · rw [← sum_supported A (fun i => Z i • a i) (fun i hi => by simp [hZ₀ i hi])]
        have he : ∑ i : A, Z i • a i = ∑ i : A, z i • a i := by
          apply Finset.sum_congr rfl
          intro i _
          simp [Z, i.2]
        rw [he, hz.2, add_neg_cancel]
    have hh := isMaxOn_iff.mp hell.2 Z hZ
    rw [← sum_supported A (fun i => Z i * b i) (fun i hi => by simp [hZ₀ i hi]),
      ← sum_supported A (fun i => ell i * b i) (fun i hi => by simp [hell.1.2.1 i hi])] at hh
    simpa [PiLp.inner_apply, Real.inner_apply, β, l, Z] using hh
  obtain ⟨w, hw, hc⟩ := (nonempty_directionalCriticalSet_iff_isMaxOn (fun i : A => a i)
    β f l ⟨fun i => hell.1.1 i, hl⟩).mpr hopt
  rw [directional_set_eq_support_rows A a b f hell]
  refine ⟨w, fun i => ?_, fun i => ?_⟩
  · have hi : i.1 ∈ A := by
      by_contra hn
      exact (mem_multiplierSupport.mp i.2) (hell.1.2.1 i hn)
    exact hc ⟨i, hi⟩
      (lt_of_le_of_ne (hell.1.1 i) fun h => (mem_multiplierSupport.mp i.2) h.symm)
  · exact hw ⟨i, (Finset.mem_sdiff.mp i.2).1⟩

/-- The normal-map orientation step in the proof of **Theorem 5.4.12** of
[facchinei2003finite]. SCOC implies coherent orientation on the nonempty
directional optimal primal set for each extreme optimal multiplier. -/
theorem theorem_5_4_12_directional_normal_map_orientation
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hell : ell ∈ directionalCriticalMultipliers A a b f)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet A a f))
    (hscoc : HasStrongCoherentOrientation A a f B) :
    IsCoherentlyOriented (variationalInequalityNormalMap
      (directionalCriticalPrimalSet A a b f) (B ell).toEuclideanLin) := by
  let S := multiplierSupport ell
  have hSA : S ⊆ A := fun i hi => by
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (hell.1.2.1 i hn)
  have hind : LinearIndependent ℝ (fun i : S => a i) :=
    ((mem_extremePoints_inequalityMultiplierSet_iff A a f ell).mp hext).2
  obtain ⟨σ, hσ, hs⟩ := hscoc
  refine isCoherentlyOriented_normalMap_of_scoc A S hSA a b (B ell) hind
    (directional_set_eq_support_rows A a b f hell) (polyhedral_directional_set A a b f hell)
    (directional_primal_nonempty A a b f hell) hσ fun J hSJ hJA hJ =>
      hs J ell ⟨hJA, hJ, hell.1, fun i hi => ?_⟩
  exact not_ne_iff.mp fun h => hi (hSJ (mem_multiplierSupport.mpr h))

/-- The directional AVI existence conclusion of **Theorem 5.4.12(b)** of
[facchinei2003finite] with Brouwer degree data explicit. Injectivity of the
coherently oriented normal map gives uniqueness. -/
theorem theorem_5_4_12_directional_avi_of_degree
    (d : BrouwerDegree E)
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hell : ell ∈ directionalCriticalMultipliers A a b f)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet A a f))
    (hscoc : HasStrongCoherentOrientation A a f B)
    (c : E) :
    let K := directionalCriticalPrimalSet A a b f
    let F := (B ell).toEuclideanLin
    (∃ x, IsVariationalInequalitySolution (fun y => c + F y) 0 0 K x) ∧
    (Function.Injective (variationalInequalityNormalMap K F) →
      ∃! x, IsVariationalInequalitySolution (fun y => c + F y) 0 0 K x) := by
  dsimp only
  let K := directionalCriticalPrimalSet A a b f
  let F := (B ell).toEuclideanLin
  have hK := polyhedral_directional_set A a b f hell
  have hne := directional_primal_nonempty A a b f hell
  have hor := theorem_5_4_12_directional_normal_map_orientation A a b f B ell hell hext hscoc
  have hsurj := hor.surjective_of_degree d
  obtain ⟨z, hz⟩ := hsurj (-c)
  have hz0 : variationalInequalityNormalMap K (fun y => c + F y) z = 0 := by
    rw [variationalInequalityNormalMap_add_const, hz, add_neg_cancel]
  exact ⟨⟨bestApprox K z, ((variationalInequalityNormalMap_eq_zero_iff hne
    hK.isClosed hK.convex).mp hz0).1⟩,
    fun hi => (variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex).mp
      ⟨hi, hsurj⟩ c⟩


/-- The directional AVI in **Theorem 5.4.12(b)** of [facchinei2003finite]
has a unique solution for every extreme optimal directional multiplier under
SCOC. The ambient Brouwer degree is explicit. -/
theorem theorem_5_4_12_directional_avi_unique_of_degree
    (d : BrouwerDegree E)
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hell : ell ∈ directionalCriticalMultipliers A a b f)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet A a f))
    (hscoc : HasStrongCoherentOrientation A a f B) (c : E) :
    ∃! x, IsVariationalInequalitySolution (fun y => c + (B ell).toEuclideanLin y)
      0 0 (directionalCriticalPrimalSet A a b f) x := by
  have hK := polyhedral_directional_set A a b f hell
  have hne := directional_primal_nonempty A a b f hell
  have hor := theorem_5_4_12_directional_normal_map_orientation A a b f B ell hell hext hscoc
  exact (theorem_5_4_12_directional_avi_of_degree d A a b f B ell hell hext hscoc c).2
    (Chapter04.theorem_4_3_1 d hK hne (B ell) hor)

/-- The unique directional AVI solution in **Theorem 5.4.12(b)** of
[facchinei2003finite], assuming LICQ at the base point. The affine term
represents the parameter derivative of the Lagrangian. -/
theorem theorem_5_4_12_directional_avi_of_licq_scoc
    (A : Finset ι) (a : ι → E) (b : ι → ℝ) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hell : ell ∈ directionalCriticalMultipliers A a b f)
    (hind : LinearIndependent ℝ (fun i : A => a i))
    (hscoc : HasStrongCoherentOrientation A a f B) (c : E) :
    ∃! x : E, IsVariationalInequalitySolution (fun y => c + (B ell).toEuclideanLin y)
      0 0 (directionalCriticalPrimalSet A a b f) x := by
  rw [directional_set_eq_support_rows A a b f hell]
  exact theorem_5_4_12_unique_avi_of_licq_scoc A a f B ell hell.1 hind hscoc b c

/-- The fixed-parameter critical-cone orientation step in **Theorem
5.4.12(a)** of [facchinei2003finite]. The active-gradient representation of
the tangent cone is explicit. -/
theorem theorem_5_4_12_base_critical_cone_orientation
    (A : Finset ι) (a : ι → E) (f : E) (B : M → Matrix κ κ ℝ) (ell : M)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet A a f))
    (hscoc : HasStrongCoherentOrientation A a f B)
    {K : Set E} {x : E}
    (hTan : posTangentConeAt K x = directionalLinearizedFeasible A a (fun _ => 0)) :
    IsCoherentlyOriented (variationalInequalityNormalMap (criticalConeAt K x (-f))
      (B ell).toEuclideanLin) := by
  let D := directionalCriticalPrimalSet A a (fun _ => 0) f
  let T := directionalLinearizedFeasible A a (fun _ => 0)
  have hell := ((mem_extremePoints_inequalityMultiplierSet_iff A a f ell).mp hext).1
  have hdual : ell ∈ directionalCriticalMultipliers A a (fun _ => 0) f := by
    exact ⟨hell, isMaxOn_iff.mpr fun l _ => by simp⟩
  have hnonneg (z : E) (hz : z ∈ T) : 0 ≤ ⟪f, z⟫ := by
    have hstation := congrArg (fun w : E => ⟪w, z⟫) hell.2.2
    simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at hstation
    have hs : ∑ i, ell i * ⟪a i, z⟫ ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : i ∈ A
      · have hz' : ⟪a i, z⟫ + 0 ≤ 0 := hz i hi
        exact mul_nonpos_of_nonneg_of_nonpos (hell.1 i) (by simpa only [add_zero] using hz')
      · rw [hell.2.1 i hi, zero_mul]
    linarith
  have hzero : (0 : E) ∈ T := by simp [T, directionalLinearizedFeasible]
  have hDE : D = criticalConeAt K x (-f) := by
    ext z
    change (z ∈ T ∧ IsMinOn (fun v => ⟪f, v⟫) T z) ↔ _
    rw [mem_criticalConeAt, hTan, inner_neg_right, neg_eq_zero, real_inner_comm]
    refine and_congr_right fun hz => ⟨fun hm => ?_, fun he => ?_⟩
    · exact le_antisymm (by simpa only [inner_zero_right] using isMinOn_iff.mp hm 0 hzero)
        (hnonneg z hz)
    · exact isMinOn_iff.mpr fun y hy => he.trans_le (hnonneg y hy)
  rw [← hDE]
  exact theorem_5_4_12_directional_normal_map_orientation A a (fun _ => 0) f B ell
    hdual hext hscoc

end FacchineiPang.Chapter05
