/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05

/-!
# Elman, Silvester and Wathen, Chapter 3: Dirichlet Stokes divergence and Schur bounds in any dimension

The weak integration-by-parts identity allowing the gradient to control divergence with constant one
does not depend on the dimension. This gives the same upper Schur constant in the planar and spatial
estimates of Theorem 3.22 and Remark 3.23 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

/-- The homogeneous velocity divergence energy is bounded by the full
gradient energy in any dimension. The mixed weak derivative terms can
be swapped by integration by parts in $H^1_0$. -/
theorem stokesDirichlet_divergence_energy_dimension {d : ℕ}
    (Ω : Opens (FlowSpace d)) (u : StokesVelocity Ω)
    (hu : ∀ i, u i ∈ SobolevEuclideanZero d 1 2 Ω) :
    ‖stokesDivergence Ω u‖ ^ 2 ≤ stokesVelocityForm Ω u u := by
  let a (i j : Fin d) := weakDeriv (u i) (MultiIndexLE.single j)
  let E := ∑ i : Fin d, ∑ j : Fin d, ‖a i j‖ ^ 2
  have hswap (i j : Fin d) : ⟪a i i, a j j⟫_ℝ = ⟪a i j, a j i⟫_ℝ :=
    (SobolevEuclideanZero.inner_weakDeriv_single_comm (hu i) (hu j) i j).symm
  have hgrad : stokesVelocityForm Ω u u = E := by
    simp [E, a, stokesVelocityForm_apply, Elliptic.dirichletForm_apply_inner]
  have hflip : (∑ i : Fin d, ∑ j : Fin d, ‖a j i‖ ^ 2) = E :=
    Finset.sum_comm
  calc
    ‖stokesDivergence Ω u‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ⟪a i j, a j i⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, stokesDivergence_apply, sum_inner]
      simp only [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => hswap i j
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (‖a i j‖ ^ 2 + ‖a j i‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (real_inner_le_norm _ _).trans ?_
      nlinarith only [sq_nonneg (‖a i j‖ - ‖a j i‖)]
    _ = (E + E) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hflip, E]
    _ = stokesVelocityForm Ω u u := by rw [hgrad]; ring

/-- For any boundary condition, the divergence energy is bounded by the
dimension times the gradient energy. -/
theorem stokesDivergenceEnergyBounds_dimension {d : ℕ}
    (Ω : Opens (FlowSpace d)) (u : StokesVelocity Ω) :
    ‖stokesDivergence Ω u‖ ^ 2 ≤ (d : ℝ) * stokesVelocityForm Ω u u := by
  let a (i j : Fin d) := weakDeriv (u i) (MultiIndexLE.single j)
  let s (i : Fin d) := ‖a i i‖
  have hsum : (∑ i : Fin d, s i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, s i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun _ : Fin d => (1 : ℝ)) s
  have hg : ∑ i : Fin d, s i ^ 2 ≤ stokesVelocityForm Ω u u := by
    simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖a i j‖) (Finset.mem_univ i)
  have hnorm : ‖stokesDivergence Ω u‖ ≤ ∑ i : Fin d, s i := by
    rw [stokesDivergence_apply]
    exact norm_sum_le _ _
  calc
    _ ≤ (∑ i : Fin d, s i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (d : ℝ) * ∑ i : Fin d, s i ^ 2 := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v]

/-- The assembled unstabilized pressure Schur form is bounded above by
pressure mass for homogeneous Dirichlet velocity in any dimension. -/
theorem stokesMatrixForms_schur_upper_dirichlet_dimension {d : ℕ}
    (Ω : Opens (FlowSpace d))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef) (q : p → ℝ) :
    let M := stokesMatrixForms Ω φ ψ C
    q ⬝ᵥ (stokesPressureSchur M.velocity M.divergence *ᵥ q) ≤ q ⬝ᵥ (M.pressureMass *ᵥ q) := by
  let M := stokesMatrixForms Ω φ ψ C
  have hf := stokesMatrixForms_divergence_bound Ω φ ψ C (β := 1) zero_le_one
    (fun u => by simpa using stokesDirichlet_divergence_energy_dimension Ω u (hX u))
  have hq : 0 ≤ q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    rw [(stokesMatrixForms_quadratic Ω φ ψ C 0 q).2]
    positivity
  simpa using stokesPressureSchur_upper_of_coupling_bound hA M.divergence zero_le_one hf q hq

/-- The physical Schur upper bound doubles for an ideal positive
stabilization dominated by the pressure mass. -/
theorem stokesMatrixForms_stabilizedSchur_upper_dirichlet_dimension {d : ℕ}
    (Ω : Opens (FlowSpace d))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef)
    (hideal : ((stokesMatrixForms Ω φ ψ C).pressureMass - C).PosSemidef)
    (q : p → ℝ) :
    let M := stokesMatrixForms Ω φ ψ C
    q ⬝ᵥ (stokesStabilizedSchur M.velocity M.divergence C *ᵥ q) ≤
      2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) := by
  let M := stokesMatrixForms Ω φ ψ C
  have hS := stokesMatrixForms_schur_upper_dirichlet_dimension Ω φ ψ C hX hA q
  have hC : 0 ≤ q ⬝ᵥ ((M.pressureMass - C) *ᵥ q) := by
    simpa only [star_trivial] using hideal.dotProduct_mulVec_nonneg q
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hC
  change q ⬝ᵥ (stokesStabilizedSchur M.velocity M.divergence C *ᵥ q) ≤ _
  rw [stokesStabilizedSchur, add_mulVec, dotProduct_add, two_mul]
  exact add_le_add hS hC

omit [Fintype v] [Fintype p] [DecidableEq v] in
/-- On a bounded domain of positive dimension, the assembled Dirichlet
velocity stiffness is positive definite. -/
theorem stokesMatrixForms_velocity_posDef_of_zeroTrace_dimension {d : ℕ} [Finite v] [Finite p]
    (Ω : Opens (FlowSpace (d + 1))) (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1))))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero (d + 1) 1 2 Ω) :
    (stokesMatrixForms Ω φ ψ C).velocity.PosDef := by
  classical
  let := Fintype.ofFinite v
  let := Fintype.ofFinite p
  obtain ⟨a, ha, hcoer⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hb X hX
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · ext i j
    exact stokesVelocityForm_symmetric Ω (φ i) (φ j)
  · intro x hx
    rw [star_trivial, (stokesMatrixForms_quadratic Ω φ ψ C x 0).1]
    have hne : φ.equivFun.symm x ≠ 0 := by
      intro h
      exact hx (φ.equivFun.symm.injective (by simpa only [map_zero] using h))
    exact (mul_pos ha (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le (hcoer _)

/-- Without a boundary restriction the mixed planar Schur form has the
upper constant two. A positive inf–sup bound on the full pressure space
then gives the pressure-mass interval (3.169). -/
theorem proposition_3_24 (Ω : Opens (FlowSpace 2))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (hA : (stokesMatrixForms Ω φ ψ 0).velocity.PosDef)
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : let M := stokesMatrixForms Ω φ ψ 0
      ∀ q : p → ℝ, q ≠ 0 → γ ≤ stokesWeightedInfSup M.velocity M.divergence M.pressureMass q)
    (q : p → ℝ) (hq : q ≠ 0) :
    let M := stokesMatrixForms Ω φ ψ 0
    let S := stokesPressureSchur M.velocity M.divergence
    γ ^ 2 ≤ (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ∧
      (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤ 2 := by
  let M := stokesMatrixForms Ω φ ψ 0
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hl := (stokesInfSup_iff_schurLowerBound hA M.divergence hQ ⊤ hγ.le).mp
    (fun q _ hq => hstab q hq) q Submodule.mem_top
  have hm : 0 < q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  exact ⟨(le_div_iff₀ hm).mpr hl,
    (div_le_iff₀ hm).mpr (stokesMatrixForms_schur_upper_planar Ω φ ψ 0 hA q)⟩

/-- **Theorem 3.29** of [elman2014finite] for enclosed conforming pairs,
in any dimension. A sum-of-roots inf–sup constant $\delta$ gives the
quadratic lower constant $\delta^2/2$. Ideal stabilization adds at most
one pressure mass to the Dirichlet upper bound. -/
theorem theorem_3_29 {d : ℕ} (Ω : Opens (FlowSpace d))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef) (hC : C.PosSemidef)
    (hideal : ((stokesMatrixForms Ω φ ψ C).pressureMass - C).PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (q : p → ℝ) (hq : q ≠ 0)
    (hstab : let M := stokesMatrixForms Ω φ ψ C
      δ * Real.sqrt (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤
        stokesStabilizedInfSup M.velocity M.divergence C q) :
    let M := stokesMatrixForms Ω φ ψ C
    let S := stokesStabilizedSchur M.velocity M.divergence C
    δ ^ 2 / 2 ≤ (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ∧
      (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤ 2 := by
  let M := stokesMatrixForms Ω φ ψ C
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ C
  have hm : 0 < q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  have hlo := stokesStabilizedSchur_lower_of_infSup hA M.divergence hC hQ.posSemidef hδ.le q hstab
  have hhi := stokesMatrixForms_stabilizedSchur_upper_dirichlet_dimension Ω φ ψ C hX hA hideal q
  exact ⟨(le_div_iff₀ hm).mpr hlo, (div_le_iff₀ hm).mpr hhi⟩

/-- The mixed-boundary part of (3.191). In the plane the upper bound is
three. The dimension-dependent energy estimate gives $d+1$ in general. -/
theorem stokesStabilizedSchurRayleigh_mixed {d : ℕ} (Ω : Opens (FlowSpace d))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef) (hC : C.PosSemidef)
    (hideal : ((stokesMatrixForms Ω φ ψ C).pressureMass - C).PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (q : p → ℝ) (hq : q ≠ 0)
    (hstab : let M := stokesMatrixForms Ω φ ψ C
      δ * Real.sqrt (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤
        stokesStabilizedInfSup M.velocity M.divergence C q) :
    let M := stokesMatrixForms Ω φ ψ C
    let S := stokesStabilizedSchur M.velocity M.divergence C
    δ ^ 2 / 2 ≤ (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ∧
      (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤ (d : ℝ) + 1 := by
  let M := stokesMatrixForms Ω φ ψ C
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ C
  have hm : 0 < q ⬝ᵥ (M.pressureMass *ᵥ q) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  have hlo := stokesStabilizedSchur_lower_of_infSup hA M.divergence hC hQ.posSemidef hδ.le q hstab
  have hcouple := stokesMatrixForms_divergence_bound Ω φ ψ C (β := Real.sqrt (d : ℝ))
    (Real.sqrt_nonneg _) (fun u => by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact stokesDivergenceEnergyBounds_dimension Ω u)
  have hS := stokesPressureSchur_upper_of_coupling_bound hA M.divergence
    (Real.sqrt_nonneg _) hcouple q hm.le
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hS
  have hCq : 0 ≤ q ⬝ᵥ ((M.pressureMass - C) *ᵥ q) := by
    simpa only [star_trivial] using hideal.dotProduct_mulVec_nonneg q
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hCq
  refine ⟨(le_div_iff₀ hm).mpr hlo, (div_le_iff₀ hm).mpr ?_⟩
  change q ⬝ᵥ (stokesStabilizedSchur M.velocity M.divergence C *ᵥ q) ≤ _
  rw [stokesStabilizedSchur, add_mulVec, dotProduct_add, add_mul, one_mul]
  exact add_le_add hS hCq

variable [DecidableEq p]

/-- The mass-relative pressure Rayleigh interval on the Schur gauge and
the effective Euclidean condition bound, for the full assembled matrices
of the enclosed system. -/
def StokesDirichletSchurComparison (M : StokesMatrixForms v p) (γ c C : ℝ) : Prop :=
  let S := stokesPressureSchur M.velocity M.divergence
  let Q := M.pressureMass
  M.velocity.PosDef ∧
    (∀ q ∈ stokesSchurGauge S Q, q ≠ 0 →
      γ ^ 2 ≤ (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q)) ∧
      (q ⬝ᵥ (S *ᵥ q)) / (q ⬝ᵥ (Q *ᵥ q)) ≤ 1) ∧
    ∀ μ₁ ∈ pencilSpectrum S 1, ∀ μ₂ ∈ pencilSpectrum S 1,
      μ₁ ≠ 0 → μ₂ ≠ 0 → μ₂ / μ₁ ≤ C / (c * γ ^ 2)

private theorem stokesSchur_condition_of_mass_scale {S Q : Matrix p p ℝ}
    (hS : S.IsHermitian) (hQ : Q.PosDef) {c C γ s : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hs : 0 < s)
    (hlo : ∀ z ∈ stokesSchurGauge S Q, γ ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) ≤ z ⬝ᵥ (S *ᵥ z))
    (hhi : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQlo : ∀ z, c * s * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z))
    (hQhi : ∀ z, z ⬝ᵥ (Q *ᵥ z) ≤ C * s * (z ⬝ᵥ z))
    {μ₁ μ₂ : ℝ} (hm₁ : μ₁ ∈ pencilSpectrum S 1) (hm₂ : μ₂ ∈ pencilSpectrum S 1)
    (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    μ₂ / μ₁ ≤ C / (c * γ ^ 2) := by
  calc
    _ ≤ (C * s) / ((c * s) * γ ^ 2) :=
      stokesSchur_effectiveCondition_le hS hQ (mul_pos hc hs) hγ zero_lt_one hlo hhi
        (by simpa only [one_pow, mul_one] using hQlo)
        (by simpa only [one_pow, mul_one] using hQhi) h₁ h₂ hm₁ hm₂
    _ = _ := by field_simp

/-- **Theorem 3.22** of [elman2014finite], with the dimension made explicit.
For stable conforming Dirichlet pairs the pressure-mass bounds
$c h^n$ and $C h^n$ in dimension $n$ yield an effective condition bound independent of $h$.
The quotient uses the pressure-mass orthogonal complement of the kernel. -/
theorem theorem_3_22 {d : ℕ}
    (Ω : Opens (FlowSpace (d + 1))) (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1))))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero (d + 1) 1 2 Ω)
    {γ c C h : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hh : 0 < h)
    (hstab : let M := stokesMatrixForms Ω φ ψ 0
      ∀ q ∈ stokesSchurGauge (stokesPressureSchur M.velocity M.divergence) M.pressureMass,
        q ≠ 0 → γ ≤ stokesWeightedInfSup M.velocity M.divergence M.pressureMass q)
    (hQlo : ∀ q, c * h ^ (d + 1) * (q ⬝ᵥ q) ≤
      q ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ q))
    (hQhi : ∀ q, q ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ q) ≤
      C * h ^ (d + 1) * (q ⬝ᵥ q)) :
    StokesDirichletSchurComparison (stokesMatrixForms Ω φ ψ 0) γ c C := by
  let M := stokesMatrixForms Ω φ ψ 0
  let S := stokesPressureSchur M.velocity M.divergence
  let Q := M.pressureMass
  have hA := stokesMatrixForms_velocity_posDef_of_zeroTrace_dimension Ω hb φ ψ 0 hX
  have hQ := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hS := (stokesPressureSchur_posSemidef hA M.divergence).isHermitian
  have hlow := (stokesInfSup_iff_schurLowerBound hA M.divergence hQ
    (stokesSchurGauge S Q) hγ.le).mp hstab
  have hhigh := stokesMatrixForms_schur_upper_dirichlet_dimension Ω φ ψ 0 hX hA
  refine ⟨hA, ?_, ?_⟩
  · intro q hq hq₀
    have hm : 0 < q ⬝ᵥ (Q *ᵥ q) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq₀
    exact ⟨(le_div_iff₀ hm).mpr (hlow q hq), (div_le_iff₀ hm).mpr (by simpa using hhigh q)⟩
  · intro μ₁ hm₁ μ₂ hm₂ h₁ h₂
    exact stokesSchur_condition_of_mass_scale hS hQ hc hγ (pow_pos hh _) hlow
      (fun q => by simpa using hhigh q) hQlo hQhi hm₁ hm₂ h₁ h₂

/-- **Remark 3.23** of [elman2014finite]. The same Dirichlet Schur comparison
applies to a spatial conforming pair with the three-dimensional mass scaling. -/
theorem remark_3_23
    (Ω : Opens (FlowSpace 3)) (hb : Bornology.IsBounded (Ω : Set (FlowSpace 3)))
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (hX : ∀ (u : X) i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 3 1 2 Ω)
    {γ c C h : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hh : 0 < h)
    (hstab : let M := stokesMatrixForms Ω φ ψ 0
      ∀ q ∈ stokesSchurGauge (stokesPressureSchur M.velocity M.divergence) M.pressureMass,
        q ≠ 0 → γ ≤ stokesWeightedInfSup M.velocity M.divergence M.pressureMass q)
    (hQlo : ∀ q, c * h ^ 3 * (q ⬝ᵥ q) ≤ q ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ q))
    (hQhi : ∀ q, q ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ q) ≤ C * h ^ 3 * (q ⬝ᵥ q)) :
    StokesDirichletSchurComparison (stokesMatrixForms Ω φ ψ 0) γ c C :=
  theorem_3_22 (d := 2) Ω hb φ ψ hX hγ hc hh hstab hQlo hQhi

end

end ElmanSilvesterWathen.Chapter03
