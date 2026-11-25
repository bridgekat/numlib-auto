/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Elman, Silvester and Wathen, §9.2.5. The pressure-potential eigenproblem

In the enclosed-flow problem of [elman2014finite], the velocity has zero trace on the entire
boundary. For a strong solution, the momentum equation forces the pressure to have zero outward
normal derivative. Green's identities then give the weak equations, and conforming Galerkin
testing gives the mixed pencil with velocity mass $Q$, negative divergence $B$, and pressure
stiffness $A_p$.

## Main definitions

* Equation (9.49). `ElmanSilvesterWathen.Chapter09.IsPressurePotentialStrong` gives the two
  interior equations with zero velocity trace.
* `ElmanSilvesterWathen.Chapter09.IsPressurePotentialWeak` gives the weak equations with trial
  membership in the velocity and pressure spaces.
* Equation (9.50). `ElmanSilvesterWathen.Chapter09.pressurePotentialGalerkinPencil` assembles the
  two block matrices from conforming velocity and pressure bases.

## Main results

* Equation (9.48). `ElmanSilvesterWathen.Chapter09.pressurePotential_factors_singular` shows
  that a nonzero pressure vector in the kernel of the discrete gradient makes both factors singular.
* Equation (9.49). `ElmanSilvesterWathen.Chapter09.IsPressurePotentialStrong.toWeak` derives the
  weak equations with all $H^1(\Omega)$ pressure tests.
* Equation (9.50). `ElmanSilvesterWathen.Chapter09.pressurePotential_continuousMixed` identifies
  the weak Galerkin equations with the mixed pencil equation in basis coordinates.

The Schur reduction (9.51) is
`ElmanSilvesterWathen.Chapter09.pressurePotentialPencil_eigenvector_iff`.
The factors in (9.48) are `ElmanSilvesterWathen.Chapter09.pressureDivergenceLaplacian` and
`ElmanSilvesterWathen.Chapter09.pressureCommutatorCompressed`.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {D : BoundaryData Ω}

/-- **Equation (9.48)** of [elman2014finite]. Every nonzero pressure vector
in the kernel of the discrete gradient makes both mass-scaled commutator factors singular. -/
theorem pressurePotential_factors_singular {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (p : m → ℝ) (hp : p ≠ 0) (hB : Bᵀ *ᵥ p = 0) :
    ¬ IsUnit (pressureDivergenceLaplacian T B) ∧
      ¬ IsUnit (pressureCommutatorCompressed T F B) := by
  have h₁ : pressureDivergenceLaplacian T B *ᵥ p = 0 := by
    simp only [pressureDivergenceLaplacian, ← mulVec_mulVec, hB, mulVec_zero]
  have h₂ : pressureCommutatorCompressed T F B *ᵥ p = 0 := by
    simp only [pressureCommutatorCompressed, ← mulVec_mulVec, hB, mulVec_zero]
  exact ⟨fun h => hp (mulVec_injective_iff_isUnit.mpr h (h₁.trans (mulVec_zero _).symm)),
    fun h => hp (mulVec_injective_iff_isUnit.mpr h (h₂.trans (mulVec_zero _).symm))⟩

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "H₂" => SobolevEuclidean d 2 2 Ω
local notation "V" => StokesVelocity Ω
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "val" => fnL ℝ basis 1 2 Ω volume
local notation "lower" => toLowerOrderL ℝ basis 2 Ω volume (by decide : 1 ≤ 2)
local notation "∂₂[" i "]" => partialDerivL ℝ basis 2 Ω volume i
local notation "V₀[" T "]" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (stokesBoundaryTrace Ω T univ))

/-- **Equation (9.49)** of [elman2014finite]. The two interior equations
are $u + \nabla p = z u$ and $-\operatorname{div} u = z(-\Delta p)$.
The pressure belongs to $H^2(\Omega)$ and the velocity has zero trace on the full physical
boundary. -/
structure IsPressurePotentialStrong (T : D.TraceFamily) (z : ℝ) (u : V) (p : H₂) : Prop where
  velocity_mem : u ∈ V₀[T]
  momentum : ∀ i, u i + ∂₂[i] p = z • u i
  divergence : -stokesDivergence Ω u = z • (-sobolevLaplacianL Ω p)

/-- The first interior equation and the homogeneous velocity trace give the
homogeneous Neumann condition of the pressure Laplacian. -/
theorem IsPressurePotentialStrong.normalTrace_eq_zero {T : D.TraceFamily} {z : ℝ}
    {u : V} {p : H₂} (h : IsPressurePotentialStrong T z u p) :
    T.normalTrace p =ᵐ[D.σ] 0 := by
  have hu := (stokesFullTrace_eq_zero_iff Ω T u).mp h.velocity_mem
  have hp (i : Fin d) : T.traceL 2 ENNReal.ofNat_ne_top (∂₂[i] p) = 0 := by
    have he := congrArg (T.traceL 2 ENNReal.ofNat_ne_top) (h.momentum i)
    simpa only [map_add, map_smul, hu i, zero_add, smul_zero] using he
  have hae (i : Fin d) : (T.traceL 2 ENNReal.ofNat_ne_top (∂₂[i] p) :
      FlowSpace d → ℝ) =ᵐ[D.σ] 0 := Lp.eq_zero_iff_ae_eq_zero.mp (hp i)
  filter_upwards [ae_all_iff.2 hae] with x hx
  simp only [BoundaryData.TraceFamily.normalTrace, hx, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]

/-- A weak pressure-potential solution lies in the velocity space $X$ and pressure space $P$.
The momentum equation uses the velocity mass and the negative divergence pairing. The second
equation pairs the negative divergence of the velocity with pressure tests and uses the pressure
Dirichlet form. For the continuous problem, $X$ consists of full zero-trace velocities and
$P = H^1(\Omega)$. -/
structure IsPressurePotentialWeak (X : Submodule ℝ V) (P : Submodule ℝ H) (z : ℝ)
    (u : V) (p : H) : Prop where
  velocity_mem : u ∈ X
  pressure_mem : p ∈ P
  momentum : ∀ v : X, unsteadyVelocityMassForm Ω u v - conformingPressureDivergenceForm Ω p v =
    z * unsteadyVelocityMassForm Ω u v
  divergence : ∀ q : P,
    -conformingPressureDivergenceForm Ω q u = z * Elliptic.dirichletForm Ω p q

private theorem pressurePotential_gradient_green (T : D.TraceFamily) (p : H) (v : V)
    (hv : v ∈ V₀[T]) :
    pressureGradientForm Ω p v = -conformingPressureDivergenceForm Ω p v := by
  have ht (i : Fin d) : Chapter01.poissonBoundaryTrace T univ (v i) = 0 :=
    congrArg (fun w : StokesBoundaryValues (D.σ.restrict univ) => w i)
      (show stokesBoundaryTrace Ω T univ v = 0 from hv)
  have hn : pressureGradientNormalTrace T (∅ : Set (FlowSpace d))ᶜ v = 0 := by
    rw [compl_empty]
    exact pressureGradientNormalTrace_eq_zero_of_components T univ v ht
  have hg := pressureGradientForm_green T (ΓN := ∅) MeasurableSet.empty p v hn
  simpa only [pressureGradientBoundaryForm_apply, setIntegral_empty, add_zero] using hg

/-- The physical Green identities give the continuous weak problem for every
strong solution of (9.49). The pressure test has arbitrary trace. -/
theorem IsPressurePotentialStrong.toWeak {T : D.TraceFamily} {z : ℝ}
    {u : V} {p : H₂} (h : IsPressurePotentialStrong T z u p) :
    IsPressurePotentialWeak V₀[T] ⊤ z u (lower p) := by
  refine ⟨h.velocity_mem, Submodule.mem_top, ?_, ?_⟩
  · intro v
    rw [sub_eq_add_neg, ← pressurePotential_gradient_green T _ _ v.property,
      unsteadyVelocityMassForm_apply, pressureGradientForm_apply, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hderiv : val (∂₂[i] p) = weakDeriv (lower p) (MultiIndexLE.single i) :=
      (fnL_partialDerivL (k := 1) i p).trans (weakDeriv_toLowerOrderL_single (k := 1) i p).symm
    have hi : val (u i) + weakDeriv (lower p) (MultiIndexLE.single i) = z • val (u i) := by
      simpa only [map_add, map_smul, hderiv] using congrArg val (h.momentum i)
    let ui : StokesPressure Ω := val (u i)
    let vi : StokesPressure Ω := val ((v : V) i)
    let gi : StokesPressure Ω := weakDeriv (lower p) (MultiIndexLE.single i)
    change ⟪ui, vi⟫_ℝ + ⟪gi, vi⟫_ℝ = z * ⟪ui, vi⟫_ℝ
    calc
      _ = ⟪ui + gi, vi⟫_ℝ := (inner_add_left ui gi vi).symm
      _ = ⟪z • ui, vi⟫_ℝ := congrArg (fun w : StokesPressure Ω => ⟪w, vi⟫_ℝ) hi
      _ = _ := real_inner_smul_left ui vi z
  · intro q
    let f : StokesPressure Ω := -sobolevLaplacianL Ω p
    let q₀ : StokesPressure Ω := val (q : H)
    have hA : Elliptic.dirichletForm Ω (lower p) (q : H) = ⟪f, q₀⟫_ℝ :=
      (enclosedPCD_neumann_laplacian T p h.normalTrace_eq_zero (q : H)).trans
        (Elliptic.load_apply_inner Ω f (q : H))
    rw [hA, conformingPressureDivergenceForm_apply]
    change -⟪q₀, stokesDivergence Ω u⟫_ℝ = z * ⟪f, q₀⟫_ℝ
    calc
      _ = ⟪q₀, -stokesDivergence Ω u⟫_ℝ := (inner_neg_right q₀ _).symm
      _ = ⟪q₀, z • f⟫_ℝ :=
        congrArg (fun w : StokesPressure Ω => ⟪q₀, w⟫_ℝ) h.divergence
      _ = z * ⟪q₀, f⟫_ℝ := real_inner_smul_right q₀ f z
      _ = _ := congrArg (z * ·) (real_inner_comm f q₀)

section Galerkin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {X : Submodule ℝ (StokesVelocity Ω)} {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}

private theorem coe_basisSum {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} (b : Basis I ℝ S) (x : I → ℝ) :
    (b.equivFun.symm x : E) = ∑ i, x i • (b i : E) := by
  change S.subtype (b.equivFun.symm x) = _
  rw [b.equivFun_symm_apply, map_sum]
  simp

private theorem eq_iff_dotProduct_left {I : Type*} [Fintype I] (a b : I → ℝ) :
    a = b ↔ ∀ c, c ⬝ᵥ a = c ⬝ᵥ b := by
  simp_rw [dotProduct_comm _ a, dotProduct_comm _ b]
  exact dotProduct_eq_iff.symm

private theorem pressurePotentialPencil_mulVec_iff (Q : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (A : Matrix κ κ ℝ) (z : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    (pressurePotentialPencil Q B A).1 *ᵥ Sum.elim x y =
      z • ((pressurePotentialPencil Q B A).2 *ᵥ Sum.elim x y) ↔
    Q *ᵥ x + Bᵀ *ᵥ y = z • (Q *ᵥ x) ∧ B *ᵥ x = z • (A *ᵥ y) := by
  have hsmul (a : ι → ℝ) (b : κ → ℝ) :
      z • Sum.elim a b = Sum.elim (z • a) (z • b) := by
    funext i
    cases i <;> rfl
  simp only [pressurePotentialPencil, navierStokesSystemMatrix, navierStokesBlockDiagonal,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_zero, zero_mulVec,
    zero_add, add_zero, hsmul, Sum.elim_eq_iff]

variable (Ω) in
/-- **Equation (9.50)** of [elman2014finite]. The mixed pencil consists of the block matrices
$\left[\begin{smallmatrix}Q&B^T\\B&0\end{smallmatrix}\right]$ and
$\operatorname{diag}(Q,A_p)$, where $Q$ is the velocity $L^2$ mass matrix, $B$ is the
negative divergence matrix and $A_p$ is the pressure stiffness matrix of (9.17). -/
noncomputable def pressurePotentialGalerkinPencil (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ × Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  pressurePotentialPencil (unsteadyVelocityMass Ω φ)
    (pressureGradientDivergenceMatrix (Ω := Ω) (fun i => (φ i : V)) (fun j => (ψ j : H)))
    (pressureLaplacianMatrix Ω (fun j => (ψ j : H)))

set_option maxHeartbeats 600000 in
-- Rewriting the basis expansions requires elaborating the Sobolev submodule coercions.
/-- **Equation (9.50)** of [elman2014finite]. The reconstructed velocity and pressure solve the
weak Galerkin equations for (9.49) if and only if their coefficient vector solves the mixed
block pencil equation. The conforming velocity space has zero full trace, and the pressure
space is a subspace of $H^1(\Omega)$ with the Neumann condition encoded by the stiffness form. -/
theorem pressurePotential_continuousMixed (T : D.TraceFamily) (hX : X ≤ V₀[T])
    (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (z : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    IsPressurePotentialWeak (Ω := Ω) X P z
        (φ.equivFun.symm x : V) (ψ.equivFun.symm y : H) ↔
      (pressurePotentialGalerkinPencil Ω φ ψ).1 *ᵥ Sum.elim x y =
        z • ((pressurePotentialGalerkinPencil Ω φ ψ).2 *ᵥ Sum.elim x y) := by
  let v (a : ι → ℝ) := (φ.equivFun.symm a : V)
  let q (b : κ → ℝ) := (ψ.equivFun.symm b : H)
  let Q := unsteadyVelocityMass Ω φ
  let B := pressureGradientDivergenceMatrix (Ω := Ω) (fun i => (φ i : V)) (fun j => (ψ j : H))
  let A := pressureLaplacianMatrix Ω (fun j => (ψ j : H))
  have hQ (a c : ι → ℝ) : c ⬝ᵥ (Q *ᵥ a) = unsteadyVelocityMassForm Ω (v a) (v c) := by
    simp only [v, coe_basisSum]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real (unsteadyVelocityMassForm Ω) _ a c
  have hA (b e : κ → ℝ) : e ⬝ᵥ (A *ᵥ b) = Elliptic.dirichletForm Ω (q b) (q e) := by
    simp only [q, coe_basisSum]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real (Elliptic.dirichletForm Ω) _ b e
  have hG : pressureGradientMatrix (Ω := Ω) (fun i => (φ i : V))
      (fun j => (ψ j : H)) = Bᵀ := by
    ext i j
    exact pressurePotential_gradient_green T (ψ j) (φ i) (hX (φ i).property)
  have hBt (a : ι → ℝ) (b : κ → ℝ) :
      a ⬝ᵥ (Bᵀ *ᵥ b) = -conformingPressureDivergenceForm Ω (q b) (v a) := by
    have hrow (i : ι) : (Bᵀ *ᵥ b) i = -conformingPressureDivergenceForm Ω (q b) (φ i) := by
      rw [← hG, pressureGradientMatrix_mulVec, ← coe_basisSum ψ b]
      exact pressurePotential_gradient_green T (q b) (φ i) (hX (φ i).property)
    rw [show v a = ∑ i, a i • (φ i : V) from coe_basisSum φ a]
    simp only [dotProduct, hrow, map_sum, map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  have hB (a : ι → ℝ) (b : κ → ℝ) :
      b ⬝ᵥ (B *ᵥ a) = -conformingPressureDivergenceForm Ω (q b) (v a) := by
    exact (Matrix.dotProduct_transpose_mulVec B a b).symm.trans (hBt a b)
  change _ ↔ (pressurePotentialPencil Q B A).1 *ᵥ Sum.elim x y =
    z • ((pressurePotentialPencil Q B A).2 *ᵥ Sum.elim x y)
  rw [pressurePotentialPencil_mulVec_iff, eq_iff_dotProduct_left (Q *ᵥ x + Bᵀ *ᵥ y),
    eq_iff_dotProduct_left (B *ᵥ x)]
  simp_rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hQ, hB, hBt, hA, ← sub_eq_add_neg]
  constructor
  · intro h
    exact ⟨fun a => h.momentum (φ.equivFun.symm a), fun b => h.divergence (ψ.equivFun.symm b)⟩
  · rintro ⟨hm, hd⟩
    refine ⟨(φ.equivFun.symm x).property, (ψ.equivFun.symm y).property, ?_, ?_⟩
    · intro w
      simpa only [v, LinearEquiv.symm_apply_apply] using hm (φ.equivFun w)
    · intro r
      simpa only [q, LinearEquiv.symm_apply_apply] using hd (ψ.equivFun r)

end Galerkin

end ElmanSilvesterWathen.Chapter09
