/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Basic

/-!
# Reduction of planar frictional contact to an LCP

Given an inverse stiffness operator, the three nonnegative variables are normal
force, upper tangential slack and negative slip. The tangential force equals
friction times normal force minus its upper slack. Substituting this identity
into equilibrium and the two contact slacks gives the reduced affine field.
-/

namespace FrictionalContact

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

/-- Euclidean space for the normal force, upper tangential slack and negative slip. -/
abbrev ReducedState (ι : Type*) [Fintype ι] :=
  EuclideanSpace ℝ (ι ⊕ (ι ⊕ ι))

local notation "Z" => ReducedState ι

/-- Pack the three contact blocks into the reduced state. -/
def pack (p v l : X) : Z :=
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp p) (Sum.elim (WithLp.ofLp v) (WithLp.ofLp l)))

private def restrict {κ : Type*} [Fintype κ] (f : ι → κ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] X where
  toFun x := WithLp.toLp 2 fun i => x (f i)
  map_add' x y := by ext i; rfl
  map_smul' d x := by ext i; rfl

/-- The normal force component of a reduced state. -/
def normalBlock : Z →ₗ[ℝ] X := restrict Sum.inl

/-- The upper tangential slack component of a reduced state. -/
def slackBlock : Z →ₗ[ℝ] X := restrict (Sum.inr ∘ Sum.inl)

/-- The negative slip component of a reduced state. -/
def slipBlock : Z →ₗ[ℝ] X := restrict (Sum.inr ∘ Sum.inr)

@[simp] theorem normalBlock_pack (p v l : X) : normalBlock (pack p v l) = p := by
  ext i
  rfl

@[simp] theorem slackBlock_pack (p v l : X) : slackBlock (pack p v l) = v := by
  ext i
  rfl

@[simp] theorem slipBlock_pack (p v l : X) : slipBlock (pack p v l) = l := by
  ext i
  rfl

private theorem pack_add (p v l p' v' l' : X) :
    pack p v l + pack p' v' l' = pack (p + p') (v + v') (l + l') := by
  ext i
  rcases i with j | j
  · rfl
  rcases j with j | j <;> rfl

private theorem pack_smul (c : ℝ) (p v l : X) :
    c • pack p v l = pack (c • p) (c • v) (c • l) := by
  ext i
  rcases i with j | j
  · rfl
  rcases j with j | j <;> rfl

private def stack {W : Type*} [AddCommMonoid W] [Module ℝ W] (a b c : W →ₗ[ℝ] X) :
    W →ₗ[ℝ] Z where
  toFun x := pack (a x) (b x) (c x)
  map_add' x y := by simp only [map_add, pack_add]
  map_smul' t x := by simp only [map_smul, pack_smul, RingHom.id_apply]

/-- The pairing with a packed vector is the sum of its three block pairings. -/
theorem inner_pack (x : Z) (p v l : X) :
    inner ℝ x (pack p v l) =
      inner ℝ (normalBlock x) p + inner ℝ (slackBlock x) v + inner ℝ (slipBlock x) l := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, add_assoc]
  rfl

/-- A vector in the reduced orthant has nonnegative coordinates in each contact block. -/
theorem mem_nonnegOrthant_iff {x : Z} :
    x ∈ Complementarity.nonnegOrthant (ι ⊕ (ι ⊕ ι)) ↔
      (∀ i, 0 ≤ normalBlock x i) ∧ (∀ i, 0 ≤ slackBlock x i) ∧
      (∀ i, 0 ≤ slipBlock x i) := by
  rw [Complementarity.mem_nonnegOrthant_iff, Sum.forall, Sum.forall]
  rfl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The contact load after replacing tangential force by $\mu p_n-v^+$. -/
noncomputable def contactLoad (N T : U →ₗ[ℝ] X) (μ : ℝ) : Z →ₗ[ℝ] U :=
  N.adjoint.comp normalBlock + μ • (T.adjoint.comp normalBlock) - T.adjoint.comp slackBlock

theorem contactLoad_apply (N T : U →ₗ[ℝ] X) (μ : ℝ) (x : Z) :
    contactLoad N T μ x =
      N.adjoint (normalBlock x) + μ • T.adjoint (normalBlock x) - T.adjoint (slackBlock x) :=
  rfl

/-- The linear part of the reduced affine map. Here $R$ is inverse stiffness. -/
noncomputable def reducedLinearMap (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (μ : ℝ) :
    Z →ₗ[ℝ] Z :=
  let W := R.comp (contactLoad N T μ)
  stack (N.comp W) (-(T.comp W) + slipBlock) ((2 * μ) • normalBlock - slackBlock)

theorem reducedLinearMap_apply (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (μ : ℝ) (x : Z) :
    reducedLinearMap N T R μ x =
      pack (N (R (contactLoad N T μ x))) (-T (R (contactLoad N T μ x)) + slipBlock x)
        ((2 * μ) • normalBlock x - slackBlock x) :=
  rfl

/-- The constant part of the reduced affine map. -/
def reducedOffset (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (f : U) (g : X) (uRef : U) : Z :=
  pack (g - N (R f)) (T (R f - uRef)) 0

/-- Recover the displacement from the reduced state by solving force equilibrium. -/
noncomputable def reducedDisplacement (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (f : U)
    (μ : ℝ) (x : Z) : U :=
  R (f - contactLoad N T μ x)

private theorem reducedField_apply (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (f : U) (g : X)
    (uRef : U) (μ : ℝ) (x : Z) :
    reducedOffset N T R f g uRef + reducedLinearMap N T R μ x =
      pack (g - N (reducedDisplacement N T R f μ x))
        (T (reducedDisplacement N T R f μ x - uRef) + slipBlock x)
        ((2 * μ) • normalBlock x - slackBlock x) := by
  rw [reducedOffset, reducedLinearMap_apply, pack_add, zero_add]
  congr 1
  · simp only [reducedDisplacement, map_sub]
    abel
  · simp only [reducedDisplacement, map_sub]
    abel

private theorem isReducedSolution_iff
    (N T : U →ₗ[ℝ] X) (R : U →ₗ[ℝ] U) (f : U) (g : X) (uRef : U) (μ : ℝ) (x : Z) :
    let u := reducedDisplacement N T R f μ x
    Complementarity.IsNonlinearSolution
      (fun y => reducedOffset N T R f g uRef + reducedLinearMap N T R μ y) x ↔
        normalContact (normalBlock x) (g - N u) ∧
        normalContact (slackBlock x) (T (u - uRef) + slipBlock x) ∧
        normalContact (slipBlock x) ((2 * μ) • normalBlock x - slackBlock x) := by
  dsimp only
  rw [Complementarity.isNonlinearSolution_iff, reducedField_apply, Sum.forall, Sum.forall]
  rfl

omit [Fintype ι] in
private theorem twice_smul_sub {μ : ℝ} (p v : X) : μ • p + (μ • p - v) = (2 * μ) • p - v := by
  rw [show (2 : ℝ) * μ = μ + μ by ring, add_smul]
  abel

/-- The contact equations have a solution if and only if the three-block reduced LCP
has a solution, when the supplied operator is a two-sided inverse of stiffness. -/
theorem exists_solution_iff_exists_reduced (M R : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X)
    (hMR : Function.LeftInverse M R) (hRM : Function.LeftInverse R M)
    (f : U) (g : X) (uRef : U) (μ : ℝ) :
    (∃ u : U, ∃ p v lPlus lMinus : X, IsSolution M N T f g uRef μ u p v lPlus lMinus) ↔
      ∃ x : Z, Complementarity.IsNonlinearSolution
        (fun y => reducedOffset N T R f g uRef + reducedLinearMap N T R μ y) x := by
  constructor
  · rintro ⟨u, p, v, lPlus, lMinus, heq, hn, hslip, hPlus, hMinus⟩
    let w := μ • p - v
    let x := pack p w lMinus
    have hload : contactLoad N T μ x = N.adjoint p + T.adjoint v := by
      simp only [x, w, contactLoad_apply, normalBlock_pack, slackBlock_pack, map_sub, map_smul]
      abel
    have hdisp : reducedDisplacement N T R f μ x = u := by
      rw [reducedDisplacement, hload, ← heq]
      rw [show M u + N.adjoint p + T.adjoint v - (N.adjoint p + T.adjoint v) = M u by abel]
      exact hRM u
    have hslip' : T (u - uRef) + lMinus = lPlus := by rw [hslip, sub_add_cancel]
    refine ⟨x, (isReducedSolution_iff N T R f g uRef μ x).mpr ?_⟩
    simp only [hdisp, x, normalBlock_pack, slackBlock_pack, slipBlock_pack, hslip']
    refine ⟨hn, by simpa only [w] using normalContact_comm.mp hPlus, ?_⟩
    rw [← twice_smul_sub, show μ • p - w = v by dsimp only [w]; abel]
    exact hMinus
  · rintro ⟨x, hx⟩
    let u := reducedDisplacement N T R f μ x
    let p := normalBlock x
    let w := slackBlock x
    let lMinus := slipBlock x
    let v := μ • p - w
    let lPlus := T (u - uRef) + lMinus
    obtain ⟨hn, hPlus, hMinus⟩ := (isReducedSolution_iff N T R f g uRef μ x).mp hx
    have hv : μ • p - v = w := by dsimp only [v]; abel
    have hload : contactLoad N T μ x = N.adjoint p + T.adjoint v := by
      simp only [v, p, w, contactLoad_apply, map_sub, map_smul]
      abel
    refine ⟨u, p, v, lPlus, lMinus, ?_, hn, ?_, ?_⟩
    · change M (R (f - contactLoad N T μ x)) + N.adjoint p + T.adjoint v = f
      rw [hMR, hload]
      abel
    · exact (add_sub_cancel_right (T (u - uRef)) lMinus).symm
    · constructor
      · rw [hv]
        exact normalContact_comm.mp hPlus
      · change normalContact lMinus (μ • p + (μ • p - w))
        rw [twice_smul_sub]
        exact hMinus

end FrictionalContact
