/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Continuation
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Regularization

/-!
# Existence for coercive planar frictional contact

The free displacement and tangential force and the three nonnegative contact
blocks form a mixed complementarity problem. The uniform bound for its
positive identity regularizations gives existence by continuation.
-/

open Set Metric Bornology RealInnerProductSpace

namespace FrictionalContact

variable {ι U : Type*} [Fintype ι] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => WithLp 2 (U × X)
local notation "Z" => ReducedState ι
local notation "S" => ContactState U ι

/-- The contact cone allows free displacement and tangential force and
requires nonnegativity of the normal force and two slip blocks. -/
def mixedContactCone : PointedCone ℝ S where
  carrier := WithLp.ofLp ⁻¹' (univ ×ˢ Complementarity.nonnegOrthant (ι ⊕ (ι ⊕ ι)))
  zero_mem' := ⟨mem_univ _, fun i => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨mem_univ _, fun i => ?_⟩
    change 0 ≤ (x.snd + y.snd) i
    rw [PiLp.add_apply]
    exact add_nonneg (hx.2 i) (hy.2 i)
  smul_mem' := by
    intro t x hx
    refine ⟨mem_univ _, fun i => ?_⟩
    change 0 ≤ ((t : ℝ) • x.snd) i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg t.2 (hx.2 i)

/-- The mixed affine field comprises equilibrium and slip balance in its
free block and the three contact slacks in its nonnegative block. -/
noncomputable def mixedContactField (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X)
    (uRef : U) (μ : ℝ) (x : S) : S :=
  let u := x.fst.fst
  let pt := x.fst.snd
  let pn := normalBlock x.snd
  let lPlus := slackBlock x.snd
  let lMinus := slipBlock x.snd
  contactState (M u + T.adjoint pt + N.adjoint pn - f)
    (-T (u - uRef) + lPlus - lMinus) (g - N u) (μ • pn - pt) (μ • pn + pt)

omit [FiniteDimensional ℝ U] in
/-- The cone of admissible contact states is closed. -/
theorem isClosed_mixedContactCone : IsClosed ((mixedContactCone : PointedCone ℝ S) : Set S) := by
  have he : ((mixedContactCone : PointedCone ℝ S) : Set S) =
      ⋂ i : ι ⊕ (ι ⊕ ι), {x : S | 0 ≤ x.snd i} := by
    ext x
    change (True ∧ ∀ i, 0 ≤ x.snd i) ↔ _
    simp only [true_and, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_snd 2 Y Z))

private theorem continuous_pack_comp {W : Type*} [TopologicalSpace W] {p v l : W → X}
    (hp : Continuous p) (hv : Continuous v) (hl : Continuous l) :
    Continuous (fun x => pack (p x) (v x) (l x)) := by
  unfold pack
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  rcases i with i | (i | i)
  · exact (PiLp.continuous_apply 2 _ i).comp hp
  · exact (PiLp.continuous_apply 2 _ i).comp hv
  · exact (PiLp.continuous_apply 2 _ i).comp hl

/-- The mixed contact field is continuous. -/
theorem continuous_mixedContactField (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X)
    (uRef : U) (μ : ℝ) : Continuous (mixedContactField M N T f g uRef μ) := by
  have hM := M.continuous_of_finiteDimensional
  have hN := N.continuous_of_finiteDimensional
  have hT := T.continuous_of_finiteDimensional
  have hNa := N.adjoint.continuous_of_finiteDimensional
  have hTa := T.adjoint.continuous_of_finiteDimensional
  have hn := (normalBlock : Z →ₗ[ℝ] X).continuous_of_finiteDimensional
  have hp := (slackBlock : Z →ₗ[ℝ] X).continuous_of_finiteDimensional
  have hm := (slipBlock : Z →ₗ[ℝ] X).continuous_of_finiteDimensional
  unfold mixedContactField contactState
  dsimp only
  apply (WithLp.prod_continuous_toLp 2 Y Z).comp
  apply Continuous.prodMk
  · fun_prop
  · apply continuous_pack_comp <;> fun_prop

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] in
private theorem eta_contactState (x : S) :
    contactState x.fst.fst x.fst.snd (normalBlock x.snd) (slackBlock x.snd) (slipBlock x.snd) =
      x := by
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · rfl
  · change pack (normalBlock x.snd) (slackBlock x.snd) (slipBlock x.snd) = x.snd
    ext i
    rcases i with i | (i | i) <;> rfl

/-- Complementarity for the positively regularized mixed contact field is
equivalent to the five regularized contact equations. The identity holds
for every scalar parameter, including zero. -/
theorem isSolution_mixedContactField_iff (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X)
    (uRef : U) (μ τ : ℝ) (u : U) (pt pn lPlus lMinus : X) :
    Complementarity.IsSolution (mixedContactCone : PointedCone ℝ S)
      (fun x => mixedContactField M N T f g uRef μ x + τ • x)
      (contactState u pt pn lPlus lMinus) ↔
    IsRegularizedSolution M N T f g uRef μ τ u pt pn lPlus lMinus := by
  let F (x : S) := mixedContactField M N T f g uRef μ x + τ • x
  let G (x : Y × Z) := (F (WithLp.toLp 2 x)).fst
  let H (x : Y × Z) := (F (WithLp.toLp 2 x)).snd
  let x : Y × Z := (WithLp.toLp 2 (u, pt), pack pn lPlus lMinus)
  have hMixed := Complementarity.isMixedSolution_iff_isSolution G H x
  change Complementarity.IsMixedSolution G H x ↔
    Complementarity.IsSolution (mixedContactCone : PointedCone ℝ S) F
      (contactState u pt pn lPlus lMinus) at hMixed
  change Complementarity.IsSolution (mixedContactCone : PointedCone ℝ S) F
    (contactState u pt pn lPlus lMinus) ↔ _
  rw [← hMixed, Complementarity.isMixedSolution_iff, Sum.forall, Sum.forall]
  have hG : G x = WithLp.toLp 2
      (((M u + T.adjoint pt + N.adjoint pn - f) + τ • u),
        (-T (u - uRef) + lPlus - lMinus + τ • pt)) := by
    simp only [G, x, F, mixedContactField, contactState, WithLp.fst, WithLp.snd,
      normalBlock_pack, slackBlock_pack, slipBlock_pack]
    rfl
  have hH : H x = pack (g - N u + τ • pn) (μ • pn - pt + τ • lPlus)
      (μ • pn + pt + τ • lMinus) := by
    simp only [H, x, F, mixedContactField, contactState, WithLp.fst, WithLp.snd,
      normalBlock_pack, slackBlock_pack, slipBlock_pack]
    ext i
    rcases i with i | (i | i) <;> rfl
  have hEq : M u + T.adjoint pt + N.adjoint pn - f + τ • u =
      M u + τ • u + T.adjoint pt + N.adjoint pn - f := by abel
  have hSlip : -T (u - uRef) + lPlus - lMinus + τ • pt =
      (τ • pt - T (u - uRef)) - (-lPlus + lMinus) := by abel
  rw [hG, hH, WithLp.toLp_eq_zero, Prod.mk_eq_zero, hEq, hSlip, sub_eq_zero, sub_eq_zero]
  change ((_ ∧ _) ∧ normalContact pn (g - N u + τ • pn) ∧
    normalContact lPlus (μ • pn - pt + τ • lPlus) ∧
    normalContact lMinus (μ • pn + pt + τ • lMinus)) ↔
      IsRegularizedSolution M N T f g uRef μ τ u pt pn lPlus lMinus
  unfold IsRegularizedSolution
  tauto

/-- A coercive stiffness and a trivial restricted force kernel give existence
of a frictional contact state for every nonnegative friction coefficient. -/
theorem exists_isSolution_of_coercive (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X)
    (uRef : U) (μ : ℝ) (hM : M.IsCoercive) (hRank : hasTrivialNonnegativeForceKernel N T)
    (hμ : 0 ≤ μ) :
    ∃ (u : U) (pn pt lPlus lMinus : X), IsSolution M N T f g uRef μ u pn pt lPlus lMinus := by
  let K : PointedCone ℝ S := mixedContactCone
  let F := mixedContactField M N T f g uRef μ
  obtain ⟨η, _, hη⟩ := exists_uniform_bound_regularizedSolution
    (f := f) (g := g) (uRef := uRef) hM hRank hμ
  have hB : IsBounded (⋃ (t : ℝ) (_ : 0 < t),
      {x : S | Complementarity.IsSolution (K : Set S) (fun y => F y + t • id y) x}) := by
    refine (isBounded_closedBall (x := (0 : S)) (r := η)).subset ?_
    intro x hx
    obtain ⟨τ, hτ, hx⟩ := mem_iUnion₂.mp hx
    change Complementarity.IsSolution (K : Set S) (fun y => F y + τ • y) x at hx
    rw [← eta_contactState x] at hx ⊢
    apply mem_closedBall_zero_iff.mpr
    exact hη _ hτ _ _ _ _ _ ((isSolution_mixedContactField_iff ..).1 hx)
  obtain ⟨x, hx⟩ := Complementarity.exists_isSolution_of_bounded_regularizations K
    isClosed_mixedContactCone (continuous_mixedContactField M N T f g uRef μ).continuousOn
    continuous_id.continuousOn (fun x _ => real_inner_self_nonneg (x := x))
    (fun x hx => inner_self_eq_zero.mp (Complementarity.isSolution_iff.mp hx).2.2) hB
  have hx₀ : Complementarity.IsSolution (K : Set S) (fun y => F y + (0 : ℝ) • y) x := by
    simpa only [zero_smul, add_zero, F] using hx
  rw [← eta_contactState x] at hx₀
  exact ⟨_, _, _, _, _, (isRegularizedSolution_zero_iff ..).1
    ((isSolution_mixedContactField_iff ..).1 hx₀)⟩

end FrictionalContact
