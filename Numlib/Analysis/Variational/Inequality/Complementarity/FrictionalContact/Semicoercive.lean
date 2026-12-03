/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Existence

/-!
# Semicoercive planar frictional contact

Positive stiffness regularizations give solutions under the restricted
force-kernel condition. Bounded work on contact-feasible displacement and
force triples controls the perturbation of the external load. The
polyhedral affine VI range is closed, so the unperturbed load is solvable.
-/

open Set Metric ConvexAnalysis RealInnerProductSpace

namespace FrictionalContact

variable {ι U : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => WithLp 2 (U × X)
local notation "Z" => ReducedState ι
local notation "S" => ContactState U ι

private theorem contactState_add [AddCommGroup U] (u u' : U)
    (pt pn lPlus lMinus pt' pn' lPlus' lMinus' : X) :
    contactState (u + u') (pt + pt') (pn + pn') (lPlus + lPlus') (lMinus + lMinus') =
      contactState u pt pn lPlus lMinus + contactState u' pt' pn' lPlus' lMinus' := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change pack (pn + pn') (lPlus + lPlus') (lMinus + lMinus') =
      pack pn lPlus lMinus + pack pn' lPlus' lMinus'
    ext i
    rcases i with i | (i | i) <;> rfl

private theorem contactState_smul [SMul ℝ U] (a : ℝ) (u : U) (pt pn lPlus lMinus : X) :
    contactState (a • u) (a • pt) (a • pn) (a • lPlus) (a • lMinus) =
      a • contactState u pt pn lPlus lMinus := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change pack (a • pn) (a • lPlus) (a • lMinus) = a • pack pn lPlus lMinus
    ext i
    rcases i with i | (i | i) <;> rfl

private theorem contactState_blocks (x : S) :
    x = contactState x.fst.fst x.fst.snd (normalBlock x.snd) (slackBlock x.snd)
      (slipBlock x.snd) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change x.snd = pack (normalBlock x.snd) (slackBlock x.snd) (slipBlock x.snd)
    ext i
    rcases i with i | (i | i) <;> rfl

/-- The constant contact field contributed by the load, reference displacement,
and initial gap. -/
def mixedContactOffset [AddCommGroup U] [Module ℝ U] (T : U →ₗ[ℝ] X) (f : U)
    (g : X) (uRef : U) : S :=
  contactState (-f) (T uRef) g 0 0

/-- Feasible triples satisfy normal complementarity and the signed Coulomb
law. The tuple order is displacement, tangential force, and normal force. -/
def feasibleTriples [AddCommGroup U] [Module ℝ U] (N T : U →ₗ[ℝ] X) (g : X)
    (uRef : U) (μ : ℝ) : Set (U × X × X) :=
  {x | normalContact x.2.2 (g - N x.1) ∧ tangentialLaw μ x.2.2 x.2.1 (T (x.1 - uRef))}

variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The mixed contact cone is the intersection of the halfspaces given by the
nonnegative contact coordinates. -/
theorem polyhedral_mixedContactCone :
    Polyhedral ((mixedContactCone : PointedCone ℝ S) : Set S) := by
  let e (i : ι ⊕ (ι ⊕ ι)) : S →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 (fun _ : ι ⊕ (ι ⊕ ι) => ℝ) i).comp (WithLp.sndₗ 2 ℝ Y Z)
  have h : ((mixedContactCone : PointedCone ℝ S) : Set S) =
      ⋂ i, {x : S | (-e i) x ≤ 0} := by
    ext x
    change (True ∧ ∀ i, 0 ≤ x.snd i) ↔ _
    simp only [true_and, mem_iInter, mem_ofPred_eq, LinearMap.neg_apply, neg_nonpos]
    rfl
  rw [h]
  exact polyhedral_iInter fun i => polyhedral_halfSpace (-e i) 0

/-- The load work is external displacement work minus the work of the initial
gap and the reference tangential displacement. -/
noncomputable def loadWork (f : U) (g tangentRef : X) (x : U × X × X) : ℝ :=
  inner ℝ f x.1 - inner ℝ g x.2.2 - inner ℝ tangentRef x.2.1

variable [FiniteDimensional ℝ U]

/-- The linear part of the mixed contact field. -/
noncomputable def mixedContactLinearMap (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (μ : ℝ) :
    S →ₗ[ℝ] S where
  toFun x := contactState (M x.fst.fst + T.adjoint x.fst.snd + N.adjoint (normalBlock x.snd))
    (-T x.fst.fst + slackBlock x.snd - slipBlock x.snd)
    (-N x.fst.fst) (μ • normalBlock x.snd - x.fst.snd) (μ • normalBlock x.snd + x.fst.snd)
  map_add' x y := by
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, smul_add, ← contactState_add]
    congr 1 <;> abel
  map_smul' a x := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, RingHom.id_apply, ← contactState_smul,
      smul_add, smul_sub, smul_neg, smul_comm a μ]

/-- Decompose the mixed contact field as an affine shift and a linear map. -/
theorem mixedContactField_eq_offset_add (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X)
    (f : U) (g : X) (uRef : U) (μ : ℝ) (x : S) :
    mixedContactField M N T f g uRef μ x =
      mixedContactOffset T f g uRef + mixedContactLinearMap M N T μ x := by
  rw [mixedContactOffset]
  change contactState _ _ _ _ _ = contactState _ _ _ _ _ + contactState _ _ _ _ _
  rw [← contactState_add]
  simp only [map_sub, neg_sub, zero_add]
  congr 1 <;> abel

private theorem feasibleTriples_of_isSolution {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X}
    {f : U} {g : X} {uRef u : U} {μ : ℝ} {pt pn lPlus lMinus : X} (hμ : 0 ≤ μ)
    (h : IsSolution M N T f g uRef μ u pn pt lPlus lMinus) :
    (u, pt, pn) ∈ feasibleTriples N T g uRef μ := by
  refine ⟨h.2.1, (exists_coulombContact_iff_tangentialLaw ?_).mp ⟨lPlus, lMinus, h.2.2.1, h.2.2.2⟩⟩
  exact fun i => mul_nonneg hμ (h.2.1 i).1

private theorem stiffness_perturbation_bound {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X}
    {f : U} {g : X} {uRef u : U} {μ ε : ℝ} {pt pn lPlus lMinus : X} (hμ : 0 ≤ μ)
    (hM : ∀ x : U, 0 ≤ inner ℝ (M x) x)
    (h : IsSolution (M + ε • LinearMap.id) N T f g uRef μ u pn pt lPlus lMinus) :
    ε * ‖u‖ ^ 2 ≤ loadWork f g (T uRef) (u, pt, pn) := by
  have hp : pn ∈ Complementarity.nonnegOrthant ι := fun i => (h.2.1 i).1
  have hl : lPlus + lMinus ∈ PointedCone.dual (innerₗ X) (Complementarity.nonnegOrthant ι) := by
    change lPlus + lMinus ∈ (PointedCone.dual (innerₗ X) (Complementarity.nonnegOrthant ι) : Set X)
    rw [Complementarity.dual_nonnegOrthant]
    intro i
    rw [PiLp.add_apply]
    exact add_nonneg (h.2.2.2.1 i).1 (h.2.2.2.2 i).1
  have hfr : 0 ≤ μ * inner ℝ pn (lPlus + lMinus) := mul_nonneg hμ (hl hp)
  have henergy := energy_of_regularizedSolution ((isRegularizedSolution_zero_iff ..).2 h)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, zero_mul, add_zero] at henergy
  change ε * ‖u‖ ^ 2 ≤ inner ℝ f u - inner ℝ g pn - inner ℝ (T uRef) pt
  linarith only [henergy, hM u, hfr]

private theorem exists_isSolution_stiffness_perturbation (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X)
    (f : U) (g : X) (uRef : U) (μ ε : ℝ) (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hM : ∀ x : U, 0 ≤ inner ℝ (M x) x)
    (hRank : hasTrivialNonnegativeForceKernel N T) :
    ∃ (u : U) (pn pt lPlus lMinus : X),
      IsSolution (M + ε • LinearMap.id) N T f g uRef μ u pn pt lPlus lMinus := by
  refine exists_isSolution_of_coercive _ N T f g uRef μ ⟨ε, hε, ?_⟩ hRank hμ
  intro x
  change ε * ‖x‖ ^ 2 ≤ inner ℝ (M x + ε • x) x
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (hM x)

private theorem isSolution_shift_of_stiffness_perturbation {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X}
    {f : U} {g : X} {uRef u : U} {μ ε : ℝ} {pt pn lPlus lMinus : X}
    (h : IsSolution (M + ε • LinearMap.id) N T f g uRef μ u pn pt lPlus lMinus) :
    IsSolution M N T (f - ε • u) g uRef μ u pn pt lPlus lMinus := by
  refine ⟨?_, h.2⟩
  have hEq := h.1
  change M u + ε • u + N.adjoint pn + T.adjoint pt = f at hEq
  rw [eq_sub_iff_add_eq, ← hEq]
  abel

omit [FiniteDimensional ℝ U] in
private theorem dist_mixedContactOffset_shift (T : U →ₗ[ℝ] X) (f w : U) (g : X) (uRef : U) :
    dist (mixedContactOffset T f g uRef) (mixedContactOffset T (f - w) g uRef) = ‖w‖ := by
  rw [dist_eq_norm]
  have hSub : mixedContactOffset T f g uRef - mixedContactOffset T (f - w) g uRef =
      contactState (ι := ι) (-w) 0 0 0 0 := by
    rw [sub_eq_iff_eq_add, mixedContactOffset, mixedContactOffset, ← contactState_add]
    simp only [zero_add]
    congr 1
    abel
  rw [hSub]
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_contactState_sq]
    simp
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_contactState_sq]
    simp

omit [FiniteDimensional ℝ U] in
private theorem norm_smul_lt_of_stiffness_bound {u : U} {ε c r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hεr : ε * c < r ^ 2) (h : ε * ‖u‖ ^ 2 ≤ c) :
    ‖ε • u‖ < r := by
  by_contra! hle
  have hsq : r ^ 2 ≤ ‖ε • u‖ ^ 2 :=
    pow_le_pow_left₀ hr.le hle 2
  have hbound : ‖ε • u‖ ^ 2 ≤ ε * c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]
    calc
      (ε * ‖u‖) ^ 2 = ε * (ε * ‖u‖ ^ 2) := by ring
      _ ≤ ε * c := mul_le_mul_of_nonneg_left h hε.le
  exact (not_lt_of_ge (hsq.trans hbound)) hεr

/-- A nonnegative stiffness quadratic form and bounded load work on contact
feasible triples give a frictional contact solution under the restricted
force-kernel condition. -/
theorem exists_isSolution_of_nonneg_stiffness (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X)
    (f : U) (g : X) (uRef : U) (μ : ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ x : U, 0 ≤ inner ℝ (M x) x) (hRank : hasTrivialNonnegativeForceKernel N T)
    (hWork : BddAbove (loadWork f g (T uRef) '' feasibleTriples N T g uRef μ)) :
    ∃ (u : U) (pn pt lPlus lMinus : X), IsSolution M N T f g uRef μ u pn pt lPlus lMinus := by
  let K : PointedCone ℝ S := mixedContactCone
  let A := mixedContactLinearMap M N T μ
  let R := AffineVI.range (K : Set S) A
  let q := mixedContactOffset T f g uRef
  have hClosed : IsClosed R :=
    (AffineVI.piecewisePolyhedral_range polyhedral_mixedContactCone A).isClosed
  obtain ⟨B, hB⟩ := hWork
  have hq : q ∈ closure R := Metric.mem_closure_iff.mpr <| by
    intro r hr
    let ε : ℝ := r ^ 2 / (max B 0 + 1)
    have hden : 0 < max B 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
    have hε : 0 < ε := div_pos (sq_pos_of_pos hr) hden
    have hεB : ε * B < r ^ 2 := by
      calc
        ε * B ≤ ε * max B 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
        _ < ε * (max B 0 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
        _ = r ^ 2 := div_mul_cancel₀ _ hden.ne'
    obtain ⟨u, pn, pt, lPlus, lMinus, hx⟩ :=
      exists_isSolution_stiffness_perturbation M N T f g uRef μ ε hμ hε hM hRank
    refine ⟨mixedContactOffset T (f - ε • u) g uRef, ?_, ?_⟩
    · let x := contactState u pt pn lPlus lMinus
      have hSol := isSolution_shift_of_stiffness_perturbation hx
      have hReg := (isRegularizedSolution_zero_iff ..).mpr hSol
      have hComp := (isSolution_mixedContactField_iff ..).mpr hReg
      simp only [zero_smul, add_zero] at hComp
      refine ⟨x, (Complementarity.isVariationalInequalitySolution_iff
        (isCone_coe_pointedCone K) K.zero_mem).mpr ?_⟩
      simpa only [mixedContactField_eq_offset_add, A] using hComp
    · change dist (mixedContactOffset T f g uRef)
          (mixedContactOffset T (f - ε • u) g uRef) < r
      rw [dist_mixedContactOffset_shift]
      apply norm_smul_lt_of_stiffness_bound hε hr hεB
      refine (stiffness_perturbation_bound hμ hM hx).trans (hB ?_)
      exact ⟨(u, pt, pn), feasibleTriples_of_isSolution hμ hx, rfl⟩
  rw [hClosed.closure_eq] at hq
  obtain ⟨x, hx⟩ := hq
  have hComp := (Complementarity.isVariationalInequalitySolution_iff
    (isCone_coe_pointedCone K) K.zero_mem).mp hx
  have hField : (fun y => q + A y) = mixedContactField M N T f g uRef μ :=
    funext fun y => (mixedContactField_eq_offset_add M N T f g uRef μ y).symm
  rw [hField, contactState_blocks x] at hComp
  have hReg : Complementarity.IsSolution (K : Set S)
      (fun y => mixedContactField M N T f g uRef μ y + (0 : ℝ) • y)
      (contactState x.fst.fst x.fst.snd (normalBlock x.snd) (slackBlock x.snd) (slipBlock x.snd)) :=
    by simpa only [zero_smul, add_zero] using hComp
  exact ⟨_, _, _, _, _, (isRegularizedSolution_zero_iff ..).mp
    ((isSolution_mixedContactField_iff ..).mp hReg)⟩

end FrictionalContact
