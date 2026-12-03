/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.LoadBound
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Reduction
import Numlib.Analysis.InnerProductSpace.Coercive

/-!
# Uniform bounds for regularized frictional contact

Adding a positive multiple of the identity to the mixed contact system gives
an energy estimate. For large regularization parameters it controls the entire
state. For small parameters the restricted force-kernel condition and stiffness
coercivity control displacement and force, and the two directions of slip are
orthogonal.
-/

open RealInnerProductSpace

namespace FrictionalContact

variable {ι U : Type*} [Fintype ι] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
local notation "X" => EuclideanSpace ℝ ι

/-- The contact state combines free displacement and tangential force with
three nonnegative blocks: normal force and the two slip directions. -/
abbrev ContactState (U ι : Type*) [Fintype ι] :=
  WithLp 2 (WithLp 2 (U × EuclideanSpace ℝ ι) × ReducedState ι)

/-- Pack the five contact blocks in Euclidean product norm. -/
def contactState (u : U) (pt pn lPlus lMinus : X) : ContactState U ι :=
  WithLp.toLp 2 (WithLp.toLp 2 (u, pt), pack pn lPlus lMinus)

/-- The norm of a contact state is the Euclidean norm of its five blocks. -/
theorem norm_contactState_sq (u : U) (pt pn lPlus lMinus : X) :
    ‖contactState u pt pn lPlus lMinus‖ ^ 2 =
      ‖u‖ ^ 2 + ‖pt‖ ^ 2 + ‖pn‖ ^ 2 + ‖lPlus‖ ^ 2 + ‖lMinus‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, contactState, WithLp.prod_inner_apply]
  change (inner ℝ (WithLp.toLp 2 (u, pt) : WithLp 2 (U × X)) (WithLp.toLp 2 (u, pt)) +
    inner ℝ (pack pn lPlus lMinus) (pack pn lPlus lMinus)) = _
  rw [WithLp.prod_inner_apply, inner_pack]
  simp only [normalBlock_pack, slackBlock_pack, slipBlock_pack,
    real_inner_self_eq_norm_sq]
  ring

variable [FiniteDimensional ℝ U]

/-- The identity-regularized mixed contact system. The same parameter
regularizes both free variables and each constrained slack. -/
def IsRegularizedSolution (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X) (uRef : U)
    (μ τ : ℝ) (u : U) (pt pn lPlus lMinus : X) : Prop :=
  M u + τ • u + T.adjoint pt + N.adjoint pn = f ∧
    τ • pt - T (u - uRef) = -lPlus + lMinus ∧
    normalContact pn (g - N u + τ • pn) ∧
    normalContact lPlus (μ • pn - pt + τ • lPlus) ∧
    normalContact lMinus (μ • pn + pt + τ • lMinus)

/-- Zero regularization gives the original frictional contact system. -/
theorem isRegularizedSolution_zero_iff (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X)
    (f : U) (g : X) (uRef : U) (μ : ℝ) (u : U) (pt pn lPlus lMinus : X) :
    IsRegularizedSolution M N T f g uRef μ 0 u pt pn lPlus lMinus ↔
      IsSolution M N T f g uRef μ u pn pt lPlus lMinus := by
  simp only [IsRegularizedSolution, IsSolution, coulombContact, zero_smul, add_zero, zero_sub]
  have hSlip : -T (u - uRef) = -lPlus + lMinus ↔ T (u - uRef) = lPlus - lMinus := by
    have heq : -lPlus + lMinus = -(lPlus - lMinus) := by abel
    rw [heq, neg_inj]
  rw [hSlip, add_right_comm (M u) (T.adjoint pt) (N.adjoint pn)]
  tauto

private theorem contact_inner_eq_zero {p q : X} (h : normalContact p q) :
    inner ℝ q p = 0 :=
  (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg
    (fun i => (h i).2.1) (fun i => (h i).1)).2
      (fun i => (mul_comm _ _).trans (h i).2.2)

private theorem contact_inner_nonneg {p q : X}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : 0 ≤ inner ℝ p q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hp i)

/-- The energy identity of the regularized system, obtained by pairing the
free equations with their variables and adding the three slack pairings. -/
theorem energy_of_regularizedSolution
    {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X} {f : U} {g : X} {uRef u : U}
    {μ τ : ℝ} {pt pn lPlus lMinus : X}
    (h : IsRegularizedSolution M N T f g uRef μ τ u pt pn lPlus lMinus) :
    inner ℝ (M u) u + τ * ‖contactState u pt pn lPlus lMinus‖ ^ 2 +
        μ * inner ℝ pn (lPlus + lMinus) =
      inner ℝ f u - inner ℝ g pn - inner ℝ (T uRef) pt := by
  unfold IsRegularizedSolution at h
  obtain ⟨he, ht, hn, hp, hm⟩ := h
  have he' := congrArg (fun z : U => inner ℝ z u) he
  have ht' := congrArg (fun z : X => inner ℝ z pt) ht
  have hn' := contact_inner_eq_zero hn
  have hp' := contact_inner_eq_zero hp
  have hm' := contact_inner_eq_zero hm
  simp only [inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, map_sub]
    at he' ht' hn' hp' hm'
  rw [real_inner_comm (T u) pt, real_inner_comm (N u) pn] at he'
  rw [real_inner_comm pt lPlus, real_inner_comm pt lMinus] at ht'
  rw [norm_contactState_sq, inner_add_right]
  nlinarith only [he', ht', hn', hp', hm']

private theorem slip_orthogonal
    {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X} {f : U} {g : X} {uRef u : U}
    {μ τ : ℝ} {pt pn lPlus lMinus : X} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (h : IsRegularizedSolution M N T f g uRef μ τ u pt pn lPlus lMinus) :
    inner ℝ lPlus lMinus = 0 := by
  unfold IsRegularizedSolution at h
  obtain ⟨_, _, hn, hp, hm⟩ := h
  apply (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg
    (fun i => (hp i).1) (fun i => (hm i).1)).2
  intro i
  by_contra hne
  have hz := mul_ne_zero_iff.mp hne
  have hpos := lt_of_le_of_ne (hp i).1 hz.1.symm
  have hneg := lt_of_le_of_ne (hm i).1 hz.2.symm
  have hs := (mul_eq_zero.mp (hp i).2.2).resolve_left hz.1
  have hs' := (mul_eq_zero.mp (hm i).2.2).resolve_left hz.2
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hs hs'
  linarith only [hs, hs', mul_nonneg hμ (hn i).1, mul_pos hτ hpos, mul_pos hτ hneg]

private theorem norm_adjoint_load_le {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X}
    {f u : U} {pt pn : X} {τ : ℝ} (hτ : 0 ≤ τ)
    (he : M u + τ • u + T.adjoint pt + N.adjoint pn = f) :
    ‖T.adjoint pt + N.adjoint pn‖ ≤ ‖f‖ + (‖M.toContinuousLinearMap‖ + τ) * ‖u‖ := by
  have hsum : T.adjoint pt + N.adjoint pn = f - (M u + τ • u) := by
    rw [← he]
    abel
  have hM := M.toContinuousLinearMap.le_opNorm u
  change ‖M u‖ ≤ _ at hM
  calc
    ‖T.adjoint pt + N.adjoint pn‖ = ‖f - (M u + τ • u)‖ := by rw [hsum]
    _ ≤ ‖f‖ + (‖M u‖ + ‖τ • u‖) :=
      (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_add_le _ _))
    _ ≤ ‖f‖ + (‖M.toContinuousLinearMap‖ + τ) * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, add_mul]
      gcongr

private theorem norm_slip_le {T : U →ₗ[ℝ] X} {uRef u : U} {pt lPlus lMinus : X} {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ht : τ • pt - T (u - uRef) = -lPlus + lMinus) :
    ‖lPlus - lMinus‖ ≤ ‖T.toContinuousLinearMap‖ * (‖u‖ + ‖uRef‖) + ‖pt‖ := by
  have hdiff : lPlus - lMinus = T (u - uRef) - τ • pt := by
    calc
      lPlus - lMinus = -(-lPlus + lMinus) := by abel
      _ = T (u - uRef) - τ • pt := by rw [← ht, neg_sub]
  have hT := T.toContinuousLinearMap.le_opNorm (u - uRef)
  change ‖T (u - uRef)‖ ≤ _ at hT
  calc
    ‖lPlus - lMinus‖ = ‖T (u - uRef) - τ • pt‖ := by rw [hdiff]
    _ ≤ ‖T (u - uRef)‖ + ‖τ • pt‖ := norm_sub_le _ _
    _ ≤ ‖T.toContinuousLinearMap‖ * (‖u‖ + ‖uRef‖) + ‖pt‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      exact add_le_add (hT.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)))
        (mul_le_of_le_one_left (norm_nonneg _) hτ₁)

private theorem le_max_bound_of_sq_le {x a b c : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (h : c * x ^ 2 ≤ a + b * x) : x ≤ max 1 ((a + b) / c) := by
  by_contra! hlt
  have h₁ := (le_max_left (1 : ℝ) ((a + b) / c)).trans_lt hlt
  have h₂ := (div_lt_iff₀ hc).mp ((le_max_right (1 : ℝ) ((a + b) / c)).trans_lt hlt)
  have h₃ := mul_le_mul_of_nonneg_left h₁.le ha
  have h₄ := mul_lt_mul_of_pos_left h₂ (zero_lt_one.trans h₁)
  nlinarith only [h, h₃, h₄]

set_option maxHeartbeats 500000 in
-- The component norm estimates require several nonlinear arithmetic certificates.
/-- Positive identity regularizations have a common solution bound when the
stiffness is coercive and the force map has trivial restricted kernel. -/
theorem exists_uniform_bound_regularizedSolution
    {M : U →ₗ[ℝ] U} {N T : U →ₗ[ℝ] X} {f : U} {g : X} {uRef : U} {μ : ℝ}
    (hM : M.IsCoercive) (hRank : hasTrivialNonnegativeForceKernel N T) (hμ : 0 ≤ μ) :
    ∃ η > (0 : ℝ), ∀ τ > (0 : ℝ), ∀ (u : U) (pt pn lPlus lMinus : X),
      IsRegularizedSolution M N T f g uRef μ τ u pt pn lPlus lMinus →
        ‖contactState u pt pn lPlus lMinus‖ ≤ η := by
  obtain ⟨c, hc, hcoercive⟩ := hM
  obtain ⟨δ, hδ, hload⟩ := (hasTrivialNonnegativeForceKernel_iff_norm_bound N T).1 hRank
  let F := ‖f‖
  let G := ‖g‖
  let H := ‖T uRef‖
  let D := ‖M.toContinuousLinearMap‖ + 1
  let A := (G + H) * δ * F
  let B := F + (G + H) * δ * D
  let Ubound := max 1 ((A + B) / c)
  let Pbound := δ * (F + D * Ubound)
  let Lbound := ‖T.toContinuousLinearMap‖ * (Ubound + ‖uRef‖) + Pbound
  have hU0 : 0 ≤ Ubound := zero_le_one.trans (le_max_left _ _)
  have hP0 : 0 ≤ Pbound := by dsimp [Pbound, F, D]; positivity
  have hL0 : 0 ≤ Lbound := by dsimp [Lbound]; positivity
  refine ⟨1 + max (F + G + H) (Ubound + Pbound + Pbound + Lbound + Lbound), ?_, ?_⟩
  · have : 0 ≤ F + G + H := by dsimp [F, G, H]; positivity
    linarith only [this, le_max_left (F + G + H)
      (Ubound + Pbound + Pbound + Lbound + Lbound)]
  intro τ hτ u pt pn lPlus lMinus h
  let r := ‖contactState u pt pn lPlus lMinus‖
  have hr : 0 ≤ r := norm_nonneg _
  have hrsq : r ^ 2 = ‖u‖ ^ 2 + ‖pt‖ ^ 2 + ‖pn‖ ^ 2 + ‖lPlus‖ ^ 2 + ‖lMinus‖ ^ 2 :=
    norm_contactState_sq _ _ _ _ _
  have hn : ∀ i, 0 ≤ pn i := fun i => (h.2.2.1 i).1
  have hp : ∀ i, 0 ≤ lPlus i := fun i => (h.2.2.2.1 i).1
  have hm : ∀ i, 0 ≤ lMinus i := fun i => (h.2.2.2.2 i).1
  have hfr := mul_nonneg hμ (contact_inner_nonneg (q := lPlus + lMinus) hn
    (fun i => by simpa only [PiLp.add_apply] using add_nonneg (hp i) (hm i)))
  have hMu : c * ‖u‖ ^ 2 ≤ inner ℝ (M u) u := hcoercive u
  have hEn : c * ‖u‖ ^ 2 + τ * r ^ 2 ≤ F * ‖u‖ + G * ‖pn‖ + H * ‖pt‖ := by
    have henergy := energy_of_regularizedSolution h
    change inner ℝ (M u) u + τ * r ^ 2 + μ * inner ℝ pn (lPlus + lMinus) = _ at henergy
    have hf := real_inner_le_norm f u
    have hg := real_inner_le_norm (-g) pn
    have hh := real_inner_le_norm (-(T uRef)) pt
    simp only [inner_neg_left, norm_neg] at hg hh
    change inner ℝ f u ≤ F * ‖u‖ at hf
    change -inner ℝ g pn ≤ G * ‖pn‖ at hg
    change -inner ℝ (T uRef) pt ≤ H * ‖pt‖ at hh
    linarith only [henergy, hMu, hfr, hf, hg, hh]
  rcases le_or_gt τ 1 with hτ₁ | hτ₁
  · let P := ‖(WithLp.toLp 2 (pt, pn) : WithLp 2 (X × X))‖
    have hPt : ‖pt‖ ≤ P := WithLp.norm_fst_le (p := 2) X (WithLp.toLp 2 (pt, pn))
    have hPn : ‖pn‖ ≤ P := WithLp.norm_snd_le (p := 2) X (WithLp.toLp 2 (pt, pn))
    have hP : P ≤ δ * (F + D * ‖u‖) := by
      refine (hload pt pn hn).trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
      refine (norm_adjoint_load_le hτ.le h.1).trans ?_
      dsimp [F, D]
      gcongr
    have huquad : c * ‖u‖ ^ 2 ≤ A + B * ‖u‖ := calc
      c * ‖u‖ ^ 2 ≤ c * ‖u‖ ^ 2 + τ * r ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg _))
      _ ≤ F * ‖u‖ + G * ‖pn‖ + H * ‖pt‖ := hEn
      _ ≤ F * ‖u‖ + G * (δ * (F + D * ‖u‖)) + H * (δ * (F + D * ‖u‖)) := by
        dsimp [F, G, H, D]
        gcongr
        · exact hPn.trans hP
        · exact hPt.trans hP
      _ = A + B * ‖u‖ := by dsimp [A, B]; ring
    have hu : ‖u‖ ≤ Ubound :=
      le_max_bound_of_sq_le (by dsimp [A, F, G, H]; positivity) hc huquad
    have hP' : P ≤ Pbound := by
      refine hP.trans ?_
      dsimp [Pbound, D]
      gcongr
    have hSlip : ‖lPlus - lMinus‖ ≤ Lbound := by
      refine (norm_slip_le hτ.le hτ₁ h.2.1).trans ?_
      dsimp [Lbound]
      gcongr
      exact hPt.trans hP'
    have hLsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real (slip_orthogonal hμ hτ h)
    simp only [← pow_two] at hLsq
    have hLp : ‖lPlus‖ ≤ Lbound := by
      apply (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hSlip
      rw [hLsq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hLm : ‖lMinus‖ ≤ Lbound := by
      apply (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hSlip
      rw [hLsq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hsum : r ≤ ‖u‖ + ‖pt‖ + ‖pn‖ + ‖lPlus‖ + ‖lMinus‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hrsq]
      nlinarith only [norm_nonneg u, norm_nonneg pt, norm_nonneg pn, norm_nonneg lPlus,
        norm_nonneg lMinus]
    have hsmall : r ≤ Ubound + Pbound + Pbound + Lbound + Lbound := by
      refine hsum.trans ?_
      gcongr
      · exact hPt.trans hP'
      · exact hPn.trans hP'
    exact (hsmall.trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)
  · have hu : ‖u‖ ≤ r := le_of_sq_le_sq (by
      rw [hrsq]
      linarith only [sq_nonneg ‖pt‖, sq_nonneg ‖pn‖, sq_nonneg ‖lPlus‖, sq_nonneg ‖lMinus‖]) hr
    have hpt : ‖pt‖ ≤ r := le_of_sq_le_sq (by
      rw [hrsq]
      linarith only [sq_nonneg ‖u‖, sq_nonneg ‖pn‖, sq_nonneg ‖lPlus‖, sq_nonneg ‖lMinus‖]) hr
    have hpn : ‖pn‖ ≤ r := le_of_sq_le_sq (by
      rw [hrsq]
      linarith only [sq_nonneg ‖u‖, sq_nonneg ‖pt‖, sq_nonneg ‖lPlus‖, sq_nonneg ‖lMinus‖]) hr
    have hrhs : F * ‖u‖ + G * ‖pn‖ + H * ‖pt‖ ≤ (F + G + H) * r := by
      rw [add_mul, add_mul]
      dsimp [F, G, H]
      gcongr
    have hlhs : r ^ 2 ≤ c * ‖u‖ ^ 2 + τ * r ^ 2 :=
      (le_mul_of_one_le_left (sq_nonneg _) hτ₁.le).trans
        (le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)))
    have hlarge : r ≤ F + G + H := by
      rcases hr.eq_or_lt with h0 | hpos
      · rw [← h0]
        dsimp [F, G, H]
        positivity
      · exact (mul_le_mul_iff_right₀ hpos).mp (by
          simpa only [← pow_two, mul_comm (F + G + H) r] using hlhs.trans (hEn.trans hrhs))
    exact (hlarge.trans (le_max_left _ _)).trans (le_add_of_nonneg_left zero_le_one)

end FrictionalContact
