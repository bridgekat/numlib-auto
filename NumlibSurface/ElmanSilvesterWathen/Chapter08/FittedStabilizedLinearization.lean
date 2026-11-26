/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.HermitianPart
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03

/-!
# Accretive stabilized flow linearizations on fitted rectangular meshes

The Schur quadratic form of the stabilized linearization in (8.50) of
[elman2014finite] can be compared with its Stokes counterpart using
coercivity and continuity in the velocity stiffness norm.
-/

namespace ElmanSilvesterWathen.Chapter08

open Matrix Chapter03 Chapter04

noncomputable section

variable {n p : Type*} [Fintype n] [Fintype p]

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Algebra

variable [DecidableEq n] [DecidableEq p]

/-- The real quadratic form of the inverse of an accretive velocity
matrix is controlled in the inverse Stokes stiffness metric. -/
theorem accretiveVelocityInverse_comparison
    {A F : Matrix n n ℝ} (hA : A.PosDef)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hcoer : ∀ v, η * energy A v ≤ energy F v)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (b : n → ℝ) :
    (η / L ^ 2) * energy A⁻¹ b ≤ energy F⁻¹ b ∧
      energy F⁻¹ b ≤ η⁻¹ * energy A⁻¹ b := by
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos F).mpr
    intro u hu
    have hpos : 0 < energy A u := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
    simpa only [RCLike.re_to_real, star_trivial] using (mul_pos hη hpos).trans_le (hcoer u)
  let u := F⁻¹ *ᵥ b
  let v := A⁻¹ *ᵥ b
  have hu : F *ᵥ u = b := mulVec_nonsing_inv_mulVec hF b
  have hv : A *ᵥ v = b := mulVec_nonsing_inv_mulVec hA.isUnit b
  have hApos (x : n → ℝ) : 0 ≤ energy A x := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hFlo : η * energy A u ≤ energy F⁻¹ b := by
    simpa only [hu, dotProduct_comm u b, u] using hcoer u
  have hFpos : 0 ≤ energy F⁻¹ b := (mul_nonneg hη.le (hApos u)).trans hFlo
  have hvb : v ⬝ᵥ b = energy A v := by rw [hv]
  have hAb : energy A⁻¹ b = energy A v := by
    change b ⬝ᵥ v = _
    rw [dotProduct_comm, hvb]
  constructor
  · have hlo : energy A v ≤ L ^ 2 * energy A u := by
      rcases (hApos v).eq_or_lt with hz | hvpos
      · rw [← hz]
        exact mul_nonneg (sq_nonneg _) (hApos u)
      · apply le_of_mul_le_mul_right _ hvpos
        simpa only [hu, hvb, pow_two] using hcont u v
    apply le_trans _ hFlo
    rw [hAb, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hL)]
    calc
      η * energy A v ≤ η * (L ^ 2 * energy A u) :=
        mul_le_mul_of_nonneg_left hlo hη.le
      _ = (η * energy A u) * L ^ 2 := by ring
  · have hsq : energy F⁻¹ b ^ 2 ≤ energy A u * energy A v := by
      have h := hA.star_dotProduct_mulVec_mul_le u v
      simpa only [star_trivial, hv, dotProduct_comm u b, u, pow_two] using h
    rcases hFpos.eq_or_lt with hz | hpos
    · rw [← hz, hAb]
      exact mul_nonneg (inv_nonneg.mpr hη.le) (hApos v)
    · rw [inv_mul_eq_div, le_div_iff₀ hη, hAb]
      apply le_of_mul_le_mul_right _ hpos
      calc
        (energy F⁻¹ b * η) * energy F⁻¹ b = η * (energy F⁻¹ b ^ 2) := by ring
        _ ≤ η * (energy A u * energy A v) := mul_le_mul_of_nonneg_left hsq hη.le
        _ = (η * energy A u) * energy A v := by ring
        _ ≤ energy F⁻¹ b * energy A v := mul_le_mul_of_nonneg_right hFlo (hApos v)
        _ = energy A v * energy F⁻¹ b := mul_comm _ _


/-- With positive stabilization scale $τ$, the nonsymmetric pressure Schur
quadratic is bounded above and below by the stabilized Stokes quadratic.
Strictly positive Stokes pressure energy thus gives a nonsingular full
linearization in the same pressure coordinates. -/
theorem accretiveStabilizedSchur_comparison
    {A F : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix p n ℝ) {C : Matrix p p ℝ}
    (hC : C.PosSemidef) {η L τ : ℝ} (hη : 0 < η) (hL : 0 < L) (hτ : 0 < τ)
    (hcoer : ∀ v, η * energy A v ≤ energy F v)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (hS : ∀ q, q ≠ 0 → 0 < energy (stokesPressureSchur A B C) q) :
    IsUnit (fromBlocks F Bᵀ B (-(τ • C))) ∧
      ∀ q,
        min (η / L ^ 2) τ * energy (stokesPressureSchur A B C) q ≤
          energy (stokesPressureSchur F B (τ • C)) q ∧
        energy (stokesPressureSchur F B (τ • C)) q ≤
          max η⁻¹ τ * energy (stokesPressureSchur A B C) q := by
  have hFpos (v : n → ℝ) (hv : v ≠ 0) : 0 < energy F v :=
    (mul_pos hη (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)).trans_le (hcoer v)
  have hbounds (q : p → ℝ) :
      min (η / L ^ 2) τ * energy (stokesPressureSchur A B C) q ≤
        energy (stokesPressureSchur F B (τ • C)) q ∧
      energy (stokesPressureSchur F B (τ • C)) q ≤
        max η⁻¹ τ * energy (stokesPressureSchur A B C) q := by
    rw [stokesPressureSchur_form, stokesPressureSchur_form, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    let b := Bᵀ *ᵥ q
    obtain ⟨hlo, hhi⟩ := accretiveVelocityInverse_comparison hA hη hL hcoer hcont b
    have hb : 0 ≤ energy A⁻¹ b := by
      simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg b
    have hc : 0 ≤ energy C q := by
      simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg q
    rw [mul_add, mul_add]
    constructor
    · exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hb).trans hlo)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hc)
    · exact add_le_add (hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)
  refine ⟨?_, hbounds⟩
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective (fromBlocks F Bᵀ B (-(τ • C))).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  let u := x ∘ Sum.inl
  let q := x ∘ Sum.inr
  have he : x = Sum.elim u q := by
    funext i
    cases i <;> rfl
  change fromBlocks F Bᵀ B (-(τ • C)) *ᵥ x = 0 at hx
  rw [he] at hx
  have hτC : (τ • C).PosSemidef := hC.smul hτ.le
  obtain ⟨hu, hq⟩ := (proposition_8_1 F B hτC hFpos u q).mp hx
  have hq₀ : q = 0 := by
    by_contra hn
    have hmin : 0 < min (η / L ^ 2) τ := lt_min (div_pos hη (sq_pos_of_pos hL)) hτ
    have hs := (mul_pos hmin (hS q hn)).trans_le (hbounds q).1
    change 0 < q ⬝ᵥ ((B * F⁻¹ * Bᵀ + τ • C) *ᵥ q) at hs
    simp only [hq, dotProduct_zero, lt_self_iff_false] at hs
  rw [he, hu, hq₀]
  funext i
  cases i <;> rfl

end Algebra

section Physical

open MeasureTheory Module TopologicalSpace

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)}

set_option maxHeartbeats 1800000 in
-- The Gram form represents continuous trilinear applications in two coordinate vectors.
/-- The physical Oseen and Newton wind terms perturb the stiffness
coercivity and continuity by at most the viscosity-relative bound. -/
theorem viscosity_relativeConvection (φ : Basis n ℝ X)
    (z w : StokesVelocity Ω) {ν α δ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hphys : ∀ u : X, α * ‖(u : StokesVelocity Ω)‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hsmall : ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ) :
    let A := mixedStokesStiffness Ω φ
    let F := ν • A + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)
    (∀ u, (ν - δ) * energy A u ≤ energy F u) ∧
    (∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ (ν + δ) ^ 2 * energy A u * energy A v) := by
  let C := navierStokesConvection Ω E
  intro A F
  have hA : A.PosDef := mixedStokesStiffness_posDef Ω φ fun u hu =>
    (mul_pos hα (pow_pos (norm_pos_iff.mpr
      (fun he => hu (Subtype.ext he))) 2)).trans_le (hphys u)
  have hA0 (u : n → ℝ) : 0 ≤ energy A u := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hC (a b c : StokesVelocity Ω) : |C a b c| ≤ ‖C‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
    calc
      _ ≤ ‖C a b‖ * ‖c‖ := (C a b).le_opNorm c
      _ ≤ (‖C a‖ * ‖b‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right ((C a).le_opNorm b) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (C.le_opNorm a) (norm_nonneg _)) (norm_nonneg _)
  have hgram (a : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ)
      (x y : n → ℝ) :
      y ⬝ᵥ ((SesqForm.gramMatrix a (fun i => (φ i : StokesVelocity Ω))) *ᵥ x) =
        a (φ.equivFun.symm x) (φ.equivFun.symm y) := by
    have he (q : n → ℝ) :
        (φ.equivFun.symm q : StokesVelocity Ω) = ∑ i, q i • (φ i : StokesVelocity Ω) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (φ.equivFun_symm_apply q)
    rw [he x, he y]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real a (fun i => (φ i : StokesVelocity Ω)) x y
  have hAeq (u : n → ℝ) : energy A u =
      stokesVelocityForm Ω (φ.equivFun.symm u) (φ.equivFun.symm u) :=
    hgram (stokesVelocityForm Ω) u u
  have hFeq : F = SesqForm.gramMatrix (navierStokesLinearizedVelocityForm Ω E ν z w)
      (fun i => (φ i : StokesVelocity Ω)) := by
    ext i j
    change ν * stokesVelocityForm Ω (φ j) (φ i) + (C z (φ j) (φ i) + C (φ j) w (φ i)) =
      (ν * stokesVelocityForm Ω (φ j) (φ i) + C z (φ j) (φ i)) + C (φ j) w (φ i)
    ring
  have hpert (u v : n → ℝ) :
      |v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u))| ≤
        δ * (√(energy A u) * √(energy A v)) := by
    let U := φ.equivFun.symm u
    let V := φ.equivFun.symm v
    have hUV : α * (‖(U : StokesVelocity Ω)‖ * ‖(V : StokesVelocity Ω)‖) ≤
        √(energy A u) * √(energy A v) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v)]
      calc
        _ = (α * ‖(U : StokesVelocity Ω)‖ ^ 2) * (α * ‖(V : StokesVelocity Ω)‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul ((hphys U).trans_eq (hAeq u).symm)
          ((hphys V).trans_eq (hAeq v).symm) (by positivity) (hA0 u)
    have hdiff : v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u)) = C z U V + C U w V := by
      rw [hFeq, hgram, show v ⬝ᵥ (A *ᵥ u) = stokesVelocityForm Ω U V from
        hgram (stokesVelocityForm Ω) u v, navierStokesLinearizedVelocityForm_apply]
      change (ν * stokesVelocityForm Ω U V + C z U V + C U w V) -
        ν * stokesVelocityForm Ω U V = _
      ring
    rw [hdiff]
    calc
      _ ≤ |C z U V| + |C U w V| := abs_add_le _ _
      _ ≤ ‖C‖ * ‖z‖ * ‖(U : StokesVelocity Ω)‖ * ‖(V : StokesVelocity Ω)‖ +
          ‖C‖ * ‖(U : StokesVelocity Ω)‖ * ‖w‖ * ‖(V : StokesVelocity Ω)‖ :=
        add_le_add (hC z U V) (hC U w V)
      _ = (‖C‖ * (‖z‖ + ‖w‖)) * (‖(U : StokesVelocity Ω)‖ * ‖(V : StokesVelocity Ω)‖) := by
        ring
      _ ≤ (δ * α) * (‖(U : StokesVelocity Ω)‖ * ‖(V : StokesVelocity Ω)‖) :=
        mul_le_mul_of_nonneg_right ((mul_comm α δ) ▸ hsmall) (by positivity)
      _ = δ * (α * (‖(U : StokesVelocity Ω)‖ * ‖(V : StokesVelocity Ω)‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUV hδ
  constructor
  · intro u
    have h := (abs_le.mp (hpert u u)).1
    rw [← pow_two, Real.sq_sqrt (hA0 u)] at h
    linarith
  · intro u v
    have hAabs : |v ⬝ᵥ (A *ᵥ u)| ≤ √(energy A u) * √(energy A v) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v), mul_comm]
      simpa only [star_trivial, pow_two] using hA.star_dotProduct_mulVec_mul_le v u
    have hFabs : |v ⬝ᵥ (F *ᵥ u)| ≤ (ν + δ) * (√(energy A u) * √(energy A v)) := by
      calc
        _ = |ν * (v ⬝ᵥ (A *ᵥ u)) + (v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u)))| := by
          congr 1
          ring
        _ ≤ ν * |v ⬝ᵥ (A *ᵥ u)| + |v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u))| := by
          simpa only [abs_mul, abs_of_pos hν] using
            abs_add_le (ν * (v ⬝ᵥ (A *ᵥ u))) (v ⬝ᵥ (F *ᵥ u) - ν * (v ⬝ᵥ (A *ᵥ u)))
        _ ≤ ν * (√(energy A u) * √(energy A v)) + δ * (√(energy A u) * √(energy A v)) :=
          add_le_add (mul_le_mul_of_nonneg_left hAabs hν.le) (hpert u v)
        _ = _ := (add_mul _ _ _).symm
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hFabs
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hA0 u), Real.sq_sqrt (hA0 v)] at h
    simpa only [mul_assoc] using h

set_option maxHeartbeats 3800000 in
-- Compare the exact physical matrices in the same supplied bases.
/-- The real Schur comparison for the assembled stabilized linearization
with separate velocity coercivity and continuity constants. -/
theorem stabilizedLinearization_bounds_of_velocityBounds [DecidableEq n] [DecidableEq p]
    {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (z w : StokesVelocity Ω) {ν δ κ γ Cmax : ℝ} (hγ : 0 < γ)
    (hδ : 0 ≤ δ) (hδν : δ < ν) (hκ : 0 ≤ κ) :
    let K := stokesMatrixForms Ω φ ψ C
    K.velocity.PosDef → K.pressureMass.PosDef → K.stabilization.PosSemidef →
    (∀ q,
      γ * energy K.pressureMass q ≤
        energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q ∧
      energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q ≤
        Cmax * energy K.pressureMass q) →
    let F := ν • K.velocity + (vectorConvectionMatrix Ω E φ z +
      newtonDerivativeMatrix Ω E φ w)
    (∀ x, (ν - δ) * energy K.velocity x ≤ energy F x) →
    (∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ (ν + κ) ^ 2 *
      energy K.velocity x * energy K.velocity y) →
    let S := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
    IsUnit (stabilizedNewtonMatrix ν K.velocity (vectorConvectionMatrix Ω E φ z)
      (newtonDerivativeMatrix Ω E φ w) K.divergence K.stabilization) ∧
      ∀ q, (((ν - δ) / (ν + κ) ^ 2) * γ) * energy K.pressureMass q ≤ energy S q ∧
        energy S q ≤ (Cmax / (ν - δ)) * energy K.pressureMass q := by
  intro K hA hQ hC hbnd F hFlo hFhi S
  have hν := hδ.trans_lt hδν
  have hS0 (q : p → ℝ) (hq : q ≠ 0) :
      0 < energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q := by
    have hqp : 0 < energy K.pressureMass q := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos hγ hqp).trans_le (hbnd q).1
  obtain ⟨hunit, hcomp⟩ := accretiveStabilizedSchur_comparison hA K.divergence hC
    (sub_pos.mpr hδν) (add_pos_of_pos_of_nonneg hν hκ) (inv_pos.mpr hν)
    hFlo hFhi hS0
  have hmin : min ((ν - δ) / (ν + κ) ^ 2) ν⁻¹ = (ν - δ) / (ν + κ) ^ 2 := by
    apply min_eq_left
    rw [← one_div ν]
    apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hν hκ)) hν).2
    rw [one_mul]
    calc
      (ν - δ) * ν ≤ ν ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hδ) hν.le
      _ ≤ (ν + κ) ^ 2 := (sq_le_sq₀ hν.le (by positivity)).mpr (le_add_of_nonneg_right hκ)
  have hmax : max (ν - δ)⁻¹ ν⁻¹ = (ν - δ)⁻¹ :=
    max_eq_left ((inv_le_inv₀ hν (sub_pos.mpr hδν)).2 (sub_le_self _ hδ))
  refine ⟨hunit, fun q => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    have hm : 0 ≤ (ν - δ) / (ν + κ) ^ 2 :=
      div_nonneg (sub_nonneg.mpr hδν.le) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hbnd q).1 hm).trans (hmin ▸ (hcomp q).1)
  · rw [div_eq_inv_mul, mul_assoc]
    exact (hmax ▸ (hcomp q).2).trans
      (mul_le_mul_of_nonneg_left (hbnd q).2 (inv_nonneg.mpr (sub_pos.mpr hδν).le))

set_option maxHeartbeats 3800000 in
-- Compare the exact physical matrices in the same supplied bases.
/-- Positive Stokes pressure mass bounds transfer to the stabilized Oseen
and Newton matrices under a viscosity-relative Sobolev wind bound. The
same physical bases and stabilization are used in both systems. -/
theorem stabilizedLinearization_bounds_of_stokesBounds [DecidableEq n] [DecidableEq p]
    {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ X) (ψ : Basis p ℝ Y) (C : Matrix p p ℝ)
    (z w : StokesVelocity Ω) {ν δ α γ Cmax : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 ≤ δ) (hδν : δ < ν)
    (hphys : ∀ u : X, α * ‖(u : StokesVelocity Ω)‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hwind : ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ) :
    let K := stokesMatrixForms Ω φ ψ C
    K.velocity.PosDef → K.pressureMass.PosDef → K.stabilization.PosSemidef →
    (∀ q,
      γ * energy K.pressureMass q ≤
        energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q ∧
      energy (Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization) q ≤
        Cmax * energy K.pressureMass q) →
    let F := ν • K.velocity + (vectorConvectionMatrix Ω E φ z +
      newtonDerivativeMatrix Ω E φ w)
    let S := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
    IsUnit (stabilizedNewtonMatrix ν K.velocity (vectorConvectionMatrix Ω E φ z)
      (newtonDerivativeMatrix Ω E φ w) K.divergence K.stabilization) ∧
      ∀ q, (((ν - δ) / (ν + δ) ^ 2) * γ) * energy K.pressureMass q ≤ energy S q ∧
        energy S q ≤ (Cmax / (ν - δ)) * energy K.pressureMass q := by
  intro K hA hQ hC hbnd
  obtain ⟨hFlo, hFhi⟩ := viscosity_relativeConvection Ω E φ z w
    (hδ.trans_lt hδν) hα hδ hphys hwind
  exact stabilizedLinearization_bounds_of_velocityBounds Ω E φ ψ C z w hγ hδ hδν hδ
    hA hQ hC hbnd hFlo hFhi

end Physical

section Fitted

open Chapter01 MeasureTheory Module TopologicalSpace

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

set_option maxHeartbeats 2200000 in
-- Specialize the geometric Stokes matrix family with two physical Sobolev winds.
/-- **Equation (8.50) and Proposition 8.1** of [elman2014finite] for the
fitted enclosed rectangular $Q_1$–$P_0$ pair. The stabilizer is the physical
four-cell jump at $β=1/4$, and the pressure has zero volume mean. The
velocity linearization uses a frozen wind and a second velocity in the
Newton derivative. For the domain coercivity constant $α$, assume
$\|c\|(\|z\|_{H^1}+\|w\|_{H^1})\le αδ$ with $0\le δ<ν$. The full
matrix is nonsingular and its pressure Schur quadratic bounds are
independent of mesh level and basis. -/
theorem stokesFittedQ1P0_linearization_schurBounds
    {I J : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, LinearOrder (J k)] [∀ k, Nonempty (I k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    (D : ∀ k, StokesRectangleMacroelementPartition (J := J k) (M k) (R k))
    (nodes : ∀ k, StokesRectangleMacroelementNodes (D k))
    (refs : ∀ k j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun a => a + 1) (D k) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) (E : NavierStokesL4Embedding Ω) :
    ∃ α > 0, ∃ γ > 0, ∀ k {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p],
      let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
      ∀ (φ : Basis v ℝ (stokesRectangleQ1VelocityTestSpace (M k) (R k) hI))
        (ψ : Basis p ℝ (stokesRectanglePZeroMeanZero (M k)))
        (z w : StokesVelocity Ω) {ν δ : ℝ}, 0 ≤ δ → δ < ν →
        ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * δ →
        let K := stokesFittedQ1P0Matrices (D k) hI φ ψ
        let N := vectorConvectionMatrix Ω E φ z
        let W := newtonDerivativeMatrix Ω E φ w
        let S := stokesPressureSchur (ν • K.velocity + (N + W)) K.divergence
          (ν⁻¹ • K.stabilization)
        IsUnit (stabilizedNewtonMatrix ν K.velocity N W K.divergence K.stabilization) ∧
          ∀ q,
            (((ν - δ) / (ν + δ) ^ 2) * γ ^ 2) * energy K.pressureMass q ≤
              energy S q ∧
            energy S q ≤ ((1 + ρ ^ 8) / (ν - δ)) * energy K.pressureMass q := by
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨γ, hγ, hspectral⟩ :=
    stokesFittedQ1P0SpectralEquivalence hLipschitz hb hc hreg M R D nodes refs hρ ha hh
  refine ⟨α, hα, γ, hγ, ?_⟩
  intro k v p _ _ _ _ hI φ ψ z w ν δ hδ hsmall hwind K N W S
  have hcover : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hphys (u : stokesRectangleQ1VelocityTestSpace (M k) (R k) hI) :=
    hcoer u (stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
      (M k) (R k) hI hcover u.property)
  obtain ⟨hA, hQ, hC, hstokes, _, _⟩ := hspectral k φ ψ
  exact stabilizedLinearization_bounds_of_stokesBounds Ω E φ ψ K.stabilization (Cmax := 1 + ρ ^ 8)
    z w hα (sq_pos_of_pos hγ) hδ hsmall hphys hwind hA hQ hC.1 hstokes

end Fitted

end

end ElmanSilvesterWathen.Chapter08
