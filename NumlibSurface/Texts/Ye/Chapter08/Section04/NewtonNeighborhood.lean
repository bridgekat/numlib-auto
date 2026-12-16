/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonStep
import NumlibSurface.Texts.Ye.Chapter08.Section04.GlobalScaledLipschitz

/-!
# Ye, Theorem 8.29: The homogeneous MCP central neighborhood

The full Newton step with residual forcing equal to the centering reduction
preserves strict positivity and the Euclidean central neighborhood
[ye1997interior]. The radius is the one in Theorem 8.29, evaluated at an
admissible modulus of the homogeneous field. The global subdivision modulus
supplies such a modulus from the scaled Lipschitz condition on the original
field.
-/

open Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))
local notation "N" => (Fintype.card (n ⊕ Unit) : ℝ)
local notation "e" => homogeneousMcpOnes
local notation "q" => (Real.sqrt 2 / 2)

/-- The neighborhood radius in Theorem 8.29 for a homogeneous modulus $v$. -/
noncomputable def homogeneousMcpNeighborhoodRadius (v : ℝ → ℝ) : ℝ :=
  1 / (3 + 4 * v q)

/-- The strictly positive pairs whose product vector is within the
stated fraction of its mean from the all-equal vector. -/
def homogeneousMcpNeighborhood (β : ℝ) : Set (W × W) :=
  {p ∈ positivePairs (n ⊕ Unit) |
    ‖coordProduct p.1 p.2 - homogeneousMcpMean p • e‖ ≤ β * homogeneousMcpMean p}

private theorem coordinate_sq_le_norm_sq (x : V) (i : n) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (PiLp.norm_apply_le x i)

private theorem norm_coordProduct_le (x y : V) :
    ‖coordProduct x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [EuclideanSpace.real_norm_sq_eq (coordProduct x y), mul_pow,
    EuclideanSpace.real_norm_sq_eq y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (x i * y i) ^ 2 ≤ ‖x‖ ^ 2 * (y i) ^ 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (coordinate_sq_le_norm_sq x i) (sq_nonneg _)

private theorem norm_le_sum_coordinate_abs (x : V) : ‖x‖ ≤ ∑ i, |x i| := by
  have h₀ : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) h₀).1
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |x i|) (fun i _ => abs_nonneg _)

private theorem norm_coordProduct_le_scaled_remainder {x y r : V} {c : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, |x i| ≤ c * y i) :
    ‖coordProduct x r‖ ≤ c * scaledLipschitzRemainderNorm y r := by
  refine (norm_le_sum_coordinate_abs (coordProduct x r)).trans ?_
  rw [scaledLipschitzRemainderNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change |x i * r i| ≤ c * |y i * r i|
  rw [abs_mul, abs_mul, abs_of_nonneg (hy i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hxy i) (abs_nonneg _)

/-- The mean complementarity product of a strictly positive pair is positive. -/
theorem homogeneousMcpMean_pos {p : W × W} (hp : p ∈ positivePairs (n ⊕ Unit)) :
    0 < homogeneousMcpMean p := by
  rw [homogeneousMcpMean, inner_eq_sum_coordProduct]
  have hx := mem_interior_nonnegOrthant_iff.mp hp.1
  have hs := mem_interior_nonnegOrthant_iff.mp hp.2
  exact div_pos (Finset.sum_pos (fun i _ => mul_pos (hx i) (hs i)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

private theorem homogeneousMcp_product_lower {p : W × W} {β : ℝ}
    (h : ‖coordProduct p.1 p.2 - homogeneousMcpMean p • e‖ ≤ β * homogeneousMcpMean p)
    (i : n ⊕ Unit) : (1 - β) * homogeneousMcpMean p ≤ p.1 i * p.2 i := by
  have h' := (PiLp.norm_apply_le (coordProduct p.1 p.2 - homogeneousMcpMean p • e) i).trans h
  change ‖p.1 i * p.2 i - homogeneousMcpMean p * (e : W) i‖ ≤
    β * homogeneousMcpMean p at h'
  rw [Real.norm_eq_abs, homogeneousMcpOnes_apply, mul_one] at h'
  linarith only [(abs_le.mp h').1]

/-- The centering target in the full-step Newton equation is at squared
distance at most $2\beta^2\mu^2$ from the current product vector. -/
theorem homogeneousMcp_shifted_target_norm_sq {p : W × W} {β : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ homogeneousMcpMean p)
    (hnear : ‖coordProduct p.1 p.2 - homogeneousMcpMean p • e‖ ≤
      β * homogeneousMcpMean p) :
    ‖((1 - β / Real.sqrt N) * homogeneousMcpMean p) • e - coordProduct p.1 p.2‖ ^ 2 ≤
      2 * β ^ 2 * homogeneousMcpMean p ^ 2 := by
  let μ := homogeneousMcpMean p
  let η := β / Real.sqrt N
  let z := coordProduct p.1 p.2 - μ • e
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hRoot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have he : ⟪(e : W), e⟫ = N := by
    rw [inner_eq_sum_coordProduct]
    simp
  have hz : ⟪z, (e : W)⟫ = 0 := by
    dsimp only [z]
    rw [inner_sub_left, real_inner_smul_left, he, mul_comm μ, homogeneousMcp_card_mul_mean]
    rw [inner_eq_sum_coordProduct, inner_eq_sum_coordProduct]
    simp [coordProduct]
  have ht : ((1 - η) * μ) • e - coordProduct p.1 p.2 = -(z + (η * μ) • e) := by
    dsimp only [z]
    rw [sub_mul, one_mul, sub_smul]
    abel
  change ‖((1 - η) * μ) • e - coordProduct p.1 p.2‖ ^ 2 ≤ 2 * β ^ 2 * μ ^ 2
  rw [ht, norm_neg, norm_add_sq_real, real_inner_smul_right, hz, mul_zero, mul_zero, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (e : W), he]
  have hnear' : ‖z‖ ^ 2 ≤ (β * μ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ hμ)).2 hnear
  have hs : (η * μ) ^ 2 * N = β ^ 2 * μ ^ 2 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hN.le, div_mul_cancel₀ _ hN.ne', mul_pow]
  rw [hs]
  rw [mul_pow] at hnear'
  linarith only [hnear']


private theorem mcp_half_sqrt_two_sq : q ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem mcp_half_sqrt_two_nonneg : 0 ≤ q := by positivity

private theorem mcp_half_sqrt_two_lt_one : q < 1 := by
  by_contra! h
  have hsq := (sq_le_sq₀ zero_le_one mcp_half_sqrt_two_nonneg).2 h
  rw [mcp_half_sqrt_two_sq] at hsq
  norm_num at hsq

/-- The source's scaling bounds the relative primal direction, the norm of
the second-order coordinate products, and the primal–slack pairing. -/
theorem homogeneousMcpNewton_scaled_direction_bounds {p d : W × W} {β : ℝ}
    (hp : p ∈ homogeneousMcpNeighborhood β) (hβ : 0 ≤ β) (hβ₃ : β ≤ 1 / 3)
    (hlin : coordProduct p.1 d.2 + coordProduct p.2 d.1 =
      ((1 - β / Real.sqrt N) * homogeneousMcpMean p) • e - coordProduct p.1 p.2)
    (hcross : 0 ≤ ⟪d.1, d.2⟫) :
    (∀ i, |d.1 i| ≤ q * p.1 i) ∧
      ‖coordProduct d.1 d.2‖ ≤ β ^ 2 * homogeneousMcpMean p / (1 - β) ∧
      ⟪d.1, d.2⟫ ≤ β ^ 2 * homogeneousMcpMean p / (1 - β) := by
  let μ := homogeneousMcpMean p
  let m := (1 - β) * μ
  let K := β ^ 2 * μ / (1 - β)
  let r := ((1 - β / Real.sqrt N) * μ) • e - coordProduct p.1 p.2
  have hx := mem_interior_nonnegOrthant_iff.mp hp.1.1
  have hs := mem_interior_nonnegOrthant_iff.mp hp.1.2
  have hμ : 0 < μ := homogeneousMcpMean_pos hp.1
  have hβ₁ : 0 < 1 - β := by linarith only [hβ₃]
  have hm : 0 < m := mul_pos hβ₁ hμ
  let w (i : n ⊕ Unit) := Real.sqrt (p.1 i * p.2 i)
  let a : W := WithLp.toLp 2 (fun i => p.2 i * d.1 i / w i)
  let b : W := WithLp.toLp 2 (fun i => p.1 i * d.2 i / w i)
  have hw (i : n ⊕ Unit) : 0 < w i := Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))
  have hw_sq (i : n ⊕ Unit) : (w i) ^ 2 = p.1 i * p.2 i :=
    Real.sq_sqrt (mul_nonneg (hx i).le (hs i).le)
  have hcoord (i : n ⊕ Unit) : a i * b i = d.1 i * d.2 i := by
    change (p.2 i * d.1 i / w i) * (p.1 i * d.2 i / w i) = _
    rw [div_mul_div_comm, ← pow_two, hw_sq]
    field_simp [(hx i).ne', (hs i).ne']
  have hscale (i : n ⊕ Unit) : a i * p.1 i = w i * d.1 i := by
    change (p.2 i * d.1 i / w i) * p.1 i = _
    field_simp [(hw i).ne']
    linear_combination -(d.1 i) * hw_sq i
  have hr (i : n ⊕ Unit) : (a + b) i * w i = r i := by
    change (p.2 i * d.1 i / w i + p.1 i * d.2 i / w i) * w i = r i
    rw [add_mul, div_mul_cancel₀ _ (hw i).ne', div_mul_cancel₀ _ (hw i).ne', add_comm]
    exact congrArg (fun z : W => z i) hlin
  have hlow (i : n ⊕ Unit) : m ≤ (w i) ^ 2 := by
    rw [hw_sq]
    exact homogeneousMcp_product_lower hp.2 i
  have hW : m * ‖a + b‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (a + b), EuclideanSpace.real_norm_sq_eq r, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hr i, mul_pow, mul_comm ((a + b) i ^ 2)]
    exact mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg _)
  have hinner : ⟪a, b⟫ = ⟪d.1, d.2⟫ := by
    rw [inner_eq_sum_coordProduct, inner_eq_sum_coordProduct]
    simp only [hcoord]
  have hW' : ‖a + b‖ ^ 2 ≤ 2 * K := by
    apply (mul_le_mul_iff_right₀ hm).1
    calc
      _ ≤ ‖r‖ ^ 2 := hW
      _ ≤ 2 * β ^ 2 * μ ^ 2 := homogeneousMcp_shifted_target_norm_sq hβ hμ.le hp.2
      _ = _ := by
        dsimp only [m, K]
        field_simp [hβ₁.ne']
  have hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 2 * K := by
    rw [norm_add_sq_real, hinner] at hW'
    linarith only [hW', hcross]
  have hnorm : ‖a‖ * ‖b‖ ≤ K := by nlinarith only [hsum, sq_nonneg (‖a‖ - ‖b‖)]
  have hprodvec : coordProduct a b = coordProduct d.1 d.2 := by
    ext i
    exact hcoord i
  have hβSq : (2 * β) ^ 2 ≤ (1 - β) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (by norm_num) hβ) hβ₁.le).2 (by linarith only [hβ₃])
  have hK : 2 * K ≤ m / 2 := by
    apply (mul_le_mul_iff_left₀ hβ₁).1
    calc
      _ = 2 * (β ^ 2 * μ) := by
        dsimp only [K]
        rw [mul_assoc, div_mul_cancel₀ _ hβ₁.ne']
      _ ≤ _ := by
        dsimp only [m]
        nlinarith only [mul_le_mul_of_nonneg_right hβSq hμ.le]
  refine ⟨fun i => ?_, hprodvec ▸ (norm_coordProduct_le a b).trans hnorm,
    hinner ▸ (real_inner_le_norm a b).trans hnorm⟩
  have hAi : (a i) ^ 2 ≤ 2 * K :=
    (coordinate_sq_le_norm_sq a i).trans ((le_add_of_nonneg_right (sq_nonneg ‖b‖)).trans hsum)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg mcp_half_sqrt_two_nonneg (hx i).le)).1
  rw [sq_abs, mul_pow, mcp_half_sqrt_two_sq]
  apply (mul_le_mul_iff_right₀ hm).1
  calc
    _ ≤ (w i) ^ 2 * (d.1 i) ^ 2 := mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg _)
    _ = (a i) ^ 2 * (p.1 i) ^ 2 := by rw [← mul_pow, ← hscale i, mul_pow]
    _ ≤ (m / 2) * (p.1 i) ^ 2 :=
      mul_le_mul_of_nonneg_right (hAi.trans hK) (sq_nonneg _)
    _ = _ := by ring


private theorem differentiableAt_original_of_homogeneous {f : V → V} {y : V}
    (hf : DifferentiableAt ℝ (homogeneousMcpField f) (homogeneousMcpBlocks.symm (y, 1))) :
    DifferentiableAt ℝ f y := by
  let embed (x : V) : W := homogeneousMcpBlocks.symm (x, 1)
  have hemb : DifferentiableAt ℝ embed y :=
    homogeneousMcpBlocks.symm.toContinuousLinearMap.differentiableAt.comp y
      (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
  have hfemb : DifferentiableAt ℝ (homogeneousMcpField f ∘ embed) y := hf.comp y hemb
  have hcomp : DifferentiableAt ℝ
      (homogeneousMcpFirstBlock ∘ (homogeneousMcpField f ∘ embed)) y :=
    homogeneousMcpFirstBlock.differentiableAt.comp y hfemb
  change DifferentiableAt ℝ (fun x =>
    homogeneousMcpFirstBlock (homogeneousMcpField f (embed x))) y at hcomp
  have he : (fun x => homogeneousMcpFirstBlock (homogeneousMcpField f (embed x))) = f := by
    funext x
    have hy : homogeneousMcpNormalize (embed x) = x := by
      change ((homogeneousMcpBlocks (embed x)).2)⁻¹ • (homogeneousMcpBlocks (embed x)).1 = x
      simp [embed]
    have h := congrArg Prod.fst (homogeneousMcpBlocks_field f (embed x))
    change homogeneousMcpFirstBlock (homogeneousMcpField f (embed x)) =
      (homogeneousMcpBlocks (embed x)).2 • f (homogeneousMcpNormalize (embed x)) at h
    rw [hy] at h
    simpa [embed] using h
  rwa [he] at hcomp

private theorem homogeneousMcp_fullStep_product_error {f : V → V} {p d : W × W}
    {η : ℝ} (hd : homogeneousMcpNewtonSystem f p η (1 - η) d)
    (hμ : homogeneousMcpMean (homogeneousMcpStep f p d 1) = (1 - η) * homogeneousMcpMean p) :
    let p' := homogeneousMcpStep f p d 1
    let R := homogeneousMcpField f p'.1 - homogeneousMcpField f p.1 -
      fderiv ℝ (homogeneousMcpField f) p.1 d.1
    coordProduct p'.1 p'.2 - homogeneousMcpMean p' • e =
      coordProduct d.1 d.2 + coordProduct p'.1 R := by
  let p' := homogeneousMcpStep f p d 1
  let R := homogeneousMcpField f p'.1 - homogeneousMcpField f p.1 -
    fderiv ℝ (homogeneousMcpField f) p.1 d.1
  change coordProduct p'.1 p'.2 - homogeneousMcpMean p' • e =
    coordProduct d.1 d.2 + coordProduct p'.1 R
  have hx' : p'.1 = p.1 + d.1 := by simp [p']
  have hs' : p'.2 = p.2 + d.2 + R := by
    dsimp only [p', R, homogeneousMcpStep]
    simp only [one_smul]
  ext i
  have h := congrArg (fun x : W => x i) hd.product_eq
  change p.1 i * d.2 i + p.2 i * d.1 i =
    ((1 - η) * homogeneousMcpMean p) * (e : W) i - p.1 i * p.2 i at h
  change p'.1 i * p'.2 i - homogeneousMcpMean p' * (e : W) i =
    d.1 i * d.2 i + p'.1 i * R i
  rw [hx', hs', hμ]
  simp only [PiLp.add_apply]
  linear_combination h

/-- **Theorem 8.29** of [ye1997interior]. With the prescribed radius
$\beta=1/(3+4v(\sqrt{2}/2))$ and forcing $\eta=\beta/\sqrt{n+1}$, the
full corrected Newton step stays positive and preserves the central
neighborhood. The modulus $v$ is any verified modulus of the homogeneous
field. -/
theorem theorem_8_29 {f : V → V} {v : ℝ → ℝ}
    (hv : IsScaledLipschitz (homogeneousMcpField f) v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p d : W × W}
    (hp : p ∈ homogeneousMcpNeighborhood (homogeneousMcpNeighborhoodRadius v))
    (hd : homogeneousMcpNewtonSystem f p (homogeneousMcpNeighborhoodRadius v / Real.sqrt N)
      (1 - homogeneousMcpNeighborhoodRadius v / Real.sqrt N) d) :
    let η := homogeneousMcpNeighborhoodRadius v / Real.sqrt N
    let p' := homogeneousMcpStep f p d 1
    p' ∈ homogeneousMcpNeighborhood (homogeneousMcpNeighborhoodRadius v) ∧
      p'.2 = homogeneousMcpField f p'.1 + (1 - η) • homogeneousMcpResidual f p := by
  let B := v q
  let β := homogeneousMcpNeighborhoodRadius v
  let η := β / Real.sqrt N
  let μ := homogeneousMcpMean p
  let K := β ^ 2 * μ / (1 - β)
  let p' := homogeneousMcpStep f p d 1
  let R := homogeneousMcpField f p'.1 - homogeneousMcpField f p.1 -
    fderiv ℝ (homogeneousMcpField f) p.1 d.1
  change p' ∈ homogeneousMcpNeighborhood β ∧
      p'.2 = homogeneousMcpField f p'.1 + (1 - η) • homogeneousMcpResidual f p
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, mcp_half_sqrt_two_lt_one⟩
  obtain ⟨hB, hLip⟩ := hv.2.2 q hq
  have hden : 0 < 3 + 4 * B := by change 0 < 3 + 4 * v q; linarith only [hB]
  have hβ : 0 < β := one_div_pos.mpr hden
  have hβ₃ : β ≤ 1 / 3 := by
    change 1 / (3 + 4 * B) ≤ _
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    change 3 ≤ 3 + 4 * v q
    linarith only [hB]
  have hβ₁ : 0 < 1 - β := by linarith only [hβ₃]
  have hμ : 0 < μ := homogeneousMcpMean_pos hp.1
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hroot₁ : 1 ≤ Real.sqrt N := by
    apply (sq_le_sq₀ zero_le_one hroot.le).1
    rwa [Real.sq_sqrt hN.le, one_pow]
  have hη : η ≤ β := by
    apply (div_le_iff₀ hroot).2
    exact le_mul_of_one_le_right hβ.le hroot₁
  have hγ : (1 / 2 : ℝ) < 1 - η := by linarith only [hη, hβ₃]
  have hf (x : V) (hx : x ∈ interior (nonnegOrthant n)) : DifferentiableAt ℝ f x := by
    apply differentiableAt_original_of_homogeneous
    apply hv.1
    apply mem_positiveOrthant_homogeneousMcpBlocks.mpr
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (show x ∈ interior (nonnegOrthant n) ∧ (0 : ℝ) < 1 from ⟨hx, one_pos⟩)
  have hfp := hf _ (normalize_mem_positiveOrthant hp.1.1)
  have hmean : homogeneousMcpMean p' = (1 - η) * μ := by
    simpa only [one_mul] using (homogeneousMcpStep_synchronized hp.1.1 hfp hd 1).2
  have hquad : ⟪d.1, fderiv ℝ (homogeneousMcpField f) p.1 d.1⟫ = ⟪d.1, d.2⟫ := by
    have hs : 1 - η - (1 - η) = 0 := sub_self _
    have h := lemma_8_27 hp.1.1 hfp hd
    change ⟪d.1, d.2⟫ = ⟪d.1, fderiv ℝ (homogeneousMcpField f) p.1 d.1⟫ +
      η * (1 - η - (1 - η)) * N * μ at h
    simpa only [hs, mul_zero, zero_mul, add_zero] using h.symm
  have hcross : 0 ≤ ⟪d.1, d.2⟫ := by
    rw [← hquad]
    exact homogeneousMcpField_fderiv_nonneg hf hmono hp.1.1 _
  obtain ⟨hrel, hprod, hpair⟩ :=
    homogeneousMcpNewton_scaled_direction_bounds hp hβ.le hβ₃ hd.product_eq hcross
  have hx := mem_interior_nonnegOrthant_iff.mp hp.1.1
  have hx' : p'.1 = p.1 + d.1 := by simp [p']
  have hx'pos (i : n ⊕ Unit) : 0 < p'.1 i := by
    have hi := (abs_le.mp (hrel i)).1
    rw [hx', PiLp.add_apply]
    have hh := mul_lt_mul_of_pos_right mcp_half_sqrt_two_lt_one (hx i)
    linarith only [hi, hh]
  have hx'bound (i : n ⊕ Unit) : |p'.1 i| ≤ 2 * p.1 i := by
    rw [abs_of_pos (hx'pos i), hx', PiLp.add_apply]
    have hi := (le_abs_self _).trans (hrel i)
    have hh := mul_lt_mul_of_pos_right mcp_half_sqrt_two_lt_one (hx i)
    linarith only [hi, hh]
  have hR : scaledLipschitzRemainderNorm p.1 R ≤ B * K := by
    have ht := hLip p.1 hp.1.1 d.1 hrel
    dsimp only [R]
    rw [hx']
    exact (ht.trans (by
      rw [hquad]
      exact mul_le_mul_of_nonneg_left hpair (zero_le_one.trans hB.le)))
  have herror : ‖coordProduct p'.1 p'.2 - homogeneousMcpMean p' • e‖ ≤ (1 + 2 * B) * K := by
    rw [homogeneousMcp_fullStep_product_error hd hmean]
    change ‖coordProduct d.1 d.2 + coordProduct p'.1 R‖ ≤ _
    have htail := (norm_coordProduct_le_scaled_remainder (fun i => (hx i).le) hx'bound).trans
      (mul_le_mul_of_nonneg_left hR (by norm_num))
    calc
      _ ≤ ‖coordProduct d.1 d.2‖ + ‖coordProduct p'.1 R‖ := norm_add_le _ _
      _ ≤ K + 2 * (B * K) := add_le_add hprod htail
      _ = _ := by ring
  have hscale : (1 + 2 * B) * K = β / 2 * μ := by
    have hb : β * (3 + 4 * B) = 1 := div_mul_cancel₀ _ hden.ne'
    have hidentity : (1 + 2 * B) * β ^ 2 / (1 - β) = β / 2 := by
      apply (div_eq_iff hβ₁.ne').2
      nlinarith only [congrArg (fun r : ℝ => β * r) hb]
    dsimp only [K]
    calc
      _ = ((1 + 2 * B) * β ^ 2 / (1 - β)) * μ := by ring
      _ = _ := by rw [hidentity]
  have hnew : ‖coordProduct p'.1 p'.2 - homogeneousMcpMean p' • e‖ ≤
      β * homogeneousMcpMean p' := by
    rw [hscale] at herror
    refine herror.trans ?_
    rw [hmean]
    have hine := mul_le_mul_of_nonneg_right hγ.le (mul_nonneg hβ.le hμ.le)
    nlinarith only [hine]
  have hμ' : 0 < homogeneousMcpMean p' := by
    rw [hmean]
    exact mul_pos (by linarith only [hγ]) hμ
  have hs'pos (i : n ⊕ Unit) : 0 < p'.2 i :=
    pos_of_mul_pos_right ((mul_pos hβ₁ hμ').trans_le (homogeneousMcp_product_lower hnew i))
      (hx'pos i).le
  exact ⟨⟨⟨mem_interior_nonnegOrthant_iff.mpr hx'pos,
      mem_interior_nonnegOrthant_iff.mpr hs'pos⟩,
      hnew⟩, by simpa only [one_mul] using hd.corrected_slack 1⟩

/-- Theorem 8.29 with the verified global modulus of the homogeneous field
obtained from the original field's scaled Lipschitz modulus. -/
theorem theorem_8_29_of_scaledLipschitz {f : V → V} {v : ℝ → ℝ}
    (hv : IsScaledLipschitz f v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p d : W × W}
    (hp : p ∈ homogeneousMcpNeighborhood
      (homogeneousMcpNeighborhoodRadius (globalHomogeneousMcpModulus v)))
    (hd : homogeneousMcpNewtonSystem f p
      (homogeneousMcpNeighborhoodRadius (globalHomogeneousMcpModulus v) / Real.sqrt N)
      (1 - homogeneousMcpNeighborhoodRadius (globalHomogeneousMcpModulus v) / Real.sqrt N) d) :
    let β := homogeneousMcpNeighborhoodRadius (globalHomogeneousMcpModulus v)
    let η := β / Real.sqrt N
    let p' := homogeneousMcpStep f p d 1
    p' ∈ homogeneousMcpNeighborhood β ∧
      p'.2 = homogeneousMcpField f p'.1 + (1 - η) • homogeneousMcpResidual f p :=
  theorem_8_29 (theorem_8_25_iii_global hv) hmono hp hd

end Ye
