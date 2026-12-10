/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm

/-!
# Reduced Newton equations for mixed complementarity
-/

open Set InteriorPoint Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "P" => V × V × Z
local notation "D" => domain ι Z

/-- The centered Newton equations (11.5.2) of [facchinei2003finite]. -/
def equation_11_5_2 (H : P → W) (p d : P) (σ : ℝ) : Prop :=
  (∀ i, p.1 i * p.2.1 i + (p.2.1 i * d.1 i + p.1 i * d.2.1 i) =
      σ * averageComplementarity p) ∧
    H p + fderiv ℝ H p d = 0

/-- The step of Algorithm 11.5.1 satisfies the full system (11.5.2). -/
theorem algorithm_11_5_1_equation_11_5_2 {H : P → W} {ζ γ : ℝ}
    (hH : ContDiffOn ℝ 1 H (interior D))
    {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (halg : algorithm_11_5_1 H ζ γ σ x d i) (k : ℕ) :
    equation_11_5_2 H (mixedIPCoordinates (x k)) (mixedIPCoordinates (d k)) (σ k) := by
  let e : E ≃L[ℝ] P := mixedIPCoordinates
  let p := e (x k)
  let v := e (d k)
  let F := mixedIPMap H
  let a := orthantCenter ι W
  obtain ⟨hp, _, _, hstep, _, _⟩ := halg.2.2 k
  have hd : HasFDerivAt H (fderiv ℝ H p) p :=
    (hH.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm
  let J := f.toContinuousLinearMap.comp
    (((productDerivative p).prod (fderiv ℝ H p)).comp e.toContinuousLinearMap)
  have hJ : HasFDerivAt F J (x k) := by
    change HasFDerivAt (f ∘ interiorMap H ∘ e) J (x k)
    exact f.hasFDerivAt.comp (x k) ((hasFDerivAt_interiorMap hd).comp (x k) e.hasFDerivAt)
  have hf : fderiv ℝ F (x k) (d k) =
      WithLp.toLp 2 (productDerivative p v, fderiv ℝ H p v) :=
    congrArg (fun J' : E →L[ℝ] E => J' (d k)) hJ.fderiv
  have ha (u : E) : ⟪a, u⟫ = ∑ j, u.fst j := by
    rw [WithLp.prod_inner_apply]
    change ⟪(WithLp.toLp 2 (fun _ : ι => 1) : V), u.fst⟫ + ⟪(0 : W), u.snd⟫ = _
    rw [inner_zero_left, add_zero, inner_eq_sum_coordProduct]
    exact Finset.sum_congr rfl fun _ _ => one_mul _
  have hn : ‖a‖ ^ 2 = Fintype.card ι := by
    rw [← real_inner_self_eq_norm_sq, ha]
    simp [a, orthantCenter]
  have hscalar : σ k * (⟪a, F (x k)⟫ / ‖a‖ ^ 2) = σ k * averageComplementarity p := by
    rw [ha, hn]
    rfl
  change F (x k) + fderiv ℝ F (x k) (d k) = _ at hstep
  rw [hf] at hstep
  have hstep' : F (x k) + WithLp.toLp 2 (productDerivative p v, fderiv ℝ H p v) =
      (σ k * averageComplementarity p) • a := by
    rw [← hscalar]
    exact hstep
  refine ⟨fun j => ?_, ?_⟩
  · have h := congrArg (fun u : E => u.fst j) hstep'
    change p.1 j * p.2.1 j + productDerivative p v j = (σ k * averageComplementarity p) * 1 at h
    simpa only [productDerivative_apply, mul_one] using h
  · have h := congrArg (fun u : E => u.snd) hstep'
    change H p + fderiv ℝ H p v = (σ k * averageComplementarity p) • (0 : W) at h
    rwa [smul_zero] at h

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Recover the second-block direction in Equation (11.5.3) of
[facchinei2003finite]. -/
noncomputable def equation_11_5_3 (x y dx : ι → ℝ) (c : ℝ) : ι → ℝ :=
  fun i => -(y i / x i) * dx i - y i + c / x i

/-- The reduced first/free-block equations (11.5.4) of
[facchinei2003finite]. -/
def equation_11_5_4 (A B : (ι → ℝ) →ₗ[ℝ] Y) (C : Z →ₗ[ℝ] Y)
    (x y dx : ι → ℝ) (dz : Z) (r : Y) (c : ℝ) : Prop :=
  A dx + B (fun i => -(y i / x i) * dx i) + C dz =
    -r + B (fun i => y i - c / x i)

omit [Fintype ι] in
/-- The reduced system and recovery equation are equivalent to the
full Newton equations when the first complementary block is positive. -/
theorem equation_11_5_2_iff_reduced (A B : (ι → ℝ) →ₗ[ℝ] Y) (C : Z →ₗ[ℝ] Y)
    {x y dx dy : ι → ℝ} {dz : Z} {r : Y} {c : ℝ} (hx : ∀ i, 0 < x i) :
    ((∀ i, x i * y i + (y i * dx i + x i * dy i) = c) ∧
      r + (A dx + B dy + C dz) = 0) ↔
    dy = equation_11_5_3 x y dx c ∧ equation_11_5_4 A B C x y dx dz r c := by
  have he : (∀ i, x i * y i + (y i * dx i + x i * dy i) = c) ↔
      dy = equation_11_5_3 x y dx c := by
    rw [funext_iff]
    constructor <;> intro h j
    · unfold equation_11_5_3
      have hh := h j
      field_simp [(hx j).ne']
      nlinarith only [hh]
    · rw [h j]
      unfold equation_11_5_3
      field_simp [(hx j).ne']
      ring
  rw [he]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    have hvec : equation_11_5_3 x y dx c =
        (fun i => -(y i / x i) * dx i) - (fun i => y i - c / x i) := by
      funext j
      simp only [equation_11_5_3, Pi.sub_apply]
      ring
    rw [hvec, map_sub] at h
    unfold equation_11_5_4
    rw [← eq_neg_of_add_eq_zero_right h]
    abel
  · rintro ⟨rfl, h⟩
    have hvec : equation_11_5_3 x y dx c =
        (fun i => -(y i / x i) * dx i) - (fun i => y i - c / x i) := by
      funext j
      simp only [equation_11_5_3, Pi.sub_apply]
      ring
    unfold equation_11_5_4 at h
    refine ⟨rfl, ?_⟩
    rw [hvec, map_sub]
    calc
      _ = r + (A dx + B (fun i => -(y i / x i) * dx i) + C dz) -
          B (fun i => y i - c / x i) := by abel
      _ = 0 := by rw [h]; abel

/-- The reduced linear operator in Equation (11.5.4). -/
noncomputable def reducedNewtonLinearMap (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W)
    (x y : ι → ℝ) : ((ι → ℝ) × Z) →ₗ[ℝ] W :=
  (A - B.comp (LinearMap.pi fun i => (y i / x i) • LinearMap.proj i)).coprod C

omit [Fintype ι] in
/-- The reduced Newton operator is nonsingular when both variables are
positive and the original three field blocks satisfy the mixed P₀ condition. -/
theorem reducedNewtonLinearMap_isLinearEquiv [Finite ι] [FiniteDimensional ℝ Z]
    (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) {x y : ι → ℝ}
    (hP : IsMixedPZero A B C) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∃ e : ((ι → ℝ) × Z) ≃ₗ[ℝ] W, e.toLinearMap = reducedNewtonLinearMap A B C x y := by
  let := Fintype.ofFinite ι
  let L := reducedNewtonLinearMap A B C x y
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    let v (i : ι) := -(y i / x i) * w.1 i
    have hsys : A w.1 + B v + C w.2 = 0 := by
      have he : v = -(fun i => (y i / x i) * w.1 i) :=
        funext fun j => neg_mul _ _
      rw [he, map_neg, ← sub_eq_add_neg]
      exact hw
    have hprod (i : ι) : y i * w.1 i + x i * v i = 0 := by
      dsimp [v]
      field_simp [(hx i).ne']
      ring
    obtain ⟨hu, _, hz⟩ := isMixedPZero_iff_positive_augmentation.mp hP y x hy hx
      w.1 v w.2 hprod hsys
    exact Prod.ext hu hz
  let e₀ : ((ι → ℝ) × Z) ≃ₗ[ℝ] W :=
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.prodCongr (LinearEquiv.refl ℝ Z)).trans
      (WithLp.linearEquiv 2 ℝ (V × Z)).symm
  let e₁ := LinearEquiv.ofInjectiveEndo (e₀.symm.toLinearMap.comp L)
    (e₀.symm.injective.comp hL)
  refine ⟨e₁.trans e₀, ?_⟩
  apply LinearMap.ext
  intro w
  change e₀ (e₀.symm (L w)) = L w
  exact e₀.apply_symm_apply _

end FacchineiPang.Chapter11
