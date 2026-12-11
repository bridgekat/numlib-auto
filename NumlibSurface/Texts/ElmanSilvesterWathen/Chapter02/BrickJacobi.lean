/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section05

/-!
# Elman, Silvester and Wathen, Chapter 2: Trilinear-element matrices and the Jacobi smoothing factor

This module accompanies Chapter 2 of [elman2014finite]. The Fourier symbol of the free-node cubic
$Q_1$ stiffness, divided by the cell width.
-/

open Filter Matrix Set
open scoped Kronecker Matrix Topology

namespace ElmanSilvesterWathen.Chapter02

noncomputable section

/-- The Fourier symbol of the free-node cubic $Q_1$ stiffness, divided by the cell width. -/
def poissonBrickQ1Symbol (x y z : ℝ) : ℝ :=
  8 / 3 - (2 / 3) * (x * y + y * z + z * x + x * y * z)

private theorem poissonBrickQ1Symbol_swap (x y z : ℝ) :
    poissonBrickQ1Symbol x y z = poissonBrickQ1Symbol y x z := by
  unfold poissonBrickQ1Symbol
  ring

private theorem poissonBrickQ1Symbol_cycle (x y z : ℝ) :
    poissonBrickQ1Symbol x y z = poissonBrickQ1Symbol z x y := by
  unfold poissonBrickQ1Symbol
  ring

private theorem affine_mem_Icc {l u a b p q x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hA : p * a + q ∈ Icc l u) (hB : p * b + q ∈ Icc l u) :
    p * x + q ∈ Icc l u := by
  rcases le_total 0 p with hp | hp
  · exact ⟨hA.1.trans (add_le_add_left (mul_le_mul_of_nonneg_left ha hp) q),
      (add_le_add_left (mul_le_mul_of_nonneg_left hb hp) q).trans hB.2⟩
  · exact ⟨hB.1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hb hp) q),
      (add_le_add_left (mul_le_mul_of_nonpos_left ha hp) q).trans hA.2⟩

private theorem brickSymbol_first_mem_Icc {l u a b x y z : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hA : poissonBrickQ1Symbol a y z ∈ Icc l u) (hB : poissonBrickQ1Symbol b y z ∈ Icc l u) :
    poissonBrickQ1Symbol x y z ∈ Icc l u := by
  have he (t : ℝ) : poissonBrickQ1Symbol t y z =
      (-2 / 3 * (y + z + y * z)) * t + (8 / 3 - 2 / 3 * y * z) := by
    unfold poissonBrickQ1Symbol
    ring
  rw [he] at hA hB ⊢
  exact affine_mem_Icc ha hb hA hB

private theorem brickSymbol_mem_Icc_of_corners {l u a b x y z : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1)
    (hc : ∀ p : ℝ, p = a ∨ p = b → ∀ q : ℝ, q = -1 ∨ q = 1 →
      ∀ r : ℝ, r = -1 ∨ r = 1 → poissonBrickQ1Symbol p q r ∈ Icc l u) :
    poissonBrickQ1Symbol x y z ∈ Icc l u := by
  have hz' (p q : ℝ) (hp : p = a ∨ p = b) (hq : q = -1 ∨ q = 1) :
      poissonBrickQ1Symbol p q z ∈ Icc l u := by
    rw [poissonBrickQ1Symbol_cycle]
    exact brickSymbol_first_mem_Icc hz.1 hz.2
      (by rw [← poissonBrickQ1Symbol_cycle]; exact hc p hp q hq (-1) (Or.inl rfl))
      (by rw [← poissonBrickQ1Symbol_cycle]; exact hc p hp q hq 1 (Or.inr rfl))
  have hy' (p : ℝ) (hp : p = a ∨ p = b) : poissonBrickQ1Symbol p y z ∈ Icc l u := by
    rw [poissonBrickQ1Symbol_swap]
    exact brickSymbol_first_mem_Icc hy.1 hy.2
      (by rw [poissonBrickQ1Symbol_swap]; exact hz' p (-1) hp (Or.inl rfl))
      (by rw [poissonBrickQ1Symbol_swap]; exact hz' p 1 hp (Or.inr rfl))
  exact brickSymbol_first_mem_Icc hx.1 hx.2 (hy' a (Or.inl rfl)) (hy' b (Or.inr rfl))

/-- The cubic stiffness symbol ranges from zero to four over the full frequency box. -/
theorem poissonBrickQ1Symbol_mem_Icc {x y z : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1) :
    poissonBrickQ1Symbol x y z ∈ Icc 0 4 := by
  apply brickSymbol_mem_Icc_of_corners hx hy hz
  rintro p (rfl | rfl) q (rfl | rfl) r (rfl | rfl) <;> norm_num [poissonBrickQ1Symbol]

/-- The cubic stiffness symbol is between $4/3$ and $4$ when one frequency is high. -/
theorem poissonBrickQ1Symbol_high_mem_Icc {x y z : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1)
    (hhigh : x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0) :
    poissonBrickQ1Symbol x y z ∈ Icc (4 / 3) 4 := by
  have hfirst {x y z : ℝ} (hx : x ∈ Icc (-1) 0) (hy : y ∈ Icc (-1) 1)
      (hz : z ∈ Icc (-1) 1) : poissonBrickQ1Symbol x y z ∈ Icc (4 / 3) 4 := by
    apply brickSymbol_mem_Icc_of_corners hx hy hz
    rintro p (rfl | rfl) q (rfl | rfl) r (rfl | rfl) <;> norm_num [poissonBrickQ1Symbol]
  rcases hhigh with h | h | h
  · exact hfirst ⟨hx.1, h⟩ hy hz
  · rw [poissonBrickQ1Symbol_swap]
    exact hfirst ⟨hy.1, h⟩ hx hz
  · rw [poissonBrickQ1Symbol_cycle]
    exact hfirst ⟨hz.1, h⟩ hx hy

/-- Tensor assembly of the free cubic $Q_1$ Poisson stiffness. The interval
stiffness contributes $h^{-1}$ and the two transverse masses contribute $h^2$. -/
def poissonBrickQ1Stencil (n : ℕ) (h : ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  h • (K ⊗ₖ (M ⊗ₖ M) + M ⊗ₖ (K ⊗ₖ M) + M ⊗ₖ (M ⊗ₖ K))

/-- The cubic stencil of Problem 1.39. Axial neighbors have zero coupling.
The 12 face diagonals carry weight `-h/6` and the 8 body diagonals carry `-h/12`. -/
theorem poissonBrickQ1Stencil_expanded (n : ℕ) (h : ℝ) :
    let S := symmTridiagonalToeplitz n (1 : ℝ) 0
    let I : Matrix (Fin n) (Fin n) ℝ := 1
    poissonBrickQ1Stencil n h = h • (
      (8 / 3 : ℝ) • (I ⊗ₖ (I ⊗ₖ I)) -
      (1 / 6 : ℝ) • (S ⊗ₖ (S ⊗ₖ I) + S ⊗ₖ (I ⊗ₖ S) + I ⊗ₖ (S ⊗ₖ S)) -
      (1 / 12 : ℝ) • (S ⊗ₖ (S ⊗ₖ S))) := by
  intro S I
  have hK : symmTridiagonalToeplitz n (-1 : ℝ) 2 = (2 : ℝ) • I - S := by
    ext i j
    simp only [I, S, symmTridiagonalToeplitz_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hM : symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3) =
      (2 / 3 : ℝ) • I + (1 / 6 : ℝ) • S := by
    ext i j
    simp only [I, S, symmTridiagonalToeplitz_apply, Matrix.one_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [poissonBrickQ1Stencil, hK, hM]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Each assembled cubic stiffness diagonal is $8h/3$. -/
theorem poissonBrickQ1Stencil_diag (n : ℕ) (h : ℝ) (i : Fin n × Fin n × Fin n) :
    poissonBrickQ1Stencil n h i i = 8 * h / 3 := by
  norm_num [poissonBrickQ1Stencil, Matrix.kronecker_apply, symmTridiagonalToeplitz_apply_self]
  ring

/-- The cubic $Q_1$ stencil acts diagonally on products of the three interval sine modes. -/
theorem poissonBrickQ1Stencil_sine (n : ℕ) (h : ℝ) (i j k : Fin n) :
    poissonBrickQ1Stencil n h *ᵥ
        kroneckerVec (sineVec n i) (kroneckerVec (sineVec n j) (sineVec n k)) =
      (h * poissonBrickQ1Symbol (poissonSineCos i) (poissonSineCos j) (poissonSineCos k)) •
        kroneckerVec (sineVec n i) (kroneckerVec (sineVec n j) (sineVec n k)) := by
  simp only [poissonBrickQ1Stencil, smul_mulVec, add_mulVec, kronecker_mulVec,
    symmTridiagonalToeplitz_mulVec_sineVec]
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerVec, poissonSineCos,
    poissonBrickQ1Symbol]
  ring

private theorem poissonBrickQ1_high_cos_nonpos {n : ℕ} (i : Fin n)
    (hi : ((n : ℝ) + 1) / 2 < ((i : ℕ) : ℝ) + 1) : poissonSineCos i ≤ 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hi' : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · apply (le_div_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right hi.le Real.pi_pos.le]
  · apply (div_le_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right (show ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      Real.pi_pos.le, mul_nonneg hn.le Real.pi_pos.le]

/-- A common high-frequency bound with physical Jacobi denominator $h θ$. -/
def poissonBrickQ1HighFrequencyBound (θ β : ℝ) : Prop :=
  ∀ (n : ℕ) (i j k : Fin n),
    (((n : ℝ) + 1) / 2 < ((i : ℕ) : ℝ) + 1 ∨
      ((n : ℝ) + 1) / 2 < ((j : ℕ) : ℝ) + 1 ∨ ((n : ℝ) + 1) / 2 < ((k : ℕ) : ℝ) + 1) →
    |1 - poissonBrickQ1Symbol (poissonSineCos i) (poissonSineCos j) (poissonSineCos k) / θ| ≤ β

private def brickLast (n : ℕ) : Fin (n + 1) := ⟨n, Nat.lt_succ_self _⟩

private theorem brickLast_high {n : ℕ} (hn : 0 < n) :
    (((n + 1 : ℕ) : ℝ) + 1) / 2 < (((brickLast n : Fin (n + 1)) : ℕ) : ℝ) + 1 := by
  simp only [brickLast, Nat.cast_add, Nat.cast_one]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith

private theorem brickEndpointLimits :
    Tendsto (fun n : ℕ => poissonSineCos (0 : Fin (n + 1))) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => poissonSineCos (brickLast n)) atTop (𝓝 (-1)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    hnat.atTop_add tendsto_const_nhds
  have hδ : Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hN).const_mul Real.pi
  have hπ : Tendsto (fun n : ℕ => Real.pi - Real.pi / ((n : ℝ) + 2)) atTop (𝓝 Real.pi) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ
  constructor
  · have h := Real.continuous_cos.continuousAt.tendsto.comp hδ
    rw [Real.cos_zero] at h
    convert h using 1
    funext n
    norm_num [poissonSineCos, Nat.cast_add, add_assoc]
  · have h := Real.continuous_cos.continuousAt.tendsto.comp hπ
    rw [Real.cos_pi] at h
    convert h using 1
    funext n
    have hp : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [Function.comp_apply, poissonSineCos, brickLast, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    congr 1
    field_simp [hp]
    ring

private theorem brickSymbol_tendsto {f g k : ℕ → ℝ} {x y z : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hk : Tendsto k atTop (𝓝 z)) :
    Tendsto (fun n => poissonBrickQ1Symbol (f n) (g n) (k n)) atTop
      (𝓝 (poissonBrickQ1Symbol x y z)) := by
  unfold poissonBrickQ1Symbol
  exact tendsto_const_nhds.sub
    ((((hf.mul hg).add (hg.mul hk)).add (hk.mul hf)).add ((hf.mul hg).mul hk) |>.const_mul (2 / 3))

set_option maxHeartbeats 750000 in
-- Pass the modal inequalities to the two limiting cubic symbols.
private theorem poissonBrickQ1_endpoint_bounds {θ β : ℝ}
    (hb : poissonBrickQ1HighFrequencyBound θ β) :
    |1 - (4 / 3 : ℝ) / θ| ≤ β ∧ |1 - (4 : ℝ) / θ| ≤ β := by
  obtain ⟨hfirst, hlast⟩ := brickEndpointLimits
  have h₁ := brickSymbol_tendsto hlast hlast hlast
  have h₂ := brickSymbol_tendsto hlast hfirst hfirst
  have hm {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
      Tendsto (fun n => |1 - f n / θ|) atTop (𝓝 |1 - a / θ|) := by
    exact (continuous_abs.tendsto (1 - a / θ)).comp (tendsto_const_nhds.sub (hf.div_const θ))
  have h₁' := le_of_tendsto (hm h₁) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hb (n + 1) (brickLast n) (brickLast n) (brickLast n) (Or.inl (brickLast_high hn)))
  have h₂' := le_of_tendsto (hm h₂) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hb (n + 1) (brickLast n) 0 0 (Or.inl (brickLast_high hn)))
  have e₁ : poissonBrickQ1Symbol (-1) (-1) (-1) = 4 / 3 := by norm_num [poissonBrickQ1Symbol]
  have e₂ : poissonBrickQ1Symbol (-1) 1 1 = 4 := by norm_num [poissonBrickQ1Symbol]
  rw [e₁] at h₁'
  rw [e₂] at h₂'
  exact ⟨h₁', h₂'⟩

/-- For the cubic $Q_1$ stiffness, the best grid-uniform high-frequency
Jacobi factor is $1/2$, and the unique optimal denominator is the diagonal $8h/3$. -/
theorem q1_brickJacobi_smoothing :
    poissonBrickQ1HighFrequencyBound (8 / 3) (1 / 2) ∧
      ∀ {θ β : ℝ}, 0 < θ → poissonBrickQ1HighFrequencyBound θ β →
        1 / 2 ≤ β ∧ (β ≤ 1 / 2 → θ = 8 / 3) := by
  constructor
  · intro n i j k hhigh
    have hcos (r : Fin n) : poissonSineCos r ∈ Icc (-1) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hhigh' := hhigh.elim (fun hi => Or.inl (poissonBrickQ1_high_cos_nonpos i hi))
      (fun hjk => Or.inr (hjk.elim (fun hj => Or.inl (poissonBrickQ1_high_cos_nonpos j hj))
        (fun hk => Or.inr (poissonBrickQ1_high_cos_nonpos k hk))))
    obtain ⟨hl, hu⟩ := poissonBrickQ1Symbol_high_mem_Icc (hcos i) (hcos j) (hcos k) hhigh'
    rw [abs_le]
    change (4 / 3 : ℝ) ≤ _ at hl
    change _ ≤ (4 : ℝ) at hu
    constructor <;> linarith
  intro θ β hθ hb
  obtain ⟨hlo, hup⟩ := poissonBrickQ1_endpoint_bounds hb
  have hLo := (abs_le.mp hlo).2
  have hHi := (abs_le.mp hup).1
  constructor
  · by_contra! hβ
    have ha : (1 / 2 : ℝ) < (4 / 3 : ℝ) / θ := by linarith
    have hb : (4 : ℝ) / θ < 3 / 2 := by linarith
    linarith [(lt_div_iff₀ hθ).1 ha, (div_lt_iff₀ hθ).1 hb]
  · intro hβ
    have ha : (1 / 2 : ℝ) ≤ (4 / 3 : ℝ) / θ := by linarith
    have hb : (4 : ℝ) / θ ≤ 3 / 2 := by linarith
    linarith [(le_div_iff₀ hθ).1 ha, (div_le_iff₀ hθ).1 hb]

/-- The cubic tensor sine mode in coefficient space. -/
def poissonBrickSineMode (n : ℕ) (i : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n → ℝ :=
  kroneckerVec (sineVec n i.1) (kroneckerVec (sineVec n i.2.1) (sineVec n i.2.2))

/-- Exact dot products of the cubic tensor modes. -/
theorem poissonBrickSineMode_dot (n : ℕ) (i j : Fin n × Fin n × Fin n) :
    poissonBrickSineMode n i ⬝ᵥ poissonBrickSineMode n j =
      if i = j then (((n : ℝ) + 1) / 2) ^ 3 else 0 := by
  simp only [poissonBrickSineMode, kroneckerVec_dotProduct_kroneckerVec, dotProduct_sineVec,
    Prod.ext_iff]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2.1 = j.2.1 <;> by_cases h₃ : i.2.2 = j.2.2 <;>
    simp [h₁, h₂, h₃, pow_succ, mul_assoc]

private theorem poissonBrickSineMode_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (poissonBrickSineMode n) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n × Fin n × Fin n → ℝ)
  let v (i : Fin n × Fin n × Fin n) := e.symm (poissonBrickSineMode n i)
  have h : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
    · intro i hi
      have hzero : poissonBrickSineMode n i = 0 := by
        simpa [v] using congrArg e hi
      have hdot := poissonBrickSineMode_dot n i i
      simp only [hzero, zero_dotProduct, ite_true] at hdot
      exact (ne_of_lt (by positivity)) hdot
    · intro i j hij
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [v, e] using (show poissonBrickSineMode n j ⬝ᵥ poissonBrickSineMode n i = 0 from
        by rw [poissonBrickSineMode_dot, ite_eq_right hij.symm])
  have he := h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  change LinearIndependent ℝ (e ∘ v) at he
  rwa [show (e ∘ v) = poissonBrickSineMode n from funext fun i => e.apply_symm_apply _] at he

/-- Tensor sine vectors give a complete cubic stiffness eigenbasis. -/
def poissonBrickSineBasis (n : ℕ) :
    Module.Basis (Fin n × Fin n × Fin n) ℝ (Fin n × Fin n × Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (poissonBrickSineMode n)
    (poissonBrickSineMode_linearIndependent n) (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- The cubic basis vectors are precisely the displayed tensor sine modes. -/
theorem poissonBrickSineBasis_apply (n : ℕ) (i : Fin n × Fin n × Fin n) :
    poissonBrickSineBasis n i = poissonBrickSineMode n i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

/-- The cubic $Q_1$ Dirichlet stiffness is positive definite for positive width. -/
theorem poissonBrickQ1Stencil_posDef (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (poissonBrickQ1Stencil n h).PosDef := by
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hM : (symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)).PosDef :=
    posDef_symmTridiagonalToeplitz n (by norm_num)
  exact (((hK.kronecker (hM.kronecker hM)).add (hM.kronecker (hK.kronecker hM))).add
    (hM.kronecker (hM.kronecker hK))).smul hh

private theorem brickEigenvalue_toEuclideanLin_iff {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (t : ℝ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin A) t ↔
      Module.End.HasEigenvalue A.mulVecLin t := by
  rw [Matrix.hasEigenvalue_toEuclideanLin_iff, Module.End.hasEigenvalue_iff_mem_spectrum]
  change t ∈ spectrum ℝ A ↔ t ∈ spectrum ℝ A.toLin'
  rw [Matrix.spectrum_toLin']

/-- The full Jacobi spectrum at the optimal cubic denominator lies in $[-1/2,1]$. -/
theorem poissonBrickQ1Jacobi_spectral_interval (n : ℕ) {h : ℝ} (hh : 0 < h) (t : ℝ)
    (ht : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (1 - (8 * h / 3)⁻¹ • poissonBrickQ1Stencil n h)) t) :
    t ∈ Icc (-(1 / 2)) 1 := by
  let J := 1 - (8 * h / 3)⁻¹ • poissonBrickQ1Stencil n h
  let b := poissonBrickSineBasis n
  let e (i : Fin n × Fin n × Fin n) :=
    1 - poissonBrickQ1Symbol (poissonSineCos i.1) (poissonSineCos i.2.1)
      (poissonSineCos i.2.2) / (8 / 3)
  have hmat : Matrix.toLin b b (Matrix.diagonal e) = J.mulVecLin := by
    apply b.ext
    intro i
    rw [(hasEigenvector_toLin_diagonal e i b).apply_eq_smul]
    change e i • poissonBrickSineBasis n i = J *ᵥ (poissonBrickSineBasis n i)
    rw [poissonBrickSineBasis_apply]
    dsimp only [J]
    rw [sub_mulVec, one_mulVec, smul_mulVec, poissonBrickSineMode, poissonBrickQ1Stencil_sine]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
    field_simp [hh.ne']
  have he := (brickEigenvalue_toEuclideanLin_iff J t).mp ht
  rw [← hmat] at he
  obtain ⟨i, rfl⟩ := (hasEigenvalue_toLin_diagonal_iff e b).mp he
  have hcos (r : Fin n) : poissonSineCos r ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  obtain ⟨hl, hu⟩ := poissonBrickQ1Symbol_mem_Icc (hcos i.1) (hcos i.2.1) (hcos i.2.2)
  change 0 ≤ _ at hl
  change _ ≤ (4 : ℝ) at hu
  constructor <;> dsimp only [e] <;> linarith

open Multigrid

/-- The physical cubic Jacobi choice satisfies the scaled smoothing property (2.57). -/
theorem poissonBrickQ1Jacobi_smoothing_scaled {ι : Type*} (n : ι → ℕ) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) :
    poissonSmoothingProperty (fun i => poissonBrickQ1Stencil (n i) (h i))
      (fun i => (8 * h i / 3)⁻¹ • 1) (fun i => Real.sqrt (h i))
      (fun k => Real.sqrt ((8 / 3) * poissonJacobiScalarBound (1 / 2) k)) := by
  apply theorem_2_10 _ (fun i => 8 * h i / 3) _
    (fun i => poissonBrickQ1Stencil_posDef (n i) (hh i))
    (fun i => div_pos (mul_pos (by norm_num) (hh i)) (by norm_num))
    (fun i => Real.sqrt_nonneg (h i)) (by norm_num) (by norm_num) (by norm_num)
    (fun i => ?_) (fun i t ht => poissonBrickQ1Jacobi_spectral_interval (n i) (hh i) t ht)
  rw [Real.sq_sqrt (hh i).le]
  linarith

/-- Trilinear prolongation between successive cubic free-node grids. -/
def poissonBrickQ1Prolong (m : ℕ) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1))
      (Fin m × Fin m × Fin m) ℝ :=
  linearInterpolation m ⊗ₖ (linearInterpolation m ⊗ₖ linearInterpolation m)

/-- Exact Galerkin coarsening of the cubic stiffness with transpose
restriction. The fine cubic side length is half the coarse side length. -/
theorem poissonBrickQ1CoarseMatrix (m : ℕ) (h : ℝ) :
    poissonCoarseMatrix (poissonBrickQ1Stencil (2 * m + 1) (h / 2)) (poissonBrickQ1Prolong m) =
      poissonBrickQ1Stencil m h := by
  have hK := poissonLinear_coarseStencil m
  have hM := poissonLinear_coarseMass m
  unfold poissonCoarseMatrix at hK hM ⊢
  simp only [poissonBrickQ1Prolong, poissonBrickQ1Stencil, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul,
    hK, hM, smul_kronecker, kronecker_smul, smul_smul]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The assembled cubic mass is the product of three interval masses. -/
def poissonBrickQ1Mass (n : ℕ) (h : ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  h ^ 3 • (M ⊗ₖ (M ⊗ₖ M))

/-- The cubic $Q_1$ mass has the lower bound $h^3/27$ in the Euclidean norm. -/
theorem poissonBrickQ1Mass_lower (n : ℕ) {h : ℝ} (hh : 0 < h)
    (a : Fin n × Fin n × Fin n → ℝ) :
    (h ^ 3 / 27) * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n × Fin n × Fin n))‖ ^ 2 ≤
      a ⬝ᵥ (poissonBrickQ1Mass n h *ᵥ a) := by
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  let N := M ⊗ₖ (M ⊗ₖ M)
  let b := poissonBrickSineBasis n
  let α (i : Fin n) := (2 / 3 : ℝ) + 2 * (1 / 6) * poissonSineCos i
  let e (i : Fin n × Fin n × Fin n) := α i.1 * α i.2.1 * α i.2.2
  have hb (i : Fin n) : (1 / 3 : ℝ) ≤ α i := by
    dsimp [α, poissonSineCos]
    linarith [Real.neg_one_le_cos ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
  have he (i : Fin n × Fin n × Fin n) : e i ≥ 1 / 27 := by
    have h₁ := mul_le_mul (hb i.1) (hb i.2.1) (by norm_num)
      ((show (0 : ℝ) ≤ 1 / 3 by norm_num).trans (hb i.1))
    have ha : 0 ≤ α i.1 * α i.2.1 := (by norm_num : (0 : ℝ) ≤ (1 / 3) * (1 / 3)).trans h₁
    have hh := mul_le_mul h₁ (hb i.2.2) (by norm_num) ha
    rw [show (1 / 3 : ℝ) * (1 / 3) * (1 / 3) = 1 / 27 by norm_num] at hh
    exact hh
  have hmat : Matrix.toLin b b (Matrix.diagonal e) = N.mulVecLin := by
    apply b.ext
    intro i
    rw [(hasEigenvector_toLin_diagonal e i b).apply_eq_smul]
    change e i • poissonBrickSineBasis n i = N *ᵥ (poissonBrickSineBasis n i)
    rw [poissonBrickSineBasis_apply]
    simp only [poissonBrickSineMode, N, kronecker_mulVec, M,
      symmTridiagonalToeplitz_mulVec_sineVec, e, α, poissonSineCos]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, kroneckerVec]
    ring
  have hM : M.PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  have hs := (hM.kronecker (hM.kronecker hM)).isSymmetricCoercive_toEuclideanLin.isSymmetric
  have hco : (Matrix.toEuclideanLin N).IsCoerciveWith (1 / 27) := by
    apply (hs.isCoerciveWith_iff_forall_hasEigenvalue _).2
    intro t ht
    have hh := (brickEigenvalue_toEuclideanLin_iff N t).mp ht
    rw [← hmat] at hh
    obtain ⟨i, rfl⟩ := (hasEigenvalue_toLin_diagonal_iff e b).mp hh
    simpa only [RCLike.re_to_real] using he i
  have hq := hco (WithLp.toLp 2 a)
  rw [← Matrix.toQuadraticForm'_ofLp] at hq
  have hq' : (1 / 27 : ℝ) * ‖(WithLp.toLp 2 a :
      EuclideanSpace ℝ (Fin n × Fin n × Fin n))‖ ^ 2 ≤ a ⬝ᵥ (N *ᵥ a) := by
    simpa only [WithLp.ofLp_toLp, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply'] using hq
  change _ ≤ a ⬝ᵥ ((h ^ 3 • N) *ᵥ a)
  rw [smul_mulVec, dotProduct_smul]
  convert mul_le_mul_of_nonneg_left hq' (pow_nonneg hh.le 3) using 1
  ring

end
end ElmanSilvesterWathen.Chapter02
