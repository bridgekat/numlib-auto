/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.AffineScaling

/-!
# Normalized residuals of long-step affine scaling

Cluster points of the scaled residual divided by the objective error vanish on the positive
support of the primal limit and have unit mass on the complementary support. If those cluster
coordinates are strictly positive, a fixed pseudoinverse correction gives a strictly
complementary slack at the limit.
-/

open Filter Matrix Set Topology

namespace InteriorPoint

/-- The scaled residual divided by the objective difference from a reference point. -/
noncomputable def normalizedAffineScalingResidual {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (c x xbar : n → ℝ) : n → ℝ :=
  fun i => affineScalingResidual A c x i / (c ⬝ᵥ (x - xbar))

/-- Any cluster point of the scaled residual divided by the objective error vanishes
on the positive coordinates of the primal limit and sums to one on its zero coordinates.
The fit on the positive support need only solve the transpose equations on that support. -/
theorem normalizedAffineScalingResidual_cluster {m n ξ : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (c xbar : n → ℝ) (b : m → ℝ)
    (x : ξ → n → ℝ) {l : Filter ξ} [NeBot l] (v : n → ℝ)
    (hx : ∀ k, A *ᵥ x k = b ∧ ∀ i, 0 < x k i)
    (hAxbar : A *ᵥ xbar = b) (hxbar : 0 ≤ xbar)
    (hfit : ∃ ybar : m → ℝ, ∀ i, 0 < xbar i → (Aᵀ *ᵥ ybar) i = c i)
    (hdecrease : ∀ k, c ⬝ᵥ (x k - xbar) ≠ 0)
    (hlim : Tendsto x l (𝓝 xbar))
    (hres : Tendsto (fun k => normalizedAffineScalingResidual A c (x k) xbar) l (𝓝 v)) :
    (∀ i, 0 < xbar i → v i = 0) ∧ ∑ i ∈ Finset.univ.filter (fun i => xbar i = 0), v i = 1 := by
  classical
  obtain ⟨ybar, hybar⟩ := hfit
  let y : ξ → m → ℝ := fun k => affineScalingDual A c (x k)
  let s : ξ → n → ℝ := fun k => c - Aᵀ *ᵥ y k
  let p : ξ → n → ℝ := fun k => affineScalingResidual A c (x k)
  let h : ξ → ℝ := fun k => c ⬝ᵥ (x k - xbar)
  let z : ξ → n → ℝ := fun k => normalizedAffineScalingResidual A c (x k) xbar
  let I := {i : n // 0 < xbar i}
  let B : Matrix I m ℝ := Aᵀ.submatrix Subtype.val id
  let vI : I → ℝ := fun i => v i / xbar i
  have hp (k : ξ) (i : n) : p k i = x k i * s k i := by
    simp only [p, affineScalingResidual, mulVec_diagonal, y, s]
  have hz (k : ξ) (i : n) : z k i = p k i / h k := rfl
  have hfitLim : Tendsto (fun k => B *ᵥ ((h k)⁻¹ • (ybar - y k))) l (𝓝 vI) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hquot := ((tendsto_pi_nhds.mp hres i.1).div (tendsto_pi_nhds.mp hlim i.1) i.2.ne')
    change Tendsto (fun k => z k i / x k i) l (𝓝 (vI i)) at hquot
    convert hquot using 1
    ext k
    change ((Aᵀ *ᵥ ((h k)⁻¹ • (ybar - y k))) i.1) = z k i / x k i
    rw [mulVec_smul, mulVec_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hybar i.1 i.2,
      hz, hp]
    change (h k)⁻¹ * (s k i) = (x k i * (s k i)) / h k / x k i
    field_simp [((hx k).2 i.1).ne', hdecrease k]
  have hvI : vI ∈ LinearMap.range B.mulVecLin :=
    (LinearMap.range B.mulVecLin).isClosed_of_finiteDimensional.mem_of_tendsto hfitLim
      (Eventually.of_forall fun k => ⟨(h k)⁻¹ • (ybar - y k), rfl⟩)
  obtain ⟨w, hw⟩ := hvI
  have hw_coord (i : n) (hi : 0 < xbar i) : (Aᵀ *ᵥ w) i = v i / xbar i :=
    congrFun hw (⟨i, hi⟩ : I)
  have hlimprod : Tendsto (fun k i => x k i * z k i) l (𝓝 (fun i => xbar i * v i)) :=
    tendsto_pi_nhds.mpr fun i =>
      ((tendsto_pi_nhds.mp hlim i).mul (tendsto_pi_nhds.mp hres i))
  have hkerStep (k : ξ) : A *ᵥ (fun i => x k i * z k i) = 0 := by
    have hvec : (fun i => x k i * z k i) = (h k)⁻¹ • affineScalingDirection A c (x k) := by
      ext i
      simp only [hz, Pi.smul_apply, smul_eq_mul, affineScalingDirection, mulVec_diagonal, p]
      ring
    rw [hvec, mulVec_smul, affineScalingDirection_mulVec_eq_zero, smul_zero]
  have hker : A *ᵥ (fun i => xbar i * v i) = 0 := by
    have hmap := A.mulVecLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hlimprod
    change Tendsto (fun k => A *ᵥ (fun i => x k i * z k i)) l
      (𝓝 (A *ᵥ (fun i => xbar i * v i))) at hmap
    exact tendsto_nhds_unique hmap (by simpa only [hkerStep] using tendsto_const_nhds)
  have hinner : (Aᵀ *ᵥ w) ⬝ᵥ (fun i => xbar i * v i) = 0 := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec, hker, dotProduct_zero]
  have hnonneg (i : n) : 0 ≤ (Aᵀ *ᵥ w) i * (xbar i * v i) := by
    by_cases hi : 0 < xbar i
    · rw [hw_coord i hi]
      have he : v i / xbar i * (xbar i * v i) = v i ^ 2 := by
        field_simp [hi.ne']
      rw [he]
      exact sq_nonneg _
    · have hzbar : xbar i = 0 := le_antisymm (le_of_not_gt hi) (hxbar i)
      simp [hzbar]
  have hzero (i : n) (hi : 0 < xbar i) : v i = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hinner i
      (Finset.mem_univ i)
    rw [hw_coord i hi] at hh
    have he : v i / xbar i * (xbar i * v i) = v i ^ 2 := by
      field_simp [hi.ne']
    exact sq_eq_zero_iff.mp (he ▸ hh)
  refine ⟨hzero, ?_⟩
  have hgapEq (k : ξ) : h k = s k ⬝ᵥ (x k - xbar) := by
    have hA : A *ᵥ (x k - xbar) = 0 := by rw [mulVec_sub, (hx k).1, hAxbar, sub_self]
    dsimp [h, s]
    rw [sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y k), dotProduct_transpose_mulVec, hA,
      dotProduct_zero, sub_zero]
  have hnormsum (k : ξ) : (∑ i, z k i * ((x k i - xbar i) / x k i)) = 1 := by
    have he (i : n) : z k i * ((x k i - xbar i) / x k i) =
        (s k i * (x k i - xbar i)) / h k := by
      rw [hz, hp]
      field_simp [((hx k).2 i).ne', hdecrease k]
    simp_rw [he]
    rw [← Finset.sum_div]
    change (s k ⬝ᵥ (x k - xbar)) / h k = 1
    rw [← hgapEq k, div_self (hdecrease k)]
  have hlimitCoord (i : n) : Tendsto (fun k => z k i * ((x k i - xbar i) / x k i))
      l (𝓝 (if xbar i = 0 then v i else 0)) := by
    by_cases hi : xbar i = 0
    · have hunit (k : ξ) : (x k i - xbar i) / x k i = 1 := by
        rw [hi, sub_zero, div_self ((hx k).2 i).ne']
      simpa only [ite_eq_left hi, hunit, mul_one]
        using (show Tendsto (fun k => z k i) l (𝓝 (v i)) from tendsto_pi_nhds.mp hres i)
    · have hquot := (((tendsto_pi_nhds.mp hlim i).sub_const (xbar i)).div
          (tendsto_pi_nhds.mp hlim i) hi)
      have hh := (tendsto_pi_nhds.mp hres i).mul hquot
      simpa only [hi, ite_false, sub_self, zero_div, mul_zero, Pi.div_def, Pi.mul_def] using hh
  have hsumLim := tendsto_finsetSum Finset.univ (fun i _ => hlimitCoord i)
  have hconstant : Tendsto (fun _ : ξ => (1 : ℝ)) l
      (𝓝 (∑ i, if xbar i = 0 then v i else 0)) := by
    convert hsumLim using 1
    ext k
    exact (hnormsum k).symm
  rw [Finset.sum_filter]
  exact tendsto_nhds_unique hconstant tendsto_const_nhds


/-- Positive normalized residuals on the zero support permit a strictly complementary
certificate. Correct the multiplier on the positive support using a fixed pseudoinverse. -/
theorem exists_strictlyComplementary_slack_of_normalizedResidual_positive
    {m n ξ : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (c xbar : n → ℝ) (x : ξ → n → ℝ)
    {l : Filter ξ} [NeBot l] (v : n → ℝ) {M : ℝ} (hM : 0 < M)
    (hx : ∀ k i, 0 < x k i)
    (hfit : ∃ ybar : m → ℝ, ∀ i, 0 < xbar i → (Aᵀ *ᵥ ybar) i = c i)
    (hpositive : ∀ k, 0 < c ⬝ᵥ (x k - xbar))
    (hbound : ∀ k i, xbar i = 0 → x k i ≤ M * (c ⬝ᵥ (x k - xbar)))
    (hlim : Tendsto x l (𝓝 xbar))
    (hres : Tendsto (fun k i =>
      affineScalingResidual A c (x k) i / (c ⬝ᵥ (x k - xbar))) l (𝓝 v))
    (hv : ∀ i, xbar i = 0 → 0 < v i) :
    ∃ y : m → ℝ,
      (∀ i, 0 < xbar i → (Aᵀ *ᵥ y) i = c i) ∧
      (∀ i, xbar i = 0 → (Aᵀ *ᵥ y) i < c i) := by
  classical
  obtain ⟨ybar, hybar⟩ := hfit
  let y : ξ → m → ℝ := fun k => affineScalingDual A c (x k)
  let s : ξ → n → ℝ := fun k => c - Aᵀ *ᵥ y k
  let p : ξ → n → ℝ := fun k => affineScalingResidual A c (x k)
  let h : ξ → ℝ := fun k => c ⬝ᵥ (x k - xbar)
  let I := {i : n // 0 < xbar i}
  let B : Matrix I m ℝ := Aᵀ.submatrix Subtype.val id
  let r : ξ → I → ℝ := fun k i => s k i
  let u : ξ → m → ℝ := fun k => B.pinv *ᵥ r k
  let v' : ξ → n → ℝ := fun k i => p k i / h k
  have hp (k : ξ) (i : n) : p k i = x k i * s k i := by
    simp only [p, affineScalingResidual, mulVec_diagonal, s, y]
  have hgap : Tendsto h l (𝓝 0) := by
    have hc : Continuous (fun z : n → ℝ => c ⬝ᵥ (z - xbar)) := by
      simp only [dotProduct, Pi.sub_apply]
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul
        ((continuous_apply i).sub continuous_const))
    have hmap := hc.continuousAt.tendsto.comp hlim
    change Tendsto h l (𝓝 (c ⬝ᵥ (xbar - xbar))) at hmap
    simpa only [sub_self, dotProduct_zero] using hmap
  have hr : Tendsto r l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hs : Tendsto (fun k => h k * v' k i / x k i) l (𝓝 0) := by
      simpa only [Pi.div_def, Pi.mul_def, zero_mul, zero_div, v', p, h] using
        (hgap.mul (tendsto_pi_nhds.mp hres i.1)).div
          (tendsto_pi_nhds.mp hlim i.1) i.2.ne'
    convert hs using 1
    ext k
    change s k i = h k * (p k i / h k) / x k i
    rw [hp]
    have hn : h k ≠ 0 := (hpositive k).ne'
    field_simp [hn, (hx k i).ne']
  have hu : Tendsto u l (𝓝 0) := by
    have hm := B.pinv.mulVecLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hr
    change Tendsto u l (𝓝 (B.pinv.mulVecLin 0)) at hm
    simpa only [LinearMap.map_zero] using hm
  have hcorrection (k : ξ) : B *ᵥ u k = r k := by
    have he : r k = B *ᵥ (ybar - y k) := by
      ext i
      change c i - (Aᵀ *ᵥ y k) i = (Aᵀ *ᵥ (ybar - y k)) i
      rw [mulVec_sub, Pi.sub_apply, hybar i.1 i.2]
    dsimp only [u]
    rw [he]
    simpa only [← mulVec_mulVec] using
      congrArg (fun Q : Matrix I m ℝ => Q *ᵥ (ybar - y k)) B.mul_pinv_mul_self
  have hzero (k : ξ) (i : n) (hi : 0 < xbar i) : (Aᵀ *ᵥ (y k + u k)) i = c i := by
    have hci := congrFun (hcorrection k) (⟨i, hi⟩ : I)
    change (Aᵀ *ᵥ u k) i = c i - (Aᵀ *ᵥ y k) i at hci
    rw [mulVec_add, Pi.add_apply, hci, add_sub_cancel]
  have hsmall (i : n) : Tendsto (fun k => (Aᵀ *ᵥ u k) i) l (𝓝 0) := by
    have hm := Aᵀ.mulVecLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hu
    simpa only [LinearMap.map_zero, Function.comp_apply, Matrix.mulVecLin_apply, Pi.zero_apply]
      using tendsto_pi_nhds.mp hm i
  have hstrict (i : n) (hi : xbar i = 0) :
      ∀ᶠ k in l, (Aᵀ *ᵥ (y k + u k)) i < c i := by
    have hhalf : v i / 2 < v i := by linarith only [hv i hi]
    have heta : 0 < v i / (2 * M) := div_pos (hv i hi) (by positivity)
    filter_upwards [(tendsto_pi_nhds.mp hres i).eventually_const_lt hhalf,
      (hsmall i).eventually_lt_const heta] with k hlarge hsmallk
    have hboundk := hbound k i hi
    change x k i ≤ M * h k at hboundk
    change v i / 2 < p k i / h k at hlarge
    rw [hp, lt_div_iff₀ (hpositive k)] at hlarge
    have hslack : v i / (2 * M) < s k i := by
      have hscaled := mul_le_mul_of_nonneg_left hboundk heta.le
      have hrewrite : (v i / (2 * M)) * (M * h k) = (v i / 2) * h k := by
        field_simp [hM.ne']
      rw [hrewrite] at hscaled
      exact lt_of_mul_lt_mul_right
        (hscaled.trans_lt (by simpa only [mul_comm (x k i)] using hlarge)) (hx k i).le
    change v i / (2 * M) < c i - (Aᵀ *ᵥ y k) i at hslack
    rw [mulVec_add, Pi.add_apply]
    linarith
  let Z := {i : n // xbar i = 0}
  have hstrict' : ∀ᶠ k in l, ∀ (i : Z), (Aᵀ *ᵥ (y k + u k)) i < c i :=
    eventually_all.mpr (fun i => hstrict i.1 i.2)
  obtain ⟨k, hk⟩ := hstrict'.exists
  exact ⟨y k + u k, hzero k, fun i hi => hk ⟨i, hi⟩⟩

end InteriorPoint
