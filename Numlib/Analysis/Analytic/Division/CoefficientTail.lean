/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Bounded tail projection on absolutely summable coefficients
-/

open Function Set

namespace lp

variable {𝕜 ι κ E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The norm of an absolutely summable coefficient family is the sum of the norms
of its coefficients. -/
theorem norm_eq_tsum_norm_one {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    (f : lp V 1) :
    ‖f‖ = ∑' i, ‖f i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) f

private theorem memℓp_one_iff_summable_norm {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] {f : (i : ι) → V i} :
    Memℓp f 1 ↔ Summable fun i ↦ ‖f i‖ := by
  simpa using (memℓp_gen_iff (p := 1) (f := f) (by simp))

private theorem summable_norm_one (f : lp (fun _ : ι ↦ E) 1) :
    Summable fun i ↦ ‖f i‖ :=
  memℓp_one_iff_summable_norm.mp (lp.memℓp f)

/-- Restrict an absolutely summable coefficient family along an injective map of indices. -/
noncomputable def restrictByInjection (e : ι → κ) (he : Injective e) :
    lp (fun _ : κ ↦ E) 1 →L[𝕜] lp (fun _ : ι ↦ E) 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ f (e i),
        memℓp_one_iff_summable_norm.mpr ((summable_norm_one f).comp_injective he)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      simp only [one_mul, norm_eq_tsum_norm_one]
      change (∑' i, ‖f (e i)‖) ≤ ∑' i, ‖f i‖
      exact tsum_comp_le_tsum_of_inj (summable_norm_one f) (fun _ ↦ norm_nonneg _) he

/-- The coefficient read by restriction is the original coefficient at the injected index. -/
@[simp] theorem restrictByInjection_apply (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : κ ↦ E) 1) (i : ι) :
    restrictByInjection (𝕜 := 𝕜) e he f i = f (e i) :=
  rfl

/-- Restriction along an injection has operator norm at most one. -/
theorem norm_restrictByInjection_le_one (e : ι → κ) (he : Injective e) :
    ‖(restrictByInjection (𝕜 := 𝕜) (E := E) e he)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem norm_extend_eq (e : ι → κ) (he : Injective e) (f : ι → E) (i : κ) :
    ‖Function.extend e f 0 i‖ = Function.extend e (fun j ↦ ‖f j‖) 0 i := by
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
      Pi.zero_apply, Pi.zero_apply]
    exact (_root_.norm_zero : ‖(0 : E)‖ = 0)

private theorem summable_norm_extend (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : ι ↦ E) 1) : Summable fun i ↦ ‖Function.extend e f 0 i‖ := by
  have hzero (i : κ) (hi : i ∉ range e) : ‖Function.extend e f 0 i‖ = 0 := by
    rw [Function.extend_apply' _ _ _ hi]
    exact (_root_.norm_zero : ‖(0 : E)‖ = 0)
  refine (he.summable_iff hzero).mp ?_
  change Summable fun i ↦ ‖Function.extend e f 0 (e i)‖
  simpa only [he.extend_apply] using summable_norm_one f

private theorem norm_extend_coefficients (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : ι ↦ E) 1) : (∑' i, ‖Function.extend e f 0 i‖) = ‖f‖ := by
  simp only [norm_extend_eq e he, tsum_extend_zero he, norm_eq_tsum_norm_one]

/-- Extend an absolutely summable family along an injection by assigning zero outside its
image. This operation preserves the norm. -/
noncomputable def extendByInjection (e : ι → κ) (he : Injective e) :
    lp (fun _ : ι ↦ E) 1 →L[𝕜] lp (fun _ : κ ↦ E) 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Function.extend e f 0,
        memℓp_one_iff_summable_norm.mpr (summable_norm_extend e he f)⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext i
        change Function.extend e (⇑(f + g)) 0 i =
          Function.extend e f 0 i + Function.extend e g 0 i
        by_cases hi : i ∈ range e
        · obtain ⟨j, rfl⟩ := hi
          simp only [he.extend_apply, FunLike.coe_add, Pi.add_apply]
        · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
      map_smul' := by
        intro c f
        apply lp.ext
        funext i
        change Function.extend e (⇑(c • f)) 0 i = c • Function.extend e f 0 i
        by_cases hi : i ∈ range e
        · obtain ⟨j, rfl⟩ := hi
          simp only [he.extend_apply, FunLike.coe_smul, Pi.smul_apply]
        · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero] }
    1 fun f ↦ by
      simp only [one_mul, norm_eq_tsum_norm_one]
      exact (norm_extend_coefficients e he f).trans_le (norm_eq_tsum_norm_one f).le

/-- Extension by zero agrees with the original coefficients on the image. -/
@[simp] theorem extendByInjection_apply_image (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : ι ↦ E) 1) (i : ι) :
    extendByInjection (𝕜 := 𝕜) e he f (e i) = f i :=
  he.extend_apply _ _ _

/-- Extension by zero has zero coefficients outside the image. -/
theorem extendByInjection_apply_of_notMem_range (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : ι ↦ E) 1) {i : κ} (hi : i ∉ range e) :
    extendByInjection (𝕜 := 𝕜) e he f i = 0 :=
  Function.extend_apply' _ _ _ hi

/-- Extension by zero preserves the absolute coefficient norm. -/
@[simp] theorem norm_extendByInjection_apply (e : ι → κ) (he : Injective e)
    (f : lp (fun _ : ι ↦ E) 1) :
    ‖extendByInjection (𝕜 := 𝕜) e he f‖ = ‖f‖ := by
  rw [norm_eq_tsum_norm_one]
  exact norm_extend_coefficients e he f

/-- Restriction is a left inverse of extension by zero. -/
theorem restrictByInjection_comp_extendByInjection (e : ι → κ) (he : Injective e) :
    (restrictByInjection (𝕜 := 𝕜) (E := E) e he).comp (extendByInjection e he) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ E) 1) := by
  ext f i
  exact extendByInjection_apply_image (𝕜 := 𝕜) e he f i

private theorem degreeEmbedding_injective (d : ℕ) :
    Injective (fun p : ι × ℕ ↦ (p.1, p.2 + d)) :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)

/-- The tail coefficient map removes the first d positions of the distinguished index. -/
noncomputable def degreeTail (d : ℕ) :
    lp (fun _ : ι × ℕ ↦ E) 1 →L[𝕜] lp (fun _ : ι × ℕ ↦ E) 1 :=
  restrictByInjection _ (degreeEmbedding_injective d)

/-- The degree n tail coefficient comes from degree n+d. -/
@[simp] theorem degreeTail_apply (d : ℕ) (f : lp (fun _ : ι × ℕ ↦ E) 1) (i : ι) (n : ℕ) :
    degreeTail (𝕜 := 𝕜) d f (i, n) = f (i, n + d) :=
  rfl

/-- The degree tail projection has operator norm at most one. -/
theorem norm_degreeTail_le_one (d : ℕ) :
    ‖(degreeTail (𝕜 := 𝕜) (ι := ι) (E := E) d)‖ ≤ 1 :=
  norm_restrictByInjection_le_one _ _

/-- Raise the distinguished degree by d, filling lower coefficients by zero. -/
noncomputable def degreeShift (d : ℕ) :
    lp (fun _ : ι × ℕ ↦ E) 1 →L[𝕜] lp (fun _ : ι × ℕ ↦ E) 1 :=
  extendByInjection _ (degreeEmbedding_injective d)

/-- The degree shift is formal multiplication by the distinguished monomial. -/
theorem degreeShift_apply (d : ℕ) (f : lp (fun _ : ι × ℕ ↦ E) 1) (i : ι) (n : ℕ) :
    degreeShift (𝕜 := 𝕜) d f (i, n) = if d ≤ n then f (i, n - d) else 0 := by
  by_cases h : d ≤ n
  · have hn : n - d + d = n := Nat.sub_add_cancel h
    rw [ite_eq_left h]
    have he := extendByInjection_apply_image (𝕜 := 𝕜) _ (degreeEmbedding_injective d) f
      (i, n - d)
    change degreeShift d f (i, n - d + d) = f (i, n - d) at he
    rwa [hn] at he
  · rw [ite_eq_right h]
    apply extendByInjection_apply_of_notMem_range
    rintro ⟨⟨j, m⟩, he⟩
    have hdeg : m + d = n := (Prod.mk.inj he).2
    omega

/-- Dropping the first d distinguished coefficients undoes the degree shift. -/
theorem degreeTail_comp_degreeShift (d : ℕ) :
    (degreeTail (𝕜 := 𝕜) (ι := ι) (E := E) d).comp (degreeShift d) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι × ℕ ↦ E) 1) :=
  restrictByInjection_comp_extendByInjection _ _

/-- The kernel of the degree-tail map consists of coefficients supported below degree d. -/
theorem degreeTail_eq_zero_iff (d : ℕ) (f : lp (fun _ : ι × ℕ ↦ E) 1) :
    degreeTail (𝕜 := 𝕜) d f = 0 ↔ ∀ i n, d ≤ n → f (i, n) = 0 := by
  constructor
  · intro h i n hn
    have h' := congrArg (fun g : lp (fun _ : ι × ℕ ↦ E) 1 ↦ g (i, n - d)) h
    simpa only [degreeTail_apply, Nat.sub_add_cancel hn, FunLike.coe_zero, Pi.zero_apply] using h'
  · intro h
    apply lp.ext
    funext ⟨i, n⟩
    exact h i (n + d) (Nat.le_add_left d n)

end lp
