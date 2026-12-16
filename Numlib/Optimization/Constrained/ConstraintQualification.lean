/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.VariationalInequality

/-!
# Mangasarian–Fromovitz and linear independence constraint qualifications

The strict Mangasarian–Fromovitz qualification separates the gradients into a block
that is required to be independent and a block that must admit a strict descent
direction tangent to the first block. The zero inequality multiplier gives the
ordinary Mangasarian–Fromovitz qualification.
-/

open Set InnerProductSpace ConvexAnalysis Filter
open scoped BigOperators Topology NNReal

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

/-- For a family divided into free and sign-constrained indices, the free vectors are
linearly independent and admit a common orthogonal vector pairing negatively with all
sign-constrained vectors exactly when the homogeneous mixed multiplier system is trivial. -/
theorem linearIndepOn_and_exists_inner_lt_iff (a : ι → E) (s : Set ι) :
    (LinearIndepOn ℝ a sᶜ ∧
      ∃ d : E, (∀ i ∉ s, inner ℝ d (a i) = 0) ∧ ∀ i ∈ s, inner ℝ d (a i) < 0) ↔
    ∀ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) → (∑ i, c i • a i) = 0 → ∀ i, c i = 0 := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
  have hcompl (i : (sᶜ : Set ι)) : (i : ι) ∉ s := i.2
  let b : ((sᶜ : Set ι) ⊕ (sᶜ : Set ι)) → E :=
    Sum.elim (fun i => a i.1) (fun i => -a i.1)
  have hmotzkin := alternative_linear_system_strict (B := innerₗ E)
    (fun i : s => a i.1) (fun _ => 0) b (fun _ => 0)
    ⟨0, fun j => by simp⟩
  have hsplit (c : ι → ℝ) :
      (∑ i : s, c i.1 • a i.1) + (∑ i : (sᶜ : Set ι), c i.1 • a i.1) =
        ∑ i, c i • a i := Fintype.sum_subtype_add_sum_subtype (· ∈ s) (fun i => c i • a i)
  constructor
  · rintro ⟨hind, d, hz, hneg⟩ c hn hc
    have hp := congrArg (fun v => inner ℝ d v) hc
    simp only [← hsplit, inner_add_right, inner_sum, inner_zero_right,
      real_inner_smul_right] at hp
    have hfree : ∑ i : (sᶜ : Set ι), c i.1 * inner ℝ d (a i.1) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz i.1 i.2, mul_zero]
    rw [hfree, add_zero] at hp
    have hs (i : s) : c i.1 = 0 := by
      by_contra hne
      have hlt : (∑ i : s, c i.1 * inner ℝ d (a i.1)) < ∑ _i : s, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hn j.1 j.2) (hneg j.1 j.2).le)
          ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hn i.1 i.2) (Ne.symm hne))
            (hneg i.1 i.2)⟩
      simp only [hp, Finset.sum_const_zero, lt_irrefl] at hlt
    have hsum : (∑ i : (sᶜ : Set ι), c i.1 • a i.1) = 0 := by
      rw [← hsplit] at hc
      have hs' : ∑ i : s, c i.1 • a i.1 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hs i, zero_smul]
      rwa [hs', zero_add] at hc
    have hu := Fintype.linearIndependent_iff.mp hind (fun i => c i.1) hsum
    exact fun i => if hi : i ∈ s then hs ⟨i, hi⟩ else hu ⟨i, hi⟩
  · intro h
    constructor
    · apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      let c' : ι → ℝ := fun j => if hj : j ∈ s then 0 else c ⟨j, hj⟩
      have hn (j : ι) (hj : j ∈ s) : 0 ≤ c' j := by simp [c', hj]
      have hs : ∑ j, c' j • a j = 0 := by
        rw [← hsplit]
        simp [c', hcompl, hc]
      simpa [c', hcompl] using h c' hn hs i.1
    · obtain ⟨d, hd, hf⟩ := hmotzkin.mpr (by
        rintro ⟨c, μ, hc, _, ⟨i, hi⟩, hsum, _⟩
        let r : ι → ℝ := fun j =>
          if hj : j ∈ s then c ⟨j, hj⟩ else μ (.inl ⟨j, hj⟩) - μ (.inr ⟨j, hj⟩)
        have hrn (j : ι) (hj : j ∈ s) : 0 ≤ r j := by simpa [r, hj] using hc ⟨j, hj⟩
        have hr : ∑ j, r j • a j = 0 := by
          rw [← hsplit]
          simp only [Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, smul_neg,
            Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← sub_smul] at hsum
          simpa [r, hcompl] using hsum
        exact hi (by simpa [r, i.property] using h r hrn hr i.1))
      refine ⟨d, fun i hi => ?_, fun i hi => hd ⟨i, hi⟩⟩
      have hle := hf (.inl ⟨i, hi⟩)
      have hge := hf (.inr ⟨i, hi⟩)
      change inner ℝ d (a i) ≤ 0 at hle
      change inner ℝ d (-a i) ≤ 0 at hge
      rw [inner_neg_right, neg_nonpos] at hge
      exact le_antisymm hle hge

variable [CompleteSpace E]

/-- The gradients in the linearization, indexed by equalities and active inequalities. -/
noncomputable def activeGradientFamily (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) :
    ι ⊕ activeSet g x → E :=
  Sum.elim (fun j => gradient (h j) x) (fun i => gradient (g i.1) x)

/-- Among equality and active inequality indices, only the active inequalities with zero
multiplier require a nonnegative multiplier perturbation. -/
def zeroMultiplierIndices {g : κ → E → ℝ} {x : E} (lam : κ → ℝ) :
    Set (ι ⊕ activeSet g x) :=
  {i | match i with | .inl _ => False | .inr j => lam j.1 = 0}

/-- The strict Mangasarian–Fromovitz condition at a feasible point and a complementary
inequality multiplier. It requires independence of the equality gradients and the
positive-multiplier active gradients, and strict descent for the remaining active gradients
along a direction orthogonal to the independent gradients. -/
def IsSMFCQPoint (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) (lam : κ → ℝ) : Prop :=
  x ∈ feasible h g ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
    LinearIndepOn ℝ (activeGradientFamily h g x) (zeroMultiplierIndices lam)ᶜ ∧
    ∃ d : E, (∀ i ∉ zeroMultiplierIndices lam, inner ℝ d (activeGradientFamily h g x i) = 0) ∧
      ∀ i ∈ zeroMultiplierIndices lam, inner ℝ d (activeGradientFamily h g x i) < 0

/-- The Mangasarian–Fromovitz condition has only the equality gradients in the independent
block and requires strict descent for every active inequality. -/
abbrev IsMFCQPoint (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) : Prop :=
  IsSMFCQPoint h g x 0

/-- The linear independence constraint qualification requires independence of all equality
and active inequality gradients at the feasible point. -/
def IsLICQPoint (h : ι → E → ℝ) (g : κ → E → ℝ) (x : E) : Prop :=
  x ∈ feasible h g ∧ LinearIndependent ℝ (activeGradientFamily h g x)

omit [Fintype κ] in
/-- The multiplier characterization of the strict Mangasarian–Fromovitz condition. -/
theorem isSMFCQPoint_iff {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} {lam : κ → ℝ}
    [Fintype (activeSet g x)] (hx : x ∈ feasible h g) (hn : ∀ i, 0 ≤ lam i)
    (hc : ∀ i, lam i * g i x = 0) :
    IsSMFCQPoint h g x lam ↔
      ∀ (c : ι ⊕ activeSet g x → ℝ), (∀ i ∈ zeroMultiplierIndices lam, 0 ≤ c i) →
        (∑ i, c i • activeGradientFamily h g x i) = 0 → ∀ i, c i = 0 := by
  classical
  have h := linearIndepOn_and_exists_inner_lt_iff (activeGradientFamily h g x)
    (zeroMultiplierIndices lam)
  exact ⟨fun hp => h.mp hp.2.2.2, fun hp => ⟨hx, hn, hc, h.mpr hp⟩⟩

omit [Fintype ι] [Fintype κ] in
/-- Strict Mangasarian–Fromovitz implies Mangasarian–Fromovitz. -/
theorem IsSMFCQPoint.isMFCQPoint [Finite ι] [Finite κ]
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} {lam : κ → ℝ}
    (hq : IsSMFCQPoint h g x lam) : IsMFCQPoint h g x := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (activeSet g x)
  have hx := hq.1
  apply (isSMFCQPoint_iff hx (lam := 0) (by simp) (by simp)).mpr
  intro c hc hs
  apply (isSMFCQPoint_iff hx hq.2.1 hq.2.2.1).mp hq c _ hs
  rintro (i | i) hi
  · exact hi.elim
  · exact hc (.inr i) rfl

/-- Under strict Mangasarian–Fromovitz at a KKT multiplier, every other KKT multiplier
coincides with it. Conversely, a nonzero homogeneous multiplier direction gives a distinct
KKT multiplier for a sufficiently small positive step. -/
theorem isSMFCQPoint_iff_kktMultiplierSet_eq_singleton
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    {μ : ι → ℝ} {lam : κ → ℝ} (hk : IsVIKKTPoint F h g x μ lam) :
    IsSMFCQPoint h g x lam ↔
      {p : (ι → ℝ) × (κ → ℝ) | IsVIKKTPoint F h g x p.1 p.2} = {(μ, lam)} := by
  classical
  let := Fintype.ofFinite (activeSet g x)
  rw [isSMFCQPoint_iff hk.mem_feasible hk.nonneg hk.complementary, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun hqual => ⟨hk, ?_⟩, fun ⟨_, huniq⟩ c hc hsum => ?_⟩
  · rintro ⟨μ', lam'⟩ hk'
    have hk' : IsVIKKTPoint F h g x μ' lam' := hk'
    let c : ι ⊕ activeSet g x → ℝ :=
      Sum.elim (fun i => μ' i - μ i) (fun j => lam' j - lam j)
    have hn : ∀ i ∈ zeroMultiplierIndices lam, 0 ≤ c i := by
      rintro (i | j) hi
      · exact hi.elim
      · change lam j = 0 at hi
        simpa [c, hi] using hk'.nonneg j
    have hzero : ∑ i, c i • activeGradientFamily h g x i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [c, activeGradientFamily, Sum.elim_inl, Sum.elim_inr]
      rw [← sum_eq_sum_activeSet (F := fun j => (lam' j - lam j) • gradient (g j) x)
        (fun j hj => by rw [hk'.eq_zero_of_notMem_activeSet hj, hk.eq_zero_of_notMem_activeSet hj,
          sub_self, zero_smul])]
      have hdiff := congrArg₂ (· - ·) (isVIKKTPoint_iff.mp hk').2.1 (isVIKKTPoint_iff.mp hk).2.1
      simp only [sub_zero] at hdiff
      rw [← hdiff]
      simp only [vectorLagrangian, sub_smul, Finset.sum_sub_distrib]
      abel
    have hz := hqual c hn hzero
    refine Prod.ext (funext fun i => sub_eq_zero.mp (hz (.inl i))) (funext fun j => ?_)
    by_cases hj : j ∈ activeSet g x
    · exact sub_eq_zero.mp (hz (.inr ⟨j, hj⟩))
    · change lam' j = lam j
      rw [hk'.eq_zero_of_notMem_activeSet hj, hk.eq_zero_of_notMem_activeSet hj]
  · let dμ : ι → ℝ := fun i => c (.inl i)
    let dlam : κ → ℝ := Function.extend Subtype.val (fun j : activeSet g x => c (.inr j)) 0
    have dlam_act (j : activeSet g x) : dlam j = c (.inr j) :=
      Subtype.val_injective.extend_apply _ _ j
    have dlam_inact (j : κ) (hj : j ∉ activeSet g x) : dlam j = 0 := by
      unfold dlam
      rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨j', hj'⟩, rfl⟩; exact hj hj')]
      rfl
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 ≤ lam j + t * dlam j := by
      apply eventually_all.mpr
      intro j
      by_cases hj : lam j = 0
      · have hd : 0 ≤ dlam j := by
          by_cases hj' : j ∈ activeSet g x
          · rw [dlam_act ⟨j, hj'⟩]
            exact hc (.inr ⟨j, hj'⟩) hj
          · rw [dlam_inact j hj']
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hj, zero_add]
        exact mul_nonneg (le_of_lt ht) hd
      · have ht : ContinuousAt (fun t : ℝ => lam j + t * dlam j) 0 := by fun_prop
        have hpos : 0 < lam j + 0 * dlam j := by
          simpa using lt_of_le_of_ne (hk.nonneg j) (Ne.symm hj)
        exact ((continuousAt_const.eventually_lt ht hpos).filter_mono nhdsWithin_le_nhds).mono
          fun _ ht' => ht'.le
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htn⟩ := (hpos.and hevent).exists
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hzero : (∑ i, dμ i • gradient (h i) x) + ∑ j, dlam j • gradient (g j) x = 0 := by
      rw [sum_extend_activeSet_smul]
      simpa only [Fintype.sum_sum_type, activeGradientFamily, Sum.elim_inl, Sum.elim_inr, dμ]
        using hsum
    have hk' : IsVIKKTPoint F h g x (μ + t • dμ) (lam + t • dlam) := by
      refine isVIKKTPoint_iff.mpr ⟨hk.mem_feasible, ?_, htn, fun j => ?_⟩
      · have hstationary := (isVIKKTPoint_iff.mp hk).2.1
        have hdir := congrArg (fun z => t • z) hzero
        simp only [smul_add, smul_zero, Finset.smul_sum, smul_smul] at hdir
        simp only [vectorLagrangian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib] at hstationary ⊢
        calc
          _ = (F x + ∑ i, μ i • gradient (h i) x) + (∑ j, lam j • gradient (g j) x) +
              ((∑ i, (t * dμ i) • gradient (h i) x) + ∑ j, (t * dlam j) • gradient (g j) x) := by
                abel
          _ = 0 := by rw [hstationary, hdir, add_zero]
      · by_cases hj : j ∈ activeSet g x
        · rw [mem_activeSet.mp hj, mul_zero]
        · simp [hk.eq_zero_of_notMem_activeSet hj, dlam_inact j hj]
    have heq := huniq (μ + t • dμ, lam + t • dlam) hk'
    rintro (i | j)
    · have h := congrFun (congrArg Prod.fst heq) i
      change μ i + t * c (.inl i) = μ i at h
      exact (mul_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))).resolve_left ht0
    · have h := congrFun (congrArg Prod.snd heq) j.1
      change lam j + t * dlam j = lam j at h
      rw [dlam_act j] at h
      exact (mul_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))).resolve_left ht0

omit [Fintype ι] [Fintype κ] [FiniteDimensional ℝ E] in
/-- The ordinary Mangasarian–Fromovitz condition states independence of the equality
gradients and the existence of a direction in their common kernel with negative
active inequality derivatives. -/
theorem isMFCQPoint_iff_direction
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} :
    IsMFCQPoint h g x ↔ x ∈ feasible h g ∧
      LinearIndependent ℝ (fun i => fderiv ℝ (h i) x) ∧
      ∃ d : E, (∀ i, fderiv ℝ (h i) x d = 0) ∧
        ∀ j ∈ activeSet g x, fderiv ℝ (g j) x d < 0 := by
  let free := ((zeroMultiplierIndices (ι := ι) (g := g) (x := x) (0 : κ → ℝ))ᶜ :
    Set (ι ⊕ activeSet g x))
  let freeEquiv : ι ≃ free :=
    { toFun := fun i => ⟨.inl i, fun hi => hi⟩
      invFun := fun ⟨i, hi⟩ => match i with
        | .inl j => j
        | .inr _ => False.elim (hi rfl)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i | j, hj⟩
        · rfl
        · exact (hj rfl).elim }
  have hlin : LinearIndepOn ℝ (activeGradientFamily h g x) free ↔
      LinearIndependent ℝ (fun i => fderiv ℝ (h i) x) := by
    have hre (j : free) : gradient (h (freeEquiv.symm j)) x = activeGradientFamily h g x j.1 := by
      obtain ⟨i, rfl⟩ := freeEquiv.surjective j
      rw [Equiv.symm_apply_apply]
      rfl
    have hf : LinearIndepOn ℝ (activeGradientFamily h g x) free ↔
        LinearIndependent ℝ (fun i => gradient (h i) x) := by
      refine ⟨fun hl => hl.comp freeEquiv freeEquiv.injective, fun hl => ?_⟩
      change LinearIndependent ℝ (fun j : free => activeGradientFamily h g x j.1)
      simpa only [Function.comp_def, hre] using hl.comp freeEquiv.symm freeEquiv.symm.injective
    rw [hf]
    let e := (toDual ℝ E).toLinearEquiv
    have he : e.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
    have hl := (e.toLinearMap.linearIndependent_iff he (v := fun i => gradient (h i) x)).symm
    change LinearIndependent ℝ (fun i => gradient (h i) x) ↔
      LinearIndependent ℝ (fun i => toDual ℝ E (gradient (h i) x)) at hl
    simpa only [toDual_gradient] using hl
  have hp (f : E → ℝ) (d : E) : inner ℝ d (gradient f x) = fderiv ℝ f x d := by
    rw [real_inner_comm, inner_gradient_left]
  simp only [IsMFCQPoint, IsSMFCQPoint, Pi.zero_apply, le_refl, zero_mul, forall_true_iff, true_and]
  rw [show (zeroMultiplierIndices (ι := ι) (g := g) (x := x) (0 : κ → ℝ))ᶜ = free by rfl, hlin]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, he, hg⟩
    exact ⟨d, fun i => (hp (h i) d).symm.trans (he (.inl i) (fun hi => hi)),
      fun j hj => (hp (g j) d) ▸ hg (.inr ⟨j, hj⟩) rfl⟩
  · rintro ⟨d, he, hg⟩
    refine ⟨d, ?_, ?_⟩
    · rintro (i | j) hmem
      · exact (hp (h i) d).trans (he i)
      · exact (hmem rfl).elim
    · rintro (i | j) hmem
      · exact hmem.elim
      · exact (hp (g j) d).symm ▸ hg j j.2

omit [Fintype ι] [Fintype κ] [FiniteDimensional ℝ E] in
/-- When the equality gradients are independent, a direction tangent to the equality
constraints and strictly decreasing every active inequality is the velocity of an
equality-preserving arc with all inequalities strict for small positive parameters. -/
theorem exists_strict_feasible_arc [Finite ι] [Finite κ]
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x d : E} (hx : x ∈ feasible h g)
    (hh : ∀ i, HasStrictFDerivAt (h i) (fderiv ℝ (h i) x) x)
    (hg : ∀ j, DifferentiableAt ℝ (g j) x)
    (hind : LinearIndependent ℝ (fun i => fderiv ℝ (h i) x))
    (he : ∀ i, fderiv ℝ (h i) x d = 0)
    (hd : ∀ j ∈ activeSet g x, fderiv ℝ (g j) x d < 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, h i (γ t) = 0) ∧ ∀ j, g j (γ t) < 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨γ, hγ0, hγ, hhγ⟩ := exists_hasDerivAt_of_hasStrictFDerivAt_of_range_eq_top
    (hasStrictFDerivAt_pi.mpr hh) hind.range_pi_eq_top d
  have hhγ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, h i (γ t) = 0 := by
    filter_upwards [hhγ.filter_mono nhdsWithin_le_nhds] with t ht i
    have hti := congrFun ht i
    simpa only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.pi_apply, hx.1 i,
      he i, smul_zero, add_zero] using hti
  have hgγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, g j (γ t) < 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hact : j ∈ activeSet g x
    · have hder' : HasDerivAt (fun t => g j (γ t)) (fderiv ℝ (g j) x d) 0 := by
        have houter : HasFDerivAt (g j) (fderiv ℝ (g j) x) (γ 0) := by
          rw [hγ0]
          exact (hg j).hasFDerivAt
        exact houter.comp_hasDerivAt 0 hγ
      filter_upwards [hder'.tendsto_slope_zero_right.eventually_lt_const (hd j hact),
        self_mem_nhdsWithin] with t ht ht0
      rw [zero_add, hγ0, mem_activeSet.mp hact, sub_zero, smul_eq_mul] at ht
      exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt ht0))
    · have hlim : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ hγ.continuousAt.tendsto
      refine (((hg j).continuousAt.tendsto.comp hlim).eventually_lt_const ?_).filter_mono
        nhdsWithin_le_nhds
      exact lt_of_le_of_ne (hx.2 j) hact
  exact ⟨γ, hγ0, hγ, hhγ'.and hgγ⟩

omit [Fintype ι] [Fintype κ] [FiniteDimensional ℝ E] in
/-- Mangasarian–Fromovitz implies Abadie's constraint qualification. Every strictly
feasible linearized direction has an arc. A weakly feasible linearized direction is
obtained as a limit by adding small positive multiples of an MFCQ direction. -/
theorem IsMFCQPoint.isAbadiePoint [Finite ι] [Finite κ]
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} (hq : IsMFCQPoint h g x)
    (hh : ∀ i, HasStrictFDerivAt (h i) (fderiv ℝ (h i) x) x)
    (hg : ∀ j, DifferentiableAt ℝ (g j) x) :
    IsAbadiePoint h (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x := by
  obtain ⟨hx, hind, v, hve, hvg⟩ := isMFCQPoint_iff_direction.mp hq
  apply (isAbadiePoint_iff_linearizationCone_subset hx (fun i => (hh i).hasFDerivAt)
    (fun j => (hg j).hasFDerivAt)).mpr
  intro d hd
  obtain ⟨hde, hdg⟩ := mem_linearizationCone_iff.mp hd
  have hstrict {w : E} (he : ∀ i, fderiv ℝ (h i) x w = 0)
      (ht : ∀ j ∈ activeSet g x, fderiv ℝ (g j) x w < 0) :
        w ∈ posTangentConeAt (feasible h g) x := by
    obtain ⟨γ, hγ0, hγ, hfeas⟩ := exists_strict_feasible_arc hx hh hg hind he ht
    have hd0 : Tendsto (fun t => γ t - x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).sub_const x
      rwa [hγ0, sub_self] at this
    refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹)
      (fun t => γ t - x) hd0 (hfeas.mono fun t ht => ?_) ?_
    · have ht' : γ t ∈ feasible h g := ⟨ht.1, fun j => (ht.2 j).le⟩
      simpa using ht'
    · have hslope := hγ.tendsto_slope_zero_right
      simp only [zero_add, hγ0] at hslope
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (le_of_lt ht))]
  have hclosed : IsClosed (posTangentConeAt (feasible h g) x) := by
    change IsClosed (tangentConeAt ℝ≥0 (feasible h g) x)
    rw [tangentConeAt_eq_biInter_closure]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure
  have hlim : Tendsto (fun t : ℝ => d + t • v) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hcont : Continuous (fun t : ℝ => d + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (hcont.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))).tendsto
  apply hclosed.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine hstrict (fun i => ?_) (fun j hj => ?_)
  · rw [map_add, map_smul, hde i, hve i, smul_zero, add_zero]
  · rw [map_add, map_smul, smul_eq_mul]
    exact add_neg_of_nonpos_of_neg (hdg j hj) (mul_neg_of_pos_of_neg ht (hvg j hj))

omit [Fintype ι] [Fintype κ] in
/-- At a feasible point with affine equalities and convex differentiable inequalities,
Mangasarian–Fromovitz is equivalent to independence of the equality derivatives together
with a strict Slater point satisfying all the equalities. -/
theorem isMFCQPoint_affine_iff [Finite ι] [Finite κ]
    {a : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ} {x : E}
    (hx : x ∈ feasible (fun i => a i) g) (hc : ∀ j, ConvexOn ℝ univ (g j))
    (hg : ∀ j, Differentiable ℝ (g j)) :
    IsMFCQPoint (fun i => a i) g x ↔
      LinearIndependent ℝ (fun i => (a i).linear.toContinuousLinearMap) ∧
        ∃ z : E, (∀ i, a i z = 0) ∧ ∀ j, g j z < 0 := by
  have he (i : ι) : fderiv ℝ (fun y => a i y) x = (a i).linear.toContinuousLinearMap :=
    ((a i).hasFDerivAt_of_finiteDimensional x).fderiv
  rw [isMFCQPoint_iff_direction]
  constructor
  · rintro ⟨_, hi, d, hde, hdg⟩
    have hdiff (i : ι) : HasStrictFDerivAt (fun y => a i y) (fderiv ℝ (fun y => a i y) x) x := by
      rw [he]
      have ha := ((a i).linear.toContinuousLinearMap.hasStrictFDerivAt (x := x)).add_const (a i 0)
      refine ha.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      have hy := congrFun (AffineMap.decomp (a i)) y
      change (a i).linear y + a i 0 = a i y
      exact hy.symm
    obtain ⟨γ, _, _, hγ⟩ := exists_strict_feasible_arc hx hdiff (fun j => hg j x) hi hde hdg
    exact ⟨by simpa only [← he] using hi, let ⟨t, ht⟩ := hγ.exists; ⟨γ t, ht⟩⟩
  · rintro ⟨hi, z, hze, hzg⟩
    refine ⟨hx, by simpa only [he] using hi, z - x, fun i => ?_, fun j hj => ?_⟩
    · rw [he]
      change (a i).linear (z - x) = 0
      have hxi : a i x = 0 := hx.1 i
      rw [← vsub_eq_sub, (a i).linear_apply_vsub, vsub_eq_sub, hze i, hxi, sub_zero]
    · have hg' := (hg j x).hasFDerivAt
      have hle := (hc j).add_lineDeriv_le (mem_univ x) (mem_univ z) (fun d => hg'.hasLineDerivAt d)
      rw [mem_activeSet.mp hj, zero_add] at hle
      exact hle.trans_lt (hzg j)

omit [Fintype ι] [Fintype κ] in
/-- Independence of the equality and active gradients implies the Mangasarian–Fromovitz
constraint qualification. -/
theorem IsLICQPoint.isMFCQPoint [Finite ι] [Finite κ]
    {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} (hL : IsLICQPoint h g x) :
    IsMFCQPoint h g x := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (activeSet g x)
  apply (isSMFCQPoint_iff hL.1 (lam := 0) (by simp) (by simp)).mpr
  exact fun c _ hc => Fintype.linearIndependent_iff.mp hL.2 c hc

end Constrained
