/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle

/-!
# Energy estimates for perturbations of a recursive V-cycle
-/

open LinearMap

namespace Multigrid

noncomputable section

section Energy

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A bound for a linear operator from one positive energy to another. -/
def EnergyOperatorBound (A : Module.End ℝ E) (B : Module.End ℝ F)
    (T : E →ₗ[ℝ] F) (c : ℝ) : Prop :=
  ∀ x, energyNorm B (T x) ≤ c * energyNorm A x

private theorem energyNorm_add_bound {B : Module.End ℝ F} (hB : B.IsSymmetricCoercive)
    (x y : F) : energyNorm B (x + y) ≤ energyNorm B x + energyNorm B y := by
  let e := WithEnergy.equiv B hB
  simpa only [← WithEnergy.norm_equiv B hB, map_add] using norm_add_le (e x) (e y)

private theorem EnergyOperatorBound.add {A : Module.End ℝ E} {B : Module.End ℝ F}
    {T S : E →ₗ[ℝ] F} {t s : ℝ} (hB : B.IsSymmetricCoercive)
    (hT : EnergyOperatorBound A B T t) (hS : EnergyOperatorBound A B S s) :
    EnergyOperatorBound A B (T + S) (t + s) := by
  intro x
  rw [LinearMap.add_apply, add_mul]
  exact (energyNorm_add_bound hB _ _).trans (add_le_add (hT x) (hS x))

private theorem EnergyOperatorBound.sub {A : Module.End ℝ E} {B : Module.End ℝ F}
    {T S : E →ₗ[ℝ] F} {t s : ℝ} (hB : B.IsSymmetricCoercive)
    (hT : EnergyOperatorBound A B T t) (hS : EnergyOperatorBound A B S s) :
    EnergyOperatorBound A B (T - S) (t + s) := by
  have hn : EnergyOperatorBound A B (-S) s := fun x => by
    simpa only [LinearMap.neg_apply, energyNorm_neg] using hS x
  rw [sub_eq_add_neg]
  exact hT.add hB hn

private theorem EnergyOperatorBound.comp {A : Module.End ℝ E} {B : Module.End ℝ F}
    {C : Module.End ℝ G} {T : F →ₗ[ℝ] G} {S : E →ₗ[ℝ] F} {t s : ℝ}
    (hT : EnergyOperatorBound B C T t) (hS : EnergyOperatorBound A B S s)
    (ht : 0 ≤ t) : EnergyOperatorBound A C (T.comp S) (t * s) := by
  intro x
  rw [LinearMap.comp_apply, mul_assoc]
  exact (hT _).trans (mul_le_mul_of_nonneg_left (hS _) ht)

private theorem EnergyOperatorBound.weaken {A : Module.End ℝ E} {B : Module.End ℝ F}
    {T : E →ₗ[ℝ] F} {c d : ℝ} (hT : EnergyOperatorBound A B T c) (h : c ≤ d) :
    EnergyOperatorBound A B T d :=
  fun x => (hT x).trans (mul_le_mul_of_nonneg_right h (energyNorm_nonneg _ _))

private theorem energyOperatorBound_one (A : Module.End ℝ E) : EnergyOperatorBound A A 1 1 :=
  fun x => by simp

private theorem perturbedCoarseMiddle {A : Module.End ℝ E} {B : Module.End ℝ F}
    (hA : A.IsSymmetricCoercive) (hB : B.IsSymmetricCoercive)
    (P : F →ₗ[ℝ] E) (R₀ R₁ : E →ₗ[ℝ] F) (E₀ E₁ : Module.End ℝ F)
    {d e : ℝ} (hd : 0 ≤ d)
    (hP : EnergyOperatorBound B A P 1) (hR : EnergyOperatorBound A B R₀ 1)
    (hR' : EnergyOperatorBound A B (R₁ - R₀) e)
    (h₀ : EnergyOperatorBound B B E₀ 1) (h₁ : EnergyOperatorBound B B E₁ 1)
    (hDiff : EnergyOperatorBound B B (E₁ - E₀) d) :
    let M₀ : Module.End ℝ E := 1 - P.comp ((1 - E₀).comp R₀)
    let M₁ : Module.End ℝ E := 1 - P.comp ((1 - E₁).comp R₁)
    EnergyOperatorBound A A M₀ 3 ∧ EnergyOperatorBound A A (M₁ - M₀) (d + 2 * e) := by
  intro M₀ M₁
  have hbase : EnergyOperatorBound A A M₀ (1 + 1 * ((1 + 1) * 1)) :=
    (energyOperatorBound_one A).sub hA (hP.comp
      (((energyOperatorBound_one B).sub hB h₀).comp hR (by norm_num)) zero_le_one)
  have hsplit : M₁ - M₀ =
      P.comp (((E₁ - E₀).comp R₀) + ((E₁ - 1).comp (R₁ - R₀))) := by
    ext1 x
    simp only [M₁, M₀, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      Module.End.one_apply, map_add, map_sub]
    abel
  have h₁' := (h₁.sub hB (energyOperatorBound_one B)).comp hR' (by norm_num)
  refine ⟨by norm_num at hbase ⊢; exact hbase, ?_⟩
  rw [hsplit]
  have h := hP.comp ((hDiff.comp hR hd).add hB h₁') zero_le_one
  convert h using 1; ring

private theorem perturbedSandwich {A : Module.End ℝ E} (hA : A.IsSymmetricCoercive)
    (S₀ S₁ M₀ M₁ : Module.End ℝ E) {d e : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hS : EnergyOperatorBound A A S₀ 1)
    (hS' : EnergyOperatorBound A A (S₁ - S₀) e)
    (hM : EnergyOperatorBound A A M₀ 3)
    (hM' : EnergyOperatorBound A A (M₁ - M₀) (d + 2 * e)) :
    EnergyOperatorBound A A (S₁ * M₁ * S₁ - S₀ * M₀ * S₀) (d + 20 * e) := by
  have hs : EnergyOperatorBound A A S₁ 2 := by
    have h := (hS'.add hA hS).weaken (show e + 1 ≤ 2 by linarith)
    simpa only [sub_add_cancel] using h
  have hm : EnergyOperatorBound A A M₁ 6 := by
    have h := (hM'.add hA hM).weaken (show d + 2 * e + 3 ≤ 6 by linarith)
    simpa only [sub_add_cancel] using h
  have hspl : S₁ * M₁ * S₁ - S₀ * M₀ * S₀ =
      (S₁ - S₀) * M₁ * S₁ + S₀ * M₁ * (S₁ - S₀) + S₀ * (M₁ - M₀) * S₀ := by
    noncomm_ring
  rw [hspl]
  have h₁ := (hS'.comp hm he).comp hs (by positivity)
  have h₂ := (hS.comp hm zero_le_one).comp hS' (by norm_num)
  have h₃ := (hS.comp hM' zero_le_one).comp hS (by positivity)
  convert (h₁.add hA h₂).add hA h₃ using 1; ring

end Energy

section Factorization

variable {Grid : ℕ → Type*} [∀ l, AddCommGroup (Grid l)] [∀ l, Module ℝ (Grid l)]

/-- One V-cycle with a single pre- and postsweep factors through the exact
restricted coarse solution and the recursively propagated coarse error. -/
theorem vCycleError_eq_coarseFactor
    (F B solve : ∀ l, Module.End ℝ (Grid l))
    (tr : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l))
    (hsolve : ∀ l, Function.RightInverse (solve l) (F l)) (l : ℕ) :
    let V := vCycleResponse F B B tr (fun _ => 1) (fun _ => 1) (fun _ => 1) (solve 0)
    let S := residualError (F (l + 1)) (B (l + 1))
    let R := (solve l).comp ((tr l).restrict.comp (F (l + 1)))
    let E := residualError (F l) (V l)
    residualError (F (l + 1)) (V (l + 1)) =
      S * (1 - (tr l).prolong.comp ((1 - E).comp R)) * S := by
  intro V S R E
  ext1 x
  have h := residualCorrection_error (F (l + 1)) (V (l + 1))
    (rfl : F (l + 1) x = F (l + 1) x) 0
  rw [show residualCorrection (F (l + 1)) (V (l + 1)) (F (l + 1) x) 0 =
    twoGridStep (F (l + 1)) (tr l) (V l) 1 (B (l + 1)) (B (l + 1)) 1 1
      (F (l + 1) x) 0 from residualCorrection_vCycleResponse_succ _ _ _ _ _ _ _ _ _ _ _,
    twoGridStep_error _ _ _ _ _ _ _ _ rfl, sub_zero] at h
  rw [← h]
  have hright (y : Grid l) : F l (solve l y) = y := hsolve l y
  simp only [pow_one, Module.End.mul_apply, residualError_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, Module.End.one_apply, TransferPair.coarseResponse_apply, one_smul,
    S, R, E, hright, sub_sub_cancel]

end Factorization

section Hierarchy

variable {Grid : ℕ → Type*} [∀ l, NormedAddCommGroup (Grid l)]
  [∀ l, InnerProductSpace ℝ (Grid l)]

/-- If local smoothing and exact coarse projection perturbations have
summable energy bounds, the full V-cycle error stays within twenty times
that budget of the reference error. There is one pre- and one postsweep
at each level and the coarsest systems are solved exactly. -/
theorem vCyclePerturbation_energyBound
    (A F B₀ B₁ solve₀ solve₁ : ∀ l, Module.End ℝ (Grid l))
    (tr : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l))
    (hA : ∀ l, (A l).IsSymmetricCoercive)
    (hsolve₀ : ∀ l, Function.LeftInverse (solve₀ l) (A l) ∧
      Function.RightInverse (solve₀ l) (A l))
    (hsolve₁ : ∀ l, Function.LeftInverse (solve₁ l) (F l) ∧
      Function.RightInverse (solve₁ l) (F l))
    (e d : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hd₀ : d 0 = 0) (he : ∀ l, 0 ≤ e l) (he' : ∀ l, e l ≤ 1)
    (hd : ∀ l, 0 ≤ d l) (hbudget : ∀ l, d l + 20 * e l ≤ d (l + 1))
    (hsmall : ∀ l, q + d l ≤ 1)
    (hP : ∀ l, EnergyOperatorBound (A l) (A (l + 1)) (tr l).prolong 1)
    (hR : ∀ l, EnergyOperatorBound (A (l + 1)) (A l)
      ((solve₀ l).comp ((tr l).restrict.comp (A (l + 1)))) 1)
    (hR' : ∀ l, EnergyOperatorBound (A (l + 1)) (A l)
      ((solve₁ l).comp ((tr l).restrict.comp (F (l + 1))) -
        (solve₀ l).comp ((tr l).restrict.comp (A (l + 1)))) (e l))
    (hS : ∀ l, EnergyOperatorBound (A (l + 1)) (A (l + 1))
      (residualError (A (l + 1)) (B₀ (l + 1))) 1)
    (hS' : ∀ l, EnergyOperatorBound (A (l + 1)) (A (l + 1))
      (residualError (F (l + 1)) (B₁ (l + 1)) -
        residualError (A (l + 1)) (B₀ (l + 1))) (e l)) :
    let V₀ := vCycleResponse A B₀ B₀ tr (fun _ => 1) (fun _ => 1) (fun _ => 1) (solve₀ 0)
    let V₁ := vCycleResponse F B₁ B₁ tr (fun _ => 1) (fun _ => 1) (fun _ => 1) (solve₁ 0)
    (∀ l, EnergyOperatorBound (A l) (A l) (residualError (A l) (V₀ l)) q) →
    ∀ l, EnergyOperatorBound (A l) (A l)
        (residualError (F l) (V₁ l) - residualError (A l) (V₀ l)) (d l) ∧
      EnergyOperatorBound (A l) (A l) (residualError (F l) (V₁ l)) (q + d l) := by
  intro V₀ V₁ hb l
  let E₀ i := residualError (A i) (V₀ i)
  let E₁ i := residualError (F i) (V₁ i)
  have hsum (i : ℕ) : E₀ i + (E₁ i - E₀ i) = E₁ i := by abel
  have hdiff (i : ℕ) : EnergyOperatorBound (A i) (A i) (E₁ i - E₀ i) (d i) := by
    induction i with
    | zero =>
      intro x
      have h₀ : solve₀ 0 (A 0 x) = x := (hsolve₀ 0).1 x
      have h₁ : solve₁ 0 (F 0 x) = x := (hsolve₁ 0).1 x
      simp [E₀, E₁, V₀, V₁, residualError_apply, h₀, h₁, hd₀, energyNorm]
    | succ i ih =>
      have hbase : EnergyOperatorBound (A i) (A i) (E₀ i) q := hb i
      have h₀ := hbase.weaken hq'
      have h₁ : EnergyOperatorBound (A i) (A i) (E₁ i) 1 := by
        have h := (hbase.add (hA i) ih).weaken (hsmall i)
        rwa [hsum i] at h
      have hm := perturbedCoarseMiddle (hA (i + 1)) (hA i) (tr i).prolong _ _
        (E₀ i) (E₁ i) (hd i) (hP i) (hR i) (hR' i) h₀ h₁ ih
      have h := perturbedSandwich (hA (i + 1)) _ _ _ _ (hd i)
        (show d i ≤ 1 by linarith [hsmall i]) (he i) (he' i)
        (hS i) (hS' i) hm.1 hm.2
      have hAeq := vCycleError_eq_coarseFactor A B₀ solve₀ tr (fun j => (hsolve₀ j).2) i
      have hFeq := vCycleError_eq_coarseFactor F B₁ solve₁ tr (fun j => (hsolve₁ j).2) i
      change EnergyOperatorBound _ _ (residualError (F (i + 1)) (V₁ (i + 1)) -
        residualError (A (i + 1)) (V₀ (i + 1))) _
      rw [hFeq, hAeq]
      exact h.weaken (hbudget i)
  refine ⟨hdiff l, ?_⟩
  have hbase : EnergyOperatorBound (A l) (A l) (E₀ l) q := hb l
  have h := hbase.add (hA l) (hdiff l)
  rwa [hsum l] at h

end Hierarchy

end

end Multigrid
