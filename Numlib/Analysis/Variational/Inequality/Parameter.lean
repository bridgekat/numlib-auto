/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.PowerMonotonicity

/-!
# Variational inequality solutions and field values

When a strongly monotone operator is shifted by a constant forcing parameter, its
variational inequality solution is a cocoercive function of that parameter. When a
field has a common value at all solutions, it describes a linear minimization problem
whose minimizers in the value's preimage give exactly the solutions.
-/

open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {F : V → V}

/-- For continuous strongly monotone fields on nonempty closed convex sets in finite
dimension, the solution map of the shifted inequalities is cocoercive with the
strong monotonicity constant. -/
theorem exists_isCocoerciveOnWith_variationalInequalitySolution [FiniteDimensional ℝ V]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    {c : ℝ} (hc : 0 < c) (hmono : IsStronglyMonotoneOnWith ℝ F K c) :
    ∃ X : V → V, (∀ q, IsVariationalInequalitySolution (fun x => F x - q) 0 0 K (X q)) ∧
      (∀ q y, IsVariationalInequalitySolution (fun x => F x - q) 0 0 K y → y = X q) ∧
      IsCocoerciveOnWith X univ c := by
  classical
  have hshift (q : V) : IsStronglyMonotoneOnWith ℝ (fun x => F x - q) K c := by
    rw [isStronglyMonotoneOnWith_real_iff]
    intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using (isStronglyMonotoneOnWith_real_iff F K c).mp
      hmono x hx y hy
  have hUnique q := existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn
    hne hcl hK (hF.sub (continuousOn_const (c := q)))
    (isStronglyMonotoneOn_iff_exists_pos.2 ⟨c, hc, hshift q⟩)
  have hsol (q : V) : ∃ x, IsVariationalInequalitySolution (fun y => F y - q) 0 0 K x :=
    (hUnique q).exists
  let X (q : V) := (hsol q).choose
  have hX (q : V) : IsVariationalInequalitySolution (fun y => F y - q) 0 0 K (X q) :=
    (hsol q).choose_spec
  refine ⟨X, hX, fun q y hy => (hUnique q).unique hy (hX q), ?_⟩
  intro p _ q _
  obtain ⟨hp, hVIp⟩ := isVariationalInequalitySolution_zero_zero_iff.mp (hX p)
  obtain ⟨hq, hVIq⟩ := isVariationalInequalitySolution_zero_zero_iff.mp (hX q)
  have hpq := hVIp (X q) hq
  have hqp := hVIq (X p) hp
  rw [show X q - X p = -(X p - X q) by abel, inner_neg_right, neg_nonneg] at hpq
  have hpairs : inner ℝ (F (X p) - p) (X p - X q) ≤
      inner ℝ (F (X q) - q) (X p - X q) := hpq.trans hqp
  have hbound := hmono (X p) hp (X q) hq
  change c * ‖X p - X q‖ ^ 2 ≤ inner ℝ (F (X p) - F (X q)) (X p - X q) at hbound
  change c * ‖X p - X q‖ ^ 2 ≤ inner ℝ (X p - X q) (p - q)
  rw [real_inner_comm (p - q) (X p - X q)]
  simp only [inner_sub_left] at hpairs hbound ⊢
  linarith

/-- When all solutions have one field value, the solution set consists of the feasible
minimizers of the linear functional with that coefficient that map to the value. -/
theorem setOf_isVariationalInequalitySolution_eq_preimage_inter_isMinOn
    {w : V} (hF : ∀ x, IsVariationalInequalitySolution F 0 0 K x → F x = w) :
    {x | IsVariationalInequalitySolution F 0 0 K x} =
      F ⁻¹' {w} ∩ {x ∈ K | IsMinOn (fun y => inner ℝ w y) K x} := by
  ext x
  constructor
  · intro hx
    have h := hF x hx
    have hs := isVariationalInequalitySolution_zero_zero_iff_isMinOn.mp hx
    rw [h] at hs
    exact ⟨mem_singleton_iff.mpr h, hs⟩
  · rintro ⟨hx, hk, hm⟩
    have he : F x = w := mem_singleton_iff.mp hx
    exact isVariationalInequalitySolution_zero_zero_iff_isMinOn.mpr ⟨hk, he.symm ▸ hm⟩
