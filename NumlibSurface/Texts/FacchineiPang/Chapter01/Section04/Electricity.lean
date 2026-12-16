/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Variational.Inequality.CoupledProduct

/-!
# Oligopolistic electricity equilibrium

Section 1.4.3 of [facchinei2003finite] models Cournot generation and distribution in a
network with regulated transmission. Plants have individual generation capacities and
links have shared transmission capacities. An equilibrium uses the regulatory prices
computed at the incumbent profile. Each firm treats those prices and its competitors'
decisions as fixed when maximizing profit.
-/

open Set
open scoped BigOperators

namespace FacchineiPang.Chapter01

/-- The network and economic data of the electricity model in §1.4.3 of
[facchinei2003finite]. The plant type indexes the plants owned by a firm at a node.
The empty type describes a node with no plant of that firm. -/
structure ElectricityModel {Firm Node : Type*} (Arc : Type*) (Plant : Firm → Node → Type*) where
  /-- The tail of a directed transmission link. -/
  tail : Arc → Node
  /-- The head of a directed transmission link. -/
  head : Arc → Node
  /-- Electricity generation capacity of a plant. -/
  generationCapacity : ∀ f i, Plant f i → ℝ
  /-- Shared capacity of a transmission link. -/
  transmissionCapacity : Arc → ℝ
  /-- Unit purchase price as a function of aggregate delivery at a node. -/
  inverseDemand : Node → ℝ → ℝ
  /-- Generation cost as a function of output at a plant. -/
  generationCost : ∀ f i, Plant f i → ℝ → ℝ
  /-- Regulated price on each link as a function of all the firms' transmission flows. -/
  regulatoryPrice : (Firm → Arc → ℝ) → Arc → ℝ

namespace ElectricityModel

variable {Firm Node Arc : Type*} {Plant : Firm → Node → Type*}

/-- A strategy has one coordinate per delivery, owned plant and transmission link. -/
abbrev Coordinate (Arc : Type*) (Plant : Firm → Node → Type*) (f : Firm) :=
  Node ⊕ ((Σ i, Plant f i) ⊕ Arc)

/-- The Euclidean strategy space of one electricity firm. -/
abbrev Strategy (Arc : Type*) (Plant : Firm → Node → Type*) (f : Firm) :=
  EuclideanSpace ℝ (Coordinate Arc Plant f)

/-- The Hilbert product of all the firms' strategy spaces. -/
abbrev Profile (Arc : Type*) (Plant : Firm → Node → Type*) :=
  PiLp 2 (Strategy Arc Plant)

variable [Fintype Firm] [Fintype Arc] [∀ f i, Fintype (Plant f i)]

/-- A firm's delivery to a demand node. -/
abbrev delivery {f : Firm} (u : Strategy Arc Plant f) (i : Node) : ℝ := u (.inl i)

/-- A firm's generation at an owned plant. -/
abbrev generation {f : Firm} (u : Strategy Arc Plant f) (i : Node) (h : Plant f i) : ℝ :=
  u (.inr (.inl ⟨i, h⟩))

/-- A firm's transmission flow on a link. -/
abbrev flow {f : Firm} (u : Strategy Arc Plant f) (a : Arc) : ℝ := u (.inr (.inr a))

variable (M : ElectricityModel Arc Plant)

/-- The individual polyhedron $\widetilde K_f$ of nonnegative decisions with
generation limits and lossless flow balance at each node. -/
def localFeasible [DecidableEq Node] (f : Firm) : Set (Strategy Arc Plant f) :=
  {u | (∀ c, 0 ≤ u c) ∧
    (∀ i h, generation u i h ≤ M.generationCapacity f i h) ∧
    ∀ i, delivery u i + (∑ a ∈ Finset.univ.filter (fun a => M.tail a = i), flow u a) =
      (∑ h, generation u i h) + ∑ a ∈ Finset.univ.filter (fun a => M.head a = i), flow u a}

/-- The common feasible set $K$. Each firm obeys its individual constraints, and the
combined transmission flow obeys (1.4.9) on each link. -/
def jointFeasible [DecidableEq Node] : Set (Profile Arc Plant) :=
  {x | (∀ f, x f ∈ M.localFeasible f) ∧
    ∀ a, ∑ f, flow (x f) a ≤ M.transmissionCapacity a}

/-- The feasible set $K_f(\tilde x^f)$ for unilateral decisions. A firm's proposed
flow can use the transmission capacity left by its competitors. -/
def unilateralFeasible [DecidableEq Firm] [DecidableEq Node]
    (x : Profile Arc Plant) (f : Firm) : Set (Strategy Arc Plant f) :=
  {u ∈ M.localFeasible f | ∀ a, flow u a + (∑ g ∈ Finset.univ.erase f, flow (x g) a) ≤
    M.transmissionCapacity a}

/-- At a jointly feasible incumbent, replacing one strategy gives a jointly feasible
profile exactly when the new strategy is feasible for that firm's unilateral problem. -/
theorem update_mem_jointFeasible_iff [DecidableEq Firm] [DecidableEq Node]
    {x : Profile Arc Plant} (hx : x ∈ M.jointFeasible) (f : Firm) (u : Strategy Arc Plant f) :
    WithLp.toLp 2 (Function.update x.ofLp f u) ∈ M.jointFeasible ↔
      u ∈ M.unilateralFeasible x f := by
  let y : Profile Arc Plant := WithLp.toLp 2 (Function.update x.ofLp f u)
  have hyf : y f = u := Function.update_self _ _ _
  have hyg (g : Firm) (hg : g ≠ f) : y g = x g := Function.update_of_ne hg _ _
  have hsum (a : Arc) :
      ∑ g, flow (y g) a = flow u a + ∑ g ∈ Finset.univ.erase f, flow (x g) a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f), hyf, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun g hg => by rw [hyg g (Finset.ne_of_mem_erase hg)]
  change ((∀ g, y g ∈ M.localFeasible g) ∧ _) ↔ _
  constructor
  · intro hy
    exact ⟨hyf ▸ hy.1 f, fun a => hsum a ▸ hy.2 a⟩
  · intro hu
    refine ⟨fun g => ?_, fun a => (hsum a).symm ▸ hu.2 a⟩
    by_cases hg : g = f
    · subst g
      exact hyf.symm ▸ hu.1
    · exact (hyg g hg).symm ▸ hx.1 g

/-- A jointly feasible profile is feasible for every firm's unilateral problem. -/
theorem mem_unilateralFeasible_self [DecidableEq Firm] [DecidableEq Node]
    {x : Profile Arc Plant} (hx : x ∈ M.jointFeasible) (f : Firm) :
    x f ∈ M.unilateralFeasible x f := by
  apply (M.update_mem_jointFeasible_iff hx f (x f)).mp
  rwa [Function.update_eq_self, WithLp.toLp_ofLp]

/-- Electricity delivered by all firms to node `i`. -/
def totalDelivery (x : Profile Arc Plant) (i : Node) : ℝ := ∑ f, delivery (x f) i

/-- Regulated prices at a profile, computed from its transmission flows. -/
def prices (x : Profile Arc Plant) : Arc → ℝ :=
  M.regulatoryPrice fun f a => flow (x f) a

variable [Fintype Node]

/-- Firm $f$'s profit under a unilateral strategy, with competitors' deliveries and
the regulated prices at the incumbent profile $x$ fixed. -/
def firmProfit [DecidableEq Firm] (x : Profile Arc Plant) (f : Firm)
    (u : Strategy Arc Plant f) : ℝ :=
  (∑ i, delivery u i *
    M.inverseDemand i (delivery u i + ∑ g ∈ Finset.univ.erase f, delivery (x g) i)) -
  (∑ i, ∑ h, M.generationCost f i h (generation u i h)) -
  ∑ a, flow u a * M.prices x a

/-- Marginal return on an additional unit delivered by one firm at a node. -/
noncomputable def marginalReturn (x : Profile Arc Plant) (f : Firm) (i : Node) : ℝ :=
  M.inverseDemand i (totalDelivery x i) +
    delivery (x f) i * deriv (M.inverseDemand i) (totalDelivery x i)

/-- The VI field consists of negative marginal returns, marginal generation costs,
and the same regulated link prices in each firm's transmission block. -/
noncomputable def field (x : Profile Arc Plant) : Profile Arc Plant :=
  WithLp.toLp 2 fun f => WithLp.toLp 2 fun c => match c with
    | .inl i => -M.marginalReturn x f i
    | .inr (.inl ⟨i, h⟩) => deriv (M.generationCost f i h) (generation (x f) i h)
    | .inr (.inr a) => M.prices x a

/-- The VI field in each firm's block is the negative line derivative of that firm's
profit at the incumbent, with the regulated prices held fixed. -/
theorem hasLineDerivAt_firmProfit [DecidableEq Firm] (x : Profile Arc Plant) (f : Firm)
    (hd : ∀ i, DifferentiableAt ℝ (M.inverseDemand i) (totalDelivery x i))
    (hg : ∀ i h, DifferentiableAt ℝ (M.generationCost f i h) (generation (x f) i h))
    (w : Strategy Arc Plant f) :
    HasLineDerivAt ℝ (M.firmProfit x f) (-inner ℝ (M.field x f) w) (x f) w := by
  have hlinear (c : Coordinate Arc Plant f) :
      HasDerivAt (fun t : ℝ => (x f + t • w) c) (w c) 0 := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (w c)).const_add ((x f) c))
  have htotal (i : Node) :
      delivery (x f) i + ∑ g ∈ Finset.univ.erase f, delivery (x g) i = totalDelivery x i := by
    rw [totalDelivery, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ f)]
  let q (i : Node) (t : ℝ) :=
    delivery (x f + t • w) i + ∑ g ∈ Finset.univ.erase f, delivery (x g) i
  have hq0 (i : Node) : q i 0 = totalDelivery x i := by
    simpa only [q, zero_smul, add_zero] using htotal i
  have hrev (i : Node) :
      HasDerivAt (fun t : ℝ => delivery (x f + t • w) i * M.inverseDemand i (q i t))
        (M.marginalReturn x f i * delivery w i) 0 := by
    have hq : HasDerivAt (q i) (delivery w i) 0 :=
      (hlinear (.inl i)).add_const _
    have hprice : HasDerivAt (M.inverseDemand i) (deriv (M.inverseDemand i) (q i 0)) (q i 0) := by
      rw [hq0]
      exact (hd i).hasDerivAt
    have hprod := (hlinear (.inl i)).mul (hprice.comp 0 hq)
    convert hprod using 1
    · rfl
    · simp only [marginalReturn, Function.comp_apply, hq0, zero_smul, add_zero, delivery]
      ring
  have hgen (i : Node) (h : Plant f i) :
      HasDerivAt (fun t : ℝ => M.generationCost f i h (generation (x f + t • w) i h))
        (deriv (M.generationCost f i h) (generation (x f) i h) * generation w i h) 0 := by
    have hcost : HasDerivAt (M.generationCost f i h)
        (deriv (M.generationCost f i h) (generation (x f) i h))
        (generation (x f + (0 : ℝ) • w) i h) := by
      simpa only [zero_smul, add_zero] using (hg i h).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => generation (x f + t • w) i h) (generation w i h) 0 :=
      hlinear (.inr (.inl ⟨i, h⟩))
    exact hcost.comp (h₂ := M.generationCost f i h)
      (h := fun t : ℝ => generation (x f + t • w) i h) 0 hl
  have hfee (a : Arc) : HasDerivAt (fun t : ℝ => flow (x f + t • w) a * M.prices x a)
      (flow w a * M.prices x a) 0 :=
    (hlinear (.inr (.inr a))).mul_const _
  have hderiv := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hrev i).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun h _ => hgen i h)).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hfee a)
  change HasDerivAt (fun t : ℝ => M.firmProfit x f (x f + t • w))
    (-inner ℝ (M.field x f) w) 0
  convert hderiv using 1
  · rfl
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, field,
      PiLp.toLp_apply, WithLp.ofLp_toLp, mul_neg, Finset.sum_neg_distrib]
    simp_rw [mul_comm (M.marginalReturn x f _), mul_comm (deriv (M.generationCost f _ _) _)]
    abel

/-- A feasible profile is an electricity equilibrium if each firm maximizes its
profit at the incumbent regulated prices over its unilateral feasible set. -/
def IsEquilibrium [DecidableEq Firm] [DecidableEq Node] (x : Profile Arc Plant) : Prop :=
  x ∈ M.jointFeasible ∧
    ∀ f, IsMaxOn (M.firmProfit x f) (M.unilateralFeasible x f) (x f)

end ElectricityModel

/-- **Proposition 1.4.3** of [facchinei2003finite]. If each firm's profit is concave in
its own strategy with competitors and incumbent prices fixed, a solution of the VI
on the shared feasible set is an oligopolistic electricity equilibrium. The inverse
demands and generation costs are differentiable at the values used to form the
displayed marginal returns and costs. -/
theorem proposition_1_4_3 {Firm Node Arc : Type*} {Plant : Firm → Node → Type*}
    [Fintype Firm] [Fintype Node] [Fintype Arc] [∀ f i, Fintype (Plant f i)]
    [DecidableEq Firm] [DecidableEq Node]
    (M : ElectricityModel Arc Plant) {x : ElectricityModel.Profile Arc Plant}
    (hconc : ∀ z f, ConcaveOn ℝ univ (M.firmProfit z f))
    (hd : ∀ i, DifferentiableAt ℝ (M.inverseDemand i) (ElectricityModel.totalDelivery x i))
    (hg : ∀ f i h, DifferentiableAt ℝ (M.generationCost f i h)
      (ElectricityModel.generation (x f) i h))
    (hVI : IsVariationalInequalitySolution M.field 0 0 M.jointFeasible x) :
    M.IsEquilibrium x := by
  have hx := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).1
  refine ⟨hx, fun f u hu => ?_⟩
  have hupdate := (M.update_mem_jointFeasible_iff hx f u).mpr hu
  have hdir := hVI.inner_nonneg_update hupdate
  let A := InnerProductSpace.toDual ℝ (ElectricityModel.Strategy Arc Plant f) (M.field x f)
  have hA (w : ElectricityModel.Strategy Arc Plant f) :
      HasLineDerivAt ℝ (-M.firmProfit x f) (A w) (x f) w := by
    have h := M.hasLineDerivAt_firmProfit x f hd (hg f) w
    change HasDerivAt (fun t : ℝ => M.firmProfit x f (x f + t • w))
      (-inner ℝ (M.field x f) w) 0 at h
    change HasDerivAt (fun t : ℝ => -M.firmProfit x f (x f + t • w))
      (inner ℝ (M.field x f) w) 0
    have hneg := h.neg
    rw [neg_neg] at hneg
    convert hneg using 1
  have hbound := (hconc x f).neg.add_lineDeriv_le (mem_univ (x f)) (mem_univ u) hA
  unfold A at hbound
  simp only [Pi.neg_apply, InnerProductSpace.toDual_apply_apply] at hbound
  change M.firmProfit x f u ≤ M.firmProfit x f (x f)
  linarith

end FacchineiPang.Chapter01
