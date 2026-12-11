/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Order

/-!
# R-order of convergence

Let $E$ be a normed additive group. A sequence $(x_k)$ in $E$ converges to $\alpha$ with
R-order $r$ ([nocedal2006numerical, §A.2]) if $\|x_k - \alpha\| \le \nu_k$ for all sufficiently
large $k$, where $(\nu_k)$ is a real sequence that converges to $0$ with Q-order $r$ in the sense
of `ConvergesWithOrder`: $\nu_k \to 0$ and $|\nu_{k+1}| \le C |\nu_k|^r$ eventually, for some
$C > 0$. Q-order $r$ implies R-order $r$.

For $r > 1$, R-order $r$ is equivalent to the doubly exponential bound
$$\|x_k - \alpha\| \le e^{-c\, r^k} \quad \text{for some } c > 0 \text{ and all large } k,$$
that is, $\log(\|x_k - \alpha\|^{-1})$ grows at least like a multiple of $r^k$. This is the form
used in [welzel2025local] (proof of Theorem 3.6). It gives a time change: if $n(k) \ge \beta k - c$
eventually with $\beta > 0$, then $(x_{n(k)})$ has R-order $r^\beta$. The module also proves the
superlinear recurrence: $e_{i+1} \le C e_i^r$ with $C e_0^{r-1} < 1$ forces $e_i \to 0$ with
Q-order $r$, and $e_0 \le \bar g / 2$ with $\bar g = C^{-1/(r-1)}$ gives
$e_m \le \bar g\, 2^{-r^m}$ (the second phase of the proof of Theorem 3.7 of [welzel2025local]).

## Main definitions

* `ConvergesWithROrder`: R-convergence of order $r$.

## Main results

* `ConvergesWithROrder.tendsto`: R-convergence implies convergence.
* `ConvergesWithOrder.convergesWithROrder`: Q-order $r$ implies R-order $r$.
* `convergesWithROrder_of_le_exp`, `ConvergesWithROrder.exists_le_exp` and
  `convergesWithROrder_iff_exists_le_exp`: for $r > 1$, R-order $r$ is the doubly exponential
  bound $\|x_k - \alpha\| \le e^{-c r^k}$.
* `ConvergesWithROrder.comp_of_le`: the time change $k \mapsto n(k)$ with $n(k) \ge \beta k - c$
  turns R-order $r$ into R-order $r^\beta$.
* `ConvergesWithROrder.of_le_mul_rpow`: for $r > 1$, a bound
  $\|x_k - \alpha\| \le C \|y_k - \beta\|^\gamma$ with $\gamma > 0$ transfers R-order $r$ from
  $(y_k)$ to $(x_k)$.
* `le_half_rpow_pow_of_le_mul_rpow`: the explicit bound $e_m \le \bar g\,(1/2)^{r^m}$ for the
  recurrence $e_{i+1} \le C e_i^r$.
* `convergesWithOrder_of_le_mul_rpow`: the recurrence $e_{i+1} \le C e_i^r$ with
  $C e_0^{r-1} < 1$ gives Q-order $r$.

## Proof outline

If $|\nu_{k+1}| \le C|\nu_k|^r$ from some index $N$ on and $|\nu_N| \le \bar g/2$, then
$w_i = |\nu_{N+i}| / \bar g$ satisfies $w_{i+1} \le w_i^r$ and $w_0 \le 1/2$, so
$w_i \le 2^{-r^i}$. The constant $\bar g$ and the shift by $N$ are absorbed by halving $c$.
Conversely $\nu_k = e^{-c r^k}$ satisfies $\nu_{k+1} = \nu_k^r$. For the time change,
$r^{n(k)} \ge r^{\beta k - c} = r^{-c} (r^\beta)^k$.

## Implementation notes

* The sequence lives in a normed additive group, as in `ConvergesWithOrder`; the majorant
  $(\nu_k)$ is real. The order $r$ is any real number in the definition; the characterizations
  assume $r > 1$.
* Powers with a real exponent are `Real.rpow`. In the doubly exponential bound $r^k$ is a natural
  power.
* `le_half_rpow_pow_of_le_mul_rpow` generalizes `Optimization.le_two_pow_two_pow_of_sq` of
  `Numlib.Optimization.Complexity.GapRecurrence`, the case $r = 2$.
-/

open Filter Topology

section Defs

variable {E : Type*} [NormedAddCommGroup E]

/-- R-convergence of order $r$ ([nocedal2006numerical, §A.2]). Let $E$ be a normed additive group,
$x \colon \mathbb{N} \to E$, $\alpha \in E$ and $r \in \mathbb{R}$. The sequence $(x_k)$
converges to $\alpha$ with R-order $r$ if there is a real sequence $(\nu_k)$ that converges to $0$
with Q-order $r$ (`ConvergesWithOrder ν 0 r`) such that $\|x_k - \alpha\| \le \nu_k$ for all
sufficiently large $k$. -/
def ConvergesWithROrder (x : ℕ → E) (α : E) (r : ℝ) : Prop :=
  ∃ ν : ℕ → ℝ, ConvergesWithOrder ν 0 r ∧ ∀ᶠ k in atTop, ‖x k - α‖ ≤ ν k

end Defs

section Recurrence

variable {r : ℝ}

/-- Superlinear recurrence with an explicit bound ([welzel2025local], (3.15) and the proof of
Theorem 3.7). Let $C > 0$, $r > 1$ and $\bar g = C^{-1/(r-1)}$. Let $e \colon \mathbb{N} \to
\mathbb{R}$ satisfy $e_i \ge 0$ and $e_{i+1} \le C e_i^r$ for all $i$, equivalently
$e_{i+1}/\bar g \le (e_i/\bar g)^r$. If $e_0 \le \bar g / 2$, then for all $m$
$$e_m \le \bar g \left(\tfrac12\right)^{r^m}.$$
For $r = 2$ this is `Optimization.le_two_pow_two_pow_of_sq`. -/
theorem le_half_rpow_pow_of_le_mul_rpow {e : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hr : 1 < r)
    (he : ∀ i, 0 ≤ e i) (hrec : ∀ i, e (i + 1) ≤ C * e i ^ r)
    (h0 : e 0 ≤ C ^ (-1 / (r - 1)) / 2) (m : ℕ) :
    e m ≤ C ^ (-1 / (r - 1)) * (1 / 2) ^ (r ^ m) := by
  set g := C ^ (-1 / (r - 1)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hC _
  -- `C * g ^ r = g`, since `g ^ (r - 1) = C⁻¹`.
  have hCg : C * g ^ r = g := by
    have h1 : g ^ (r - 1) = C⁻¹ := by
      rw [hg, ← Real.rpow_mul hC.le, div_mul_cancel₀ _ (sub_ne_zero.2 hr.ne'),
        Real.rpow_neg_one]
    have h2 : g ^ r = g ^ (r - 1) * g := by
      rw [← Real.rpow_add_one hg0.ne']
      ring_nf
    rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  induction m with
  | zero => simpa [div_eq_mul_inv] using h0
  | succ m ih =>
    calc e (m + 1) ≤ C * e m ^ r := hrec m
      _ ≤ C * (g * (1 / 2) ^ (r ^ m)) ^ r := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (he m) ih (by linarith)) hC.le
      _ = C * g ^ r * (1 / 2) ^ (r ^ (m + 1)) := by
        rw [Real.mul_rpow hg0.le (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ, mul_assoc]
      _ = g * (1 / 2) ^ (r ^ (m + 1)) := by rw [hCg]

/-- Let $C > 0$ and $r > 1$, and let $e \colon \mathbb{N} \to \mathbb{R}$ satisfy $e_i \ge 0$ and
$e_{i+1} \le C e_i^r$ for all $i$. If $C e_0^{r-1} < 1$, then $e_i \to 0$ with Q-order $r$
(`ConvergesWithOrder e 0 r`). The proof shows $e_{i+1} \le q\, e_i$ with $q = C e_0^{r-1} < 1$. -/
theorem convergesWithOrder_of_le_mul_rpow {e : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hr : 1 < r)
    (he : ∀ i, 0 ≤ e i) (hrec : ∀ i, e (i + 1) ≤ C * e i ^ r) (h0 : C * e 0 ^ (r - 1) < 1) :
    ConvergesWithOrder e 0 r := by
  set q := C * e 0 ^ (r - 1)
  have hq0 : 0 ≤ q := mul_nonneg hC.le (Real.rpow_nonneg (he 0) _)
  -- For `0 ≤ t ≤ e 0`, `C * t ^ r ≤ q * t`.
  have key : ∀ t, 0 ≤ t → t ≤ e 0 → C * t ^ r ≤ q * t := by
    intro t ht hte
    have : t ^ r = t ^ (r - 1) * t := by
      rw [← Real.rpow_add_one' ht (ne_of_gt (by linarith))]
      ring_nf
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht hte (by linarith)) hC.le) ht
  have hle : ∀ i, e i ≤ e 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      calc e (i + 1) ≤ C * e i ^ r := hrec i
        _ ≤ q * e i := key _ (he i) ih
        _ ≤ 1 * e i := by gcongr; exact he i
        _ ≤ e 0 := by rwa [one_mul]
  refine ⟨tendsto_of_eventually_norm_sub_succ_le (C := q) h0 (Eventually.of_forall fun i => ?_),
    C, hC, Eventually.of_forall fun i => ?_⟩
  · simp only [sub_zero, Real.norm_of_nonneg (he _)]
    exact (hrec i).trans (key _ (he i) (hle i))
  · simpa only [sub_zero, Real.norm_of_nonneg (he _)] using hrec i

end Recurrence

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : ℕ → E} {α : E} {y : ℕ → F} {β : F} {r : ℝ}

/-- R-convergence implies convergence: if $(x_k)$ converges to $\alpha$ with R-order $r$, then
$x_k \to \alpha$. -/
theorem ConvergesWithROrder.tendsto (h : ConvergesWithROrder x α r) :
    Tendsto x atTop (𝓝 α) := by
  obtain ⟨ν, hν, hle⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hν0 : Tendsto (fun k => ‖ν k‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hν.tendsto)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hle.mono fun k hk => hk.trans (Real.le_norm_self _)) hν0

/-- Q-order $r$ implies R-order $r$: if $(x_k)$ converges to $\alpha$ with order $r$ in the sense of
`ConvergesWithOrder`, then it converges with R-order $r$. The majorant is
$\nu_k = \|x_k - \alpha\|$. -/
theorem ConvergesWithOrder.convergesWithROrder (h : ConvergesWithOrder x α r) :
    ConvergesWithROrder x α r := by
  obtain ⟨hlim, C, hC, hle⟩ := h
  refine ⟨fun k => ‖x k - α‖, ⟨?_, C, hC, ?_⟩, Eventually.of_forall fun _ => le_rfl⟩
  · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
  · simpa using hle

/-- Absorbing a constant factor into a doubly exponential bound: for $r > 1$, $a > 0$ and any
$D \in \mathbb{R}$, $D e^{-a r^k} \le e^{-(a/2) r^k}$ for all sufficiently large $k$. -/
private theorem eventually_mul_exp_le {r a D : ℝ} (hr : 1 < r) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, D * Real.exp (-(a * r ^ k)) ≤ Real.exp (-(a / 2 * r ^ k)) := by
  have hpow : Tendsto (fun k : ℕ => a / 2 * r ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (by positivity)
  have hlim : Tendsto (fun k : ℕ => D * Real.exp (-(a / 2 * r ^ k))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).const_mul D
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with k hk
  have : Real.exp (-(a * r ^ k)) = Real.exp (-(a / 2 * r ^ k)) * Real.exp (-(a / 2 * r ^ k)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hk

/-- Let $r > 1$ and $c > 0$. If $\|x_k - \alpha\| \le \exp(-c\, r^k)$ for all sufficiently
large $k$, then $(x_k)$ converges to $\alpha$ with R-order $r$. The majorant
$\nu_k = \exp(-c\, r^k)$ satisfies $\nu_{k+1} = \nu_k^r$ and $\nu_k \to 0$. -/
theorem convergesWithROrder_of_le_exp (hr : 1 < r) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k in atTop, ‖x k - α‖ ≤ Real.exp (-(c * r ^ k))) : ConvergesWithROrder x α r := by
  refine ⟨fun k => Real.exp (-(c * r ^ k)), ⟨?_, 1, one_pos, Eventually.of_forall fun k => ?_⟩, h⟩
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc)
  · simp only [sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    rw [← Real.exp_mul, pow_succ]
    ring_nf
    exact le_rfl

/-- Let $r > 1$. If $(x_k)$ converges to $\alpha$ with R-order $r$, then there is $c > 0$ with
$\|x_k - \alpha\| \le \exp(-c\, r^k)$ for all sufficiently large $k$, that is,
$\log(\|x_k - \alpha\|^{-1}) \ge c\, r^k$ (the form used in the proof of Theorem 3.6 of
[welzel2025local]).

Proof: let $|\nu_{k+1}| \le C |\nu_k|^r$ for $k \ge N$, with $N$ so large that
$|\nu_N| \le \bar g / 2$, $\bar g = C^{-1/(r-1)}$. By `le_half_rpow_pow_of_le_mul_rpow`,
$|\nu_{N+m}| \le \bar g\, 2^{-r^m} = \bar g \exp(-(\log 2 / r^N)\, r^{N+m})$, and the factor
$\bar g$ is absorbed by halving the constant. -/
theorem ConvergesWithROrder.exists_le_exp (hr : 1 < r) (h : ConvergesWithROrder x α r) :
    ∃ c > 0, ∀ᶠ k in atTop, ‖x k - α‖ ≤ Real.exp (-(c * r ^ k)) := by
  obtain ⟨ν, ⟨hlim, C, hC, hrec⟩, hle⟩ := h
  set g := C ^ (-1 / (r - 1)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hC _
  have hsmall : ∀ᶠ k in atTop, ‖ν k‖ ≤ g / 2 := by
    have : Tendsto (fun k => ‖ν k‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
    exact this.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrec.and hsmall)
  -- The tail `e i = ‖ν (N + i)‖` satisfies the recurrence from the start.
  have he := le_half_rpow_pow_of_le_mul_rpow (e := fun i => ‖ν (N + i)‖) hC hr
    (fun _ => norm_nonneg _) (fun i => by simpa [add_assoc] using (hN (N + i) (by omega)).1)
    (by simpa using (hN N le_rfl).2)
  set a := Real.log 2 / r ^ N with ha
  have ha0 : 0 < a := div_pos (Real.log_pos one_lt_two) (pow_pos (by linarith) _)
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [hle, eventually_ge_atTop N, eventually_mul_exp_le (D := g) hr ha0] with k hk hkN
    habs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  refine hk.trans ((Real.le_norm_self _).trans ((he m).trans (le_of_eq_of_le ?_ habs)))
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, ha, pow_add]
  congr 1
  field_simp

/-- For $r > 1$, R-convergence of order $r$ is equivalent to the doubly exponential bound
$\|x_k - \alpha\| \le \exp(-c\, r^k)$ for some $c > 0$ and all sufficiently large $k$. -/
theorem convergesWithROrder_iff_exists_le_exp (hr : 1 < r) :
    ConvergesWithROrder x α r ↔ ∃ c > 0, ∀ᶠ k in atTop, ‖x k - α‖ ≤ Real.exp (-(c * r ^ k)) :=
  ⟨fun h => h.exists_le_exp hr, fun ⟨_, hc, h⟩ => convergesWithROrder_of_le_exp hr hc h⟩

/-- Time change ([welzel2025local], proof of Theorem 3.6). Let $r > 1$, $\beta > 0$,
$c \in \mathbb{R}$, let $(x_i)$ converge to $\alpha$ with R-order $r$, and let
$n \colon \mathbb{N} \to \mathbb{N}$ satisfy $\beta k - c \le n(k)$ for all sufficiently large $k$.
Then $(x_{n(k)})$ converges to $\alpha$ with R-order $r^\beta$.

In the source, $n(k)$ is the number of successful iterations before iteration $k$, bounded below
by (3.14), and $\beta = 1/(1 + a)$, where $\gamma_1 = \gamma_2^{-a}$ relates the factors that
update the regularization weight (the source writes $\alpha$ for $a$).

Proof: $n(k) \to \infty$, so by `ConvergesWithROrder.exists_le_exp` eventually
$\|x_{n(k)} - \alpha\| \le \exp(-c' r^{n(k)}) \le \exp(-c' r^{-c} (r^\beta)^k)$, since
$r^{n(k)} \ge r^{\beta k - c}$. Conclude by `convergesWithROrder_of_le_exp`. -/
theorem ConvergesWithROrder.comp_of_le (hr : 1 < r) {β c : ℝ} (hβ : 0 < β)
    (h : ConvergesWithROrder x α r) {n : ℕ → ℕ} (hn : ∀ᶠ k in atTop, β * k - c ≤ n k) :
    ConvergesWithROrder (x ∘ n) α (r ^ β) := by
  obtain ⟨c', hc', hx⟩ := h.exists_le_exp hr
  have hr0 : 0 < r := by linarith
  -- `n k → ∞`, since `β k - c ≤ n k` eventually.
  have hntop : Tendsto n atTop atTop := by
    have hlin : Tendsto (fun k : ℕ => β * k - c) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop hβ)
    exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ hn hlin)
  refine convergesWithROrder_of_le_exp (Real.one_lt_rpow hr hβ)
    (c := c' * r ^ (-c)) (by positivity) ?_
  filter_upwards [hntop.eventually hx, hn] with k hk hkn
  refine hk.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [mul_assoc]
  gcongr
  calc r ^ (-c) * (r ^ β) ^ k = r ^ (β * k - c) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, sub_eq_neg_add, Real.rpow_add hr0]
    _ ≤ r ^ ((n k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le hkn
    _ = r ^ n k := Real.rpow_natCast _ _

/-! ### Comparison -/

/-- Comparison: if $(y_k)$ converges to $\beta$ with R-order $r$ and
$\|x_k - \alpha\| \le \|y_k - \beta\|$ for all sufficiently large $k$, then $(x_k)$ converges to
$\alpha$ with R-order $r$. -/
theorem ConvergesWithROrder.of_eventually_le (h : ConvergesWithROrder y β r)
    (hle : ∀ᶠ k in atTop, ‖x k - α‖ ≤ ‖y k - β‖) : ConvergesWithROrder x α r := by
  obtain ⟨ν, hν, hyν⟩ := h
  exact ⟨ν, hν, (hle.and hyν).mono fun _ hk => hk.1.trans hk.2⟩

/-- R-convergence of order $r$ depends only on the tail of the sequence. -/
theorem ConvergesWithROrder.congr (h : ConvergesWithROrder x α r) {x' : ℕ → E}
    (hx : x =ᶠ[atTop] x') : ConvergesWithROrder x' α r :=
  h.of_eventually_le (hx.mono fun k hk => by rw [hk])

/-- The real sequence $\|x_k - \alpha\|$ converges to $0$ with R-order $r$ if and only if $(x_k)$
converges to $\alpha$ with R-order $r$. -/
@[simp]
theorem convergesWithROrder_norm_sub_iff :
    ConvergesWithROrder (fun k => ‖x k - α‖) 0 r ↔ ConvergesWithROrder x α r :=
  ⟨fun h => h.of_eventually_le (Eventually.of_forall fun k => by simp),
    fun h => h.of_eventually_le (Eventually.of_forall fun k => by simp)⟩

/-- Transfer of R-order through a power bound. Let $r > 1$, $\gamma > 0$ and $C \in \mathbb{R}$.
If $(y_k)$ converges to $\beta$ with R-order $r$ and
$$\|x_k - \alpha\| \le C \|y_k - \beta\|^\gamma$$
for all sufficiently large $k$, then $(x_k)$ converges to $\alpha$ with R-order $r$. In
[welzel2025local] (Theorem 3.5) this turns a rate for the gradient norms into a rate for the
iterates, with $\gamma = 1/(q-1)$. Combined with `ConvergesWithOrder.convergesWithROrder`, a
Q-order of $(y_k)$ gives an R-order of $(x_k)$. -/
theorem ConvergesWithROrder.of_le_mul_rpow (hr : 1 < r) (h : ConvergesWithROrder y β r)
    {C γ : ℝ} (hγ : 0 < γ) (hle : ∀ᶠ k in atTop, ‖x k - α‖ ≤ C * ‖y k - β‖ ^ γ) :
    ConvergesWithROrder x α r := by
  obtain ⟨c, hc, hy⟩ := h.exists_le_exp hr
  refine convergesWithROrder_of_le_exp hr (c := c * γ / 2) (by positivity) ?_
  filter_upwards [hle, hy, eventually_mul_exp_le (D := max C 0) hr (mul_pos hc hγ)]
    with k hk hyk habs
  calc ‖x k - α‖ ≤ C * ‖y k - β‖ ^ γ := hk
    _ ≤ max C 0 * ‖y k - β‖ ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ max C 0 * Real.exp (-(c * r ^ k)) ^ γ := by
        gcongr
    _ = max C 0 * Real.exp (-(c * γ * r ^ k)) := by
        rw [← Real.exp_mul]; ring_nf
    _ ≤ Real.exp (-(c * γ / 2 * r ^ k)) := habs

/-- Let $r > 1$ and $C \in \mathbb{R}$. If $(y_k)$ converges to $\beta$ with R-order $r$ and
$\|x_k - \alpha\| \le C \|y_k - \beta\|$ for all sufficiently large $k$, then $(x_k)$ converges
to $\alpha$ with R-order $r$. -/
theorem ConvergesWithROrder.of_le_mul (hr : 1 < r) (h : ConvergesWithROrder y β r) {C : ℝ}
    (hle : ∀ᶠ k in atTop, ‖x k - α‖ ≤ C * ‖y k - β‖) : ConvergesWithROrder x α r :=
  h.of_le_mul_rpow hr one_pos (by simpa only [Real.rpow_one] using hle)
