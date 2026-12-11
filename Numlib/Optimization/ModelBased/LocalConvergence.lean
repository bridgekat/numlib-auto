/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.LocalConvergence.Step
import Numlib.Optimization.ModelBased.LocalConvergence.Run
import Numlib.Optimization.ModelBased.LocalConvergence.Rates
import Numlib.Optimization.ModelBased.LocalConvergence.ModelMinimizer
import Numlib.Optimization.ModelBased.LocalConvergence.Basin
import Numlib.Optimization.ModelBased.LocalConvergence.Oscillation

/-!
# Local convergence of adaptive-regularization methods

This is the index of the local convergence theory of the adaptive-regularization method ARp near
a local minimizer $x_*$ at which $f$ is locally uniformly convex of degree $q$, following
[welzel2025local]. With $r = p/(q-1) > 1$ the main results are: Q-order $r$ of the gradient norms
and the function values and R-order $r$ of the iterates along the successful iterations; R-order
$r^{1/(1+\alpha)}$ along all iterations when $\gamma_1 = \gamma_2^{-\alpha}$; an
$O(\log\log\varepsilon^{-1})$ local iteration count; the iterates stay near $x_*$ unless they
pass below $f(x_*)$; Q-order $r$ along all iterations when the trial point is a model minimizer
near $x_*$ or in the right connected component of the model sublevel set; and, for global model
minimizers, the eventual periodic oscillation of the regularization weight around a threshold
$\sigma_*$.

The backbone model is `Optimization.regularizedModel D p σ s`
$= T_p(s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}$, in step coordinates $s = y - x$. The source writes
the regularization term as $\sigma\|y - x\|^{p+1}$; its weight $\sigma$ is the backbone weight
$(p+1)!\,\sigma$. Every constant of the source translates by this rescaling; for example
$(p + 1)\sigma_k$ becomes $\sigma_k/p!$.

## Contents

The modules are named relative to `Numlib.Optimization.ModelBased.LocalConvergence`.

| Source | Module | Subject |
|---|---|---|
| §2, §3.1 | `Step` | the step condition (2.1), Lemma 2.2, Lemmas 3.3 and 3.4 |
| §3.2 | `ModelMinimizer` | Lemmas 3.9, 3.11 and 3.12 |
| §2, §3.1 | `Run` | first-order runs, Lemma 2.2, (3.9), (3.11), (3.13), (3.14) |
| §3.1 | `Rates` | Theorems 3.5–3.7 |
| §3.1, §3.2 | `Basin` | Theorems 3.8 and 3.13 |
| §4.2 | `Oscillation` | Lemma 4.2, Theorems 4.3 and 4.4 |
-/
