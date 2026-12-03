/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter10.Section02.Coercivity
import NumlibSurface.FacchineiPang.Chapter10.Section02.Danskin
import NumlibSurface.FacchineiPang.Chapter10.Section02.Linearized
import NumlibSurface.FacchineiPang.Chapter10.Section02.LinearizedContinuity
import NumlibSurface.FacchineiPang.Chapter10.Section02.Regularized
import NumlibSurface.FacchineiPang.Chapter10.Section02.Stationarity
import NumlibSurface.FacchineiPang.Chapter10.Section03.Coercivity
import NumlibSurface.FacchineiPang.Chapter10.Section03.ErrorBound
import NumlibSurface.FacchineiPang.Chapter10.Section03.GlobalErrorBound
import NumlibSurface.FacchineiPang.Chapter10.Section03.GlobalErrorBoundCounterexample
import NumlibSurface.FacchineiPang.Chapter10.Section03.ImplicitLagrangian
import NumlibSurface.FacchineiPang.Chapter10.Section03.ImplicitLagrangianBounds
import NumlibSurface.FacchineiPang.Chapter10.Section03.ImplicitLagrangianRegularity
import NumlibSurface.FacchineiPang.Chapter10.Section03.Merit
import NumlibSurface.FacchineiPang.Chapter10.Section03.Product
import NumlibSurface.FacchineiPang.Chapter10.Section03.Residual
import NumlibSurface.FacchineiPang.Chapter10.Section03.Stationarity
import NumlibSurface.FacchineiPang.Chapter10.Section04.AdaptiveGapCounterexample
import NumlibSurface.FacchineiPang.Chapter10.Section04.AdaptiveGapLineSearch
import NumlibSurface.FacchineiPang.Chapter10.Section04.CurvedNewtonPositivity
import NumlibSurface.FacchineiPang.Chapter10.Section04.GapJacobianCounterexample
import NumlibSurface.FacchineiPang.Chapter10.Section04.GapLineSearchCounterexample
import NumlibSurface.FacchineiPang.Chapter10.Section04.GapNewtonLineSearch
import NumlibSurface.FacchineiPang.Chapter10.Section04.GapNewtonModels
import NumlibSurface.FacchineiPang.Chapter10.Section04.GapNewtonPositivity
import NumlibSurface.FacchineiPang.Chapter10.Section04.OrthantNewtonModels
import NumlibSurface.FacchineiPang.Chapter10.Section04.ProjectionMultipliers
import NumlibSurface.FacchineiPang.Chapter10.Section04.ProjectionNewtonApproximation
import NumlibSurface.FacchineiPang.Chapter10.Section04.ProjectionNewtonCounterexample
import NumlibSurface.FacchineiPang.Chapter10.Section04.ProjectionNewtonModels

/-!
# Chapter 10. Merit functions and methods for variational inequalities

Danskin's theorem, regularized and linearized gap functions, and stationarity
and coercivity conditions.
The D-gap results cover differentiability, stationarity, and comparison with natural residuals.
-/
