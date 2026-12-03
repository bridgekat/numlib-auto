/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter08.Section01.Continuation
import NumlibSurface.FacchineiPang.Chapter08.Section01.DampedPath
import NumlibSurface.FacchineiPang.Chapter08.Section01.LevelPathSearch
import NumlibSurface.FacchineiPang.Chapter08.Section01.LevelPathUniquenessCounterexample
import NumlibSurface.FacchineiPang.Chapter08.Section01.LocalNewtonPath
import NumlibSurface.FacchineiPang.Chapter08.Section01.MaximalPathCounterexample
import NumlibSurface.FacchineiPang.Chapter08.Section01.NewtonSegments
import NumlibSurface.FacchineiPang.Chapter08.Section01.PointwiseCounterexample
import NumlibSurface.FacchineiPang.Chapter08.Section01.UniformApproximation
import NumlibSurface.FacchineiPang.Chapter08.Section02
import NumlibSurface.FacchineiPang.Chapter08.Section03
import NumlibSurface.FacchineiPang.Chapter08.Section03.BouligandQuadratic
import NumlibSurface.FacchineiPang.Chapter08.Section03.ConvexSemismooth
import NumlibSurface.FacchineiPang.Chapter08.Section03.DirectionRates
import NumlibSurface.FacchineiPang.Chapter08.Section03.ForcingSteps
import NumlibSurface.FacchineiPang.Chapter08.Section03.ModifiedArmijo
import NumlibSurface.FacchineiPang.Chapter08.Section03.ModifiedGaussNewton
import NumlibSurface.FacchineiPang.Chapter08.Section03.QuadraticDirections
import NumlibSurface.FacchineiPang.Chapter08.Section03.QuadraticRate
import NumlibSurface.FacchineiPang.Chapter08.Section03.ResidualRates
import NumlibSurface.FacchineiPang.Chapter08.Section03.SemismoothArmijo
import NumlibSurface.FacchineiPang.Chapter08.Section03.SequenceCluster
import NumlibSurface.FacchineiPang.Chapter08.Section03.VerticalConvergence
import NumlibSurface.FacchineiPang.Chapter08.Section03.VerticalLineSearch
import NumlibSurface.FacchineiPang.Chapter08.Section04.ClarkeSteepest
import NumlibSurface.FacchineiPang.Chapter08.Section04.DirectionalTrustRegion
import NumlibSurface.FacchineiPang.Chapter08.Section04.RightDerivative

/-!
# Chapter 8. Global methods for nonsmooth equations

Dini stationarity, strict local optimality, dyadic line search, and subsequential
stationarity under a forcing-value condition.
-/
