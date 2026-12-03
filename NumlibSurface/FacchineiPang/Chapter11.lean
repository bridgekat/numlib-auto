/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter11.Section02.Existence
import NumlibSurface.FacchineiPang.Chapter11.Section03.PotentialLimits
import NumlibSurface.FacchineiPang.Chapter11.Section03.PotentialReduction
import NumlibSurface.FacchineiPang.Chapter11.Section04.CoMonotoneForms
import NumlibSurface.FacchineiPang.Chapter11.Section04.CoMonotoneRange
import NumlibSurface.FacchineiPang.Chapter11.Section04.Coercivity
import NumlibSurface.FacchineiPang.Chapter11.Section04.Differentiable
import NumlibSurface.FacchineiPang.Chapter11.Section04.Homotopy
import NumlibSurface.FacchineiPang.Chapter11.Section04.KKTCoercivity
import NumlibSurface.FacchineiPang.Chapter11.Section04.KKTExistence
import NumlibSurface.FacchineiPang.Chapter11.Section04.KKTGraph
import NumlibSurface.FacchineiPang.Chapter11.Section04.MatrixConditions
import NumlibSurface.FacchineiPang.Chapter11.Section04.MixedExistence
import NumlibSurface.FacchineiPang.Chapter11.Section04.Monotone
import NumlibSurface.FacchineiPang.Chapter11.Section04.MonotoneExample
import NumlibSurface.FacchineiPang.Chapter11.Section04.MonotoneExistence
import NumlibSurface.FacchineiPang.Chapter11.Section04.VerticalExistence
import NumlibSurface.FacchineiPang.Chapter11.Section05.AffineAlgorithm
import NumlibSurface.FacchineiPang.Chapter11.Section05.AffineExample
import NumlibSurface.FacchineiPang.Chapter11.Section05.AffineLimits
import NumlibSurface.FacchineiPang.Chapter11.Section05.DoubleBarrier
import NumlibSurface.FacchineiPang.Chapter11.Section05.Endpoint
import NumlibSurface.FacchineiPang.Chapter11.Section05.KKTAlgorithm
import NumlibSurface.FacchineiPang.Chapter11.Section05.KKTBlocks
import NumlibSurface.FacchineiPang.Chapter11.Section05.KKTBounds
import NumlibSurface.FacchineiPang.Chapter11.Section05.MixedAlgorithm
import NumlibSurface.FacchineiPang.Chapter11.Section05.MixedNewton
import NumlibSurface.FacchineiPang.Chapter11.Section05.ModifiedKKT
import NumlibSurface.FacchineiPang.Chapter11.Section05.ModifiedNCP
import NumlibSurface.FacchineiPang.Chapter11.Section05.NCPAlgorithm
import NumlibSurface.FacchineiPang.Chapter11.Section05.PositiveDefiniteness
import NumlibSurface.FacchineiPang.Chapter11.Section05.PositiveDefinitenessCounterexample
import NumlibSurface.FacchineiPang.Chapter11.Section06.CentralSteps
import NumlibSurface.FacchineiPang.Chapter11.Section06.RalphWrightAlgorithm
import NumlibSurface.FacchineiPang.Chapter11.Section06.RalphWrightConvergence
import NumlibSurface.FacchineiPang.Chapter11.Section06.SafeStep
import NumlibSurface.FacchineiPang.Chapter11.Section08.Consistency
import NumlibSurface.FacchineiPang.Chapter11.Section08.Plus
import NumlibSurface.FacchineiPang.Chapter11.Section08.PlusExamples
import NumlibSurface.FacchineiPang.Chapter11.Section08.SmoothingExamples

/-!
# Chapter 11. Interior-point and smoothing methods

Constrained equation existence, centered potential reduction, and
smoothing models with Clarke stationarity and density-based smoothings of the positive part.
-/
