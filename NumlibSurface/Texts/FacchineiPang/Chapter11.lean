/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section02.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section03.PotentialLimits
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section03.PotentialReduction
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.CoMonotoneForms
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.CoMonotoneRange
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Coercivity
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Differentiable
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Homotopy
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.KKTCoercivity
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.KKTExistence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.KKTGraph
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MatrixConditions
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MixedExistence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Monotone
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneDegree
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneExample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneExistence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.VerticalDimensionCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.VerticalExistence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.AffineAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.AffineExample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.AffineLimits
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.DoubleBarrier
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.Endpoint
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.KKTAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.KKTBlocks
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.KKTBounds
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedNewton
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.ModifiedKKT
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.ModifiedNCP
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.NCPAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.PositiveDefiniteness
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.PositiveDefinitenessCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.CentralSteps
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.RalphWrightAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.RalphWrightConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.SafeStep
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyMerit
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyWellDefined
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.ReducedSchur
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.SmoothedFischerBurmeister
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.SmoothedMixed
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.Consistency
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.CorrectedRates
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.CycleExistence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LineSearch
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LocalConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LocalNewton
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.OuterStationarity
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.Plus
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.PlusExamples
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.RateCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.SmoothingExamples

/-!
# Chapter 11. Interior-point and smoothing methods

Constrained equation existence, centered potential reduction, and
smoothing models with Clarke stationarity and density-based smoothings of the positive part.
-/
