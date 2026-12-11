/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section01.HyperplaneProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section01.ProjectionIterations
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section01.RotationExample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section01.WeightedProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.AffineTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.CurveSelection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Inexact
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.InexactCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.LinearExample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.LocallyAnalyticTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.PlanarDistanceTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.PolynomialTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.ScalarTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.SemianalyticTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.SubanalyticTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Trajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.UnconditionalCurveTrajectory
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section03.MaximalMonotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section03.ProximalPoint
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.DouglasRachford
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ForwardBackward
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ForwardBackwardCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ForwardBackwardModified
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ModifiedConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ModifiedSearch
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.MovingProjectionCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.StoppingCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.AsymmetricProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.CompositeSplitting
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.LargeMetric
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.ProjectionCriteria
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section06.AsymmetricProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section06.Extragradient
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section06.FixedPoint
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section06.ForwardBackward
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierBoundedness
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierExistence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierGeometry
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.Bregman
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BregmanProximal
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.EntropyExamples
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.EntropyScalar
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.EquationExistence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.FullRangeEquation
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.GradientLevels
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearConstraints
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearEquationExistence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearPenalty
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearProximal
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.RecessionComposition
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.SourceCorrections

/-!
# Chapter 12. Methods for monotone problems

Weighted projection, variable-step projection for cocoercive fields, and
extragradient and hyperplane projection under solution-based pseudomonotonicity.
Tikhonov trajectories include boundedness, selection, and inexact convergence.
Minty's maximal monotonicity theorem supplies resolvents for the relaxed
and inexact proximal point methods.
Douglas–Rachford splitting includes exact and inexact recurrences and the stopping test.
Forward–backward splitting includes convergence with summable errors, exact rates,
and estimates for the modified splitting method.
-/
