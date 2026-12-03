/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter12.Section01.HyperplaneProjection
import NumlibSurface.FacchineiPang.Chapter12.Section01.ProjectionIterations
import NumlibSurface.FacchineiPang.Chapter12.Section01.RotationExample
import NumlibSurface.FacchineiPang.Chapter12.Section01.WeightedProjection
import NumlibSurface.FacchineiPang.Chapter12.Section02.CurveSelection
import NumlibSurface.FacchineiPang.Chapter12.Section02.Inexact
import NumlibSurface.FacchineiPang.Chapter12.Section02.InexactCounterexample
import NumlibSurface.FacchineiPang.Chapter12.Section02.LinearExample
import NumlibSurface.FacchineiPang.Chapter12.Section02.Trajectory
import NumlibSurface.FacchineiPang.Chapter12.Section03.MaximalMonotonicity
import NumlibSurface.FacchineiPang.Chapter12.Section03.ProximalPoint
import NumlibSurface.FacchineiPang.Chapter12.Section04.DouglasRachford
import NumlibSurface.FacchineiPang.Chapter12.Section04.ForwardBackward
import NumlibSurface.FacchineiPang.Chapter12.Section04.ForwardBackwardCounterexample
import NumlibSurface.FacchineiPang.Chapter12.Section04.ForwardBackwardModified
import NumlibSurface.FacchineiPang.Chapter12.Section04.ModifiedConvergence
import NumlibSurface.FacchineiPang.Chapter12.Section04.ModifiedSearch
import NumlibSurface.FacchineiPang.Chapter12.Section04.StoppingCounterexample
import NumlibSurface.FacchineiPang.Chapter12.Section05.AsymmetricProjection
import NumlibSurface.FacchineiPang.Chapter12.Section05.CompositeSplitting
import NumlibSurface.FacchineiPang.Chapter12.Section05.LargeMetric
import NumlibSurface.FacchineiPang.Chapter12.Section05.ProjectionCriteria
import NumlibSurface.FacchineiPang.Chapter12.Section06.AsymmetricProjection
import NumlibSurface.FacchineiPang.Chapter12.Section06.Extragradient
import NumlibSurface.FacchineiPang.Chapter12.Section06.FixedPoint
import NumlibSurface.FacchineiPang.Chapter12.Section06.ForwardBackward
import NumlibSurface.FacchineiPang.Chapter12.Section07.BarrierAlgorithm
import NumlibSurface.FacchineiPang.Chapter12.Section07.BarrierBoundedness
import NumlibSurface.FacchineiPang.Chapter12.Section07.BarrierConvergence
import NumlibSurface.FacchineiPang.Chapter12.Section07.BarrierExistence
import NumlibSurface.FacchineiPang.Chapter12.Section07.BarrierGeometry
import NumlibSurface.FacchineiPang.Chapter12.Section07.Bregman
import NumlibSurface.FacchineiPang.Chapter12.Section07.BregmanProximal
import NumlibSurface.FacchineiPang.Chapter12.Section07.EntropyExamples
import NumlibSurface.FacchineiPang.Chapter12.Section07.EntropyScalar
import NumlibSurface.FacchineiPang.Chapter12.Section07.EquationExistence
import NumlibSurface.FacchineiPang.Chapter12.Section07.FullRangeEquation
import NumlibSurface.FacchineiPang.Chapter12.Section07.GradientLevels
import NumlibSurface.FacchineiPang.Chapter12.Section07.LinearConstraints
import NumlibSurface.FacchineiPang.Chapter12.Section07.LinearEquationExistence
import NumlibSurface.FacchineiPang.Chapter12.Section07.LinearPenalty
import NumlibSurface.FacchineiPang.Chapter12.Section07.LinearProximal
import NumlibSurface.FacchineiPang.Chapter12.Section07.RecessionComposition
import NumlibSurface.FacchineiPang.Chapter12.Section07.SourceCorrections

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
