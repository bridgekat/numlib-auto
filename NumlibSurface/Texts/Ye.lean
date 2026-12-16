/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section02
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter01.Section03.Complementarity
import NumlibSurface.Texts.Ye.Chapter01.Section03.ComplementarityExtensions
import NumlibSurface.Texts.Ye.Chapter01.Section03.NonlinearComplementarity
import NumlibSurface.Texts.Ye.Chapter01.Section03.NonlinearComplementarityBasics
import NumlibSurface.Texts.Ye.Chapter01.Section03.NonlinearProgram
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteDuality
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteOptimality
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteStrongDuality
import NumlibSurface.Texts.Ye.Chapter01.Section04
import NumlibSurface.Texts.Ye.Chapter01.Section05
import NumlibSurface.Texts.Ye.Chapter01.Section05.GaussianElimination
import NumlibSurface.Texts.Ye.Chapter01.Section05.GaussianSolve
import NumlibSurface.Texts.Ye.Chapter02.Section01
import NumlibSurface.Texts.Ye.Chapter02.Section01.AffineEllipsoidImage
import NumlibSurface.Texts.Ye.Chapter02.Section01.CentroidCut
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoid
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoidGeometry
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoidInterval
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoidShape
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnCentralCut
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnCutScalar
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnDilation
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnExistence
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnUniqueness
import NumlibSurface.Texts.Ye.Chapter02.Section01.LoewnerContraction
import NumlibSurface.Texts.Ye.Chapter02.Section01.LoewnerExistence
import NumlibSurface.Texts.Ye.Chapter02.Section01.LoewnerUniqueness
import NumlibSurface.Texts.Ye.Chapter02.Section01.ShallowCap
import NumlibSurface.Texts.Ye.Chapter02.Section02
import NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticCentralCut
import NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticExamples
import NumlibSurface.Texts.Ye.Chapter02.Section02.SlackEllipsoid
import NumlibSurface.Texts.Ye.Chapter02.Section02.SlackMeasure
import NumlibSurface.Texts.Ye.Chapter02.Section02.SlackMeasureBall
import NumlibSurface.Texts.Ye.Chapter02.Section03
import NumlibSurface.Texts.Ye.Chapter02.Section03.PrimalEllipsoid
import NumlibSurface.Texts.Ye.Chapter02.Section04
import NumlibSurface.Texts.Ye.Chapter02.Section04.LCPPotentialInterior
import NumlibSurface.Texts.Ye.Chapter02.Section04.LPPotentialInterior
import NumlibSurface.Texts.Ye.Chapter02.Section04.PotentialLevelSetClosure
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefiniteGapSublevel
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialClosure
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialGap
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialInterior
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter02.Section05.CentralPotentialEquality
import NumlibSurface.Texts.Ye.Chapter02.Section05.LPBarrier
import NumlibSurface.Texts.Ye.Chapter02.Section05.LPCentralOptimalFace
import NumlibSurface.Texts.Ye.Chapter02.Section05.LPDualLowerLevelCenter
import NumlibSurface.Texts.Ye.Chapter02.Section05.NonlinearCentralPath
import NumlibSurface.Texts.Ye.Chapter02.Section05.NonlinearCentralPathCounterexample
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralConvergence
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralConvergencePairs
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralExistence
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralProgress
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralRank
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralUniqueness
import NumlibSurface.Texts.Ye.Chapter02.Section07.MovingAnalyticCenter
import NumlibSurface.Texts.Ye.Chapter03.Section01
import NumlibSurface.Texts.Ye.Chapter03.Section01.Proximity
import NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSection
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionExact
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionProgress
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionTermination
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton
import NumlibSurface.Texts.Ye.Chapter03.Section02.Potential
import NumlibSurface.Texts.Ye.Chapter03.Section03.AffineScalingPotential
import NumlibSurface.Texts.Ye.Chapter03.Section03.Newton
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialSteps
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialTermination
import NumlibSurface.Texts.Ye.Chapter03.Section04.Newton
import NumlibSurface.Texts.Ye.Chapter03.Section04.Potential
import NumlibSurface.Texts.Ye.Chapter03.Section04.PotentialTermination
import NumlibSurface.Texts.Ye.Chapter04.Section01.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section01.ObjectiveLevel
import NumlibSurface.Texts.Ye.Chapter04.Section01.NearCentralPotential
import NumlibSurface.Texts.Ye.Chapter04.Section01.PotentialBounds
import NumlibSurface.Texts.Ye.Chapter04.Section01.ProjectedStep
import NumlibSurface.Texts.Ye.Chapter04.Section01.Projective
import NumlibSurface.Texts.Ye.Chapter04.Section01.Termination
import NumlibSurface.Texts.Ye.Chapter04.Section02.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section02.PotentialProgress
import NumlibSurface.Texts.Ye.Chapter04.Section02.RepeatedSlacks
import NumlibSurface.Texts.Ye.Chapter04.Section02.Termination
import NumlibSurface.Texts.Ye.Chapter04.Section03
import NumlibSurface.Texts.Ye.Chapter04.Section03.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section03.LineSearch
import NumlibSurface.Texts.Ye.Chapter04.Section03.Reduction
import NumlibSurface.Texts.Ye.Chapter04.Section04
import NumlibSurface.Texts.Ye.Chapter04.Section04.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section04.SymmetricStep
import NumlibSurface.Texts.Ye.Chapter04.Section05
import NumlibSurface.Texts.Ye.Chapter04.Section05.Neighborhood
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector
import NumlibSurface.Texts.Ye.Chapter04.Section05.WideNeighborhood
import NumlibSurface.Texts.Ye.Chapter04.Section05.WideNeighborhoodStep
import NumlibSurface.Texts.Ye.Chapter04.Section06
import NumlibSurface.Texts.Ye.Chapter04.Section06.Convergence
import NumlibSurface.Texts.Ye.Chapter04.Section06.SmallStep
import NumlibSurface.Texts.Ye.Chapter04.Section07.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section07.LineSearch
import NumlibSurface.Texts.Ye.Chapter04.Section07.Newton
import NumlibSurface.Texts.Ye.Chapter04.Section07.Potential
import NumlibSurface.Texts.Ye.Chapter04.Section07.Termination
import NumlibSurface.Texts.Ye.Chapter05.Section01
import NumlibSurface.Texts.Ye.Chapter05.Section01.FiniteSelectiveRun
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveComplexity
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveDescent
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveDirection
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveInverse
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveRun
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveSearch
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveSearchCounterexample
import NumlibSurface.Texts.Ye.Chapter05.Section02.BasicCoordinates
import NumlibSurface.Texts.Ye.Chapter05.Section02.CheckpointTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseCompatibleLSE
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseCompatibleProjection
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseNewtonDirection
import NumlibSurface.Texts.Ye.Chapter05.Section02.DensePredictorCorrector
import NumlibSurface.Texts.Ye.Chapter05.Section02.DensePredictorRun
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseProjection
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedCondition
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedSize
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.Encoding
import NumlibSurface.Texts.Ye.Chapter05.Section02.ExactPredictorRay
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveBinary
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveCompatibleBinary
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveWork
import NumlibSurface.Texts.Ye.Chapter05.Section02.Formulas
import NumlibSurface.Texts.Ye.Chapter05.Section02.Projection
import NumlibSurface.Texts.Ye.Chapter05.Section02.Support
import NumlibSurface.Texts.Ye.Chapter05.Section02.Termination
import NumlibSurface.Texts.Ye.Chapter05.Section03
import NumlibSurface.Texts.Ye.Chapter05.Section03.CentralExistence
import NumlibSurface.Texts.Ye.Chapter05.Section03.CentralUniqueness
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousAffineRounding
import NumlibSurface.Texts.Ye.Chapter05.Section03.CoordinateBounds
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCentralCap
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCentralCapRecovery
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDenseExact
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDenseRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicChart
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicStep
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicTermination
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousEncodedRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousEncodedStep
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapMargin
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapRadius
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapRecovery
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapSelective
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerMargin
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousListedChartSolve
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRoundedMagnitude
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousMaxStep
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRationalFace
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRationalSolve
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRoundingPrecision
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousSplitStandard
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousWeightedRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousWeightedTermination
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonDirections
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRay
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRun
import NumlibSurface.Texts.Ye.Chapter05.Section03.OneRowCentralCap
import NumlibSurface.Texts.Ye.Chapter05.Section03.OneWideIntegerRow
import NumlibSurface.Texts.Ye.Chapter05.Section03.Optimum
import NumlibSurface.Texts.Ye.Chapter05.Section03.RationalHomogeneousIterates
import NumlibSurface.Texts.Ye.Chapter05.Section03.RationalHomogeneousPredictor
import NumlibSurface.Texts.Ye.Chapter05.Section03.SkewProgram
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseIntegerMargin
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseInverseBound
import NumlibSurface.Texts.Ye.Chapter05.Section03.StrictComplementarity
import NumlibSurface.Texts.Ye.Chapter05.Section04
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedDirectionBound
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedEnvelope
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedNewton
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedRadius
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedTermination
import NumlibSurface.Texts.Ye.Chapter05.Section04.IntegerRadius
import NumlibSurface.Texts.Ye.Chapter05.Section04.Iteration
import NumlibSurface.Texts.Ye.Chapter05.Section04.Projection
import NumlibSurface.Texts.Ye.Chapter05.Section04.StepBound
import NumlibSurface.Texts.Ye.Chapter06.Section01
import NumlibSurface.Texts.Ye.Chapter06.Section01.AxialBeta
import NumlibSurface.Texts.Ye.Chapter06.Section01.GaussianQuartic
import NumlibSurface.Texts.Ye.Chapter06.Section01.OneStepProgress
import NumlibSurface.Texts.Ye.Chapter06.Section01.OrthogonalSphere
import NumlibSurface.Texts.Ye.Chapter06.Section01.ProjectionConcentration
import NumlibSurface.Texts.Ye.Chapter06.Section01.ProjectionEuclideanBound
import NumlibSurface.Texts.Ye.Chapter06.Section01.ProjectionGeometry
import NumlibSurface.Texts.Ye.Chapter06.Section01.RandomSubspaces
import NumlibSurface.Texts.Ye.Chapter06.Section01.SphericalConcentration
import NumlibSurface.Texts.Ye.Chapter06.Section01.TransverseSphere
import NumlibSurface.Texts.Ye.Chapter06.Section02
import NumlibSurface.Texts.Ye.Chapter06.Section02.BasicFeasiblePartition
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianDilationBounds
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianFeasibilityProbability
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianGeneralPosition
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianInhomogeneousFeasibility
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianRotation
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianTranslation
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessGeometry
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessProbability
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessShell
import NumlibSurface.Texts.Ye.Chapter06.Section02.IndependentPolynomialBounds
import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousFeasibility
import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousPhaseOne
import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousSupportCounterexample
import NumlibSurface.Texts.Ye.Chapter06.Section02.PhaseOneDecision
import NumlibSurface.Texts.Ye.Chapter06.Section02.ShiftedGaussian
import NumlibSurface.Texts.Ye.Chapter06.Section02.SignArrangements
import NumlibSurface.Texts.Ye.Chapter06.Section03.AffineSupportCorrection
import NumlibSurface.Texts.Ye.Chapter06.Section03.ExtremeDensities
import NumlibSurface.Texts.Ye.Chapter06.Section03.GaussianBlocks
import NumlibSurface.Texts.Ye.Chapter06.Section03.GaussianMinor
import NumlibSurface.Texts.Ye.Chapter06.Section03.ProjectionBound
import NumlibSurface.Texts.Ye.Chapter06.Section03.Projections
import NumlibSurface.Texts.Ye.Chapter06.Section03.SquareMinor
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddCondition
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddDegenerateModel
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddExpectedBudget
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddExpectedTermination
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddIterationBudget
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddMinimumCounterexample
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddPlantedExpectations
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddTermination
import NumlibSurface.Texts.Ye.Chapter07.Section01
import NumlibSurface.Texts.Ye.Chapter07.Section02
import NumlibSurface.Texts.Ye.Chapter07.Section02.Convergence
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBound
import NumlibSurface.Texts.Ye.Chapter07.Section02.PredictorStep
import NumlibSurface.Texts.Ye.Chapter07.Section02.Uncapped
import NumlibSurface.Texts.Ye.Chapter07.Section02.WeightedMinima
import NumlibSurface.Texts.Ye.Chapter07.Section03.Convergence
import NumlibSurface.Texts.Ye.Chapter07.Section03.Corrector
import NumlibSurface.Texts.Ye.Chapter07.Section03.DirectionBound
import NumlibSurface.Texts.Ye.Chapter07.Section03.MonotoneBlocks
import NumlibSurface.Texts.Ye.Chapter07.Section03.Predictor
import NumlibSurface.Texts.Ye.Chapter07.Section03.Run
import NumlibSurface.Texts.Ye.Chapter07.Section03.ScalarExample
import NumlibSurface.Texts.Ye.Chapter07.Section03.Support
import NumlibSurface.Texts.Ye.Chapter07.Section03.WeightedMinima
import NumlibSurface.Texts.Ye.Chapter07.Section04.GeometricQuadratic
import NumlibSurface.Texts.Ye.Chapter07.Section04.RepeatedPredictor
import NumlibSurface.Texts.Ye.Chapter07.Section04.RepeatedPredictorExample
import NumlibSurface.Texts.Ye.Chapter07.Section04.ScheduledPredictor
import NumlibSurface.Texts.Ye.Chapter07.Section04.ShrinkingPredictor
import NumlibSurface.Texts.Ye.Chapter08.Section01.FirstTerminal
import NumlibSurface.Texts.Ye.Chapter08.Section01.Initialization
import NumlibSurface.Texts.Ye.Chapter08.Section01.Recursion
import NumlibSurface.Texts.Ye.Chapter08.Section01.Successor
import NumlibSurface.Texts.Ye.Chapter08.Section02.ApproximateCentralCut
import NumlibSurface.Texts.Ye.Chapter08.Section02.BallPotentialLowerBound
import NumlibSurface.Texts.Ye.Chapter08.Section02.CentralCutUpdate
import NumlibSurface.Texts.Ye.Chapter08.Section02.ComparisonHessian
import NumlibSurface.Texts.Ye.Chapter08.Section02.ComparisonRadiusSum
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneAlgorithm
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneQueryBound
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneStoppingBound
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneTermination
import NumlibSurface.Texts.Ye.Chapter08.Section02.SubgradientCut
import NumlibSurface.Texts.Ye.Chapter08.Section03
import NumlibSurface.Texts.Ye.Chapter08.Section03.LineSearch
import NumlibSurface.Texts.Ye.Chapter08.Section03.Newton
import NumlibSurface.Texts.Ye.Chapter08.Section03.NewtonAlgorithm
import NumlibSurface.Texts.Ye.Chapter08.Section03.NewtonReduction
import NumlibSurface.Texts.Ye.Chapter08.Section04
import NumlibSurface.Texts.Ye.Chapter08.Section04.HomogeneousCentralCounterexample
import NumlibSurface.Texts.Ye.Chapter08.Section04.HomogeneousCentralEndpoint
import NumlibSurface.Texts.Ye.Chapter08.Section04.CentralPath
import NumlibSurface.Texts.Ye.Chapter08.Section04.GlobalScaledLipschitz
import NumlibSurface.Texts.Ye.Chapter08.Section04.Homogeneous
import NumlibSurface.Texts.Ye.Chapter08.Section04.Infeasibility
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonClusters
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonIteration
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonNeighborhood
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonStep
import NumlibSurface.Texts.Ye.Chapter08.Section04.ScaledLipschitz
import NumlibSurface.Texts.Ye.Chapter08.Section04.UniformNewtonComplexity
import NumlibSurface.Texts.Ye.Chapter08.Section04.WeakInfeasibility
import NumlibSurface.Texts.Ye.Chapter09.Section01
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthAlgorithm
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthAnalyticCenter
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthBisection
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDualCutoff
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDualLimit
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDuality
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthExamples
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthFactorStep
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthInactiveGoods
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthIrreducibility
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthNewton
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthOptimalFactors
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthPotential
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthProgress
import NumlibSurface.Texts.Ye.Chapter09.Section02
import NumlibSurface.Texts.Ye.Chapter09.Section02.CertificateClasses
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionClasses
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionGeometry
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionRun
import NumlibSurface.Texts.Ye.Chapter09.Section02.DenseNormalSolve
import NumlibSurface.Texts.Ye.Chapter09.Section02.DiagonalCondition
import NumlibSurface.Texts.Ye.Chapter09.Section02.Examples
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixCondition
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixNumber
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixRun
import NumlibSurface.Texts.Ye.Chapter09.Section02.PolynomialBudget
import NumlibSurface.Texts.Ye.Chapter09.Section02.ProjectedStep
import NumlibSurface.Texts.Ye.Chapter09.Section02.RowSufficiency
import NumlibSurface.Texts.Ye.Chapter09.Section02.SmallResidual
import NumlibSurface.Texts.Ye.Chapter09.Section03
import NumlibSurface.Texts.Ye.Chapter09.Section03.AffineDyadicRounding
import NumlibSurface.Texts.Ye.Chapter09.Section03.ApproximateLinearization
import NumlibSurface.Texts.Ye.Chapter09.Section03.BasicOptimalPurification
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseEncodedCappedLcpRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseEncodedPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseGlcpRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseLcpProbe
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseLcpRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseRationalFarkas
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseRationalGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.Descent
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedInitialPotential
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseICertificate
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIFaceStart
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIOracle
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedProjectionWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedSumCap
import NumlibSurface.Texts.Ye.Chapter09.Section03.Examples
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpAffineRound
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpDenseRoundedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpEncodedGap
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpExecutableRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpListedRoundedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpRoundedEncodedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpStepWidths
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpWithListedChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpNativeCappedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerAffineChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerOptimalPhaseIQuery
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerPhaseIQueries
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerPurification
import NumlibSurface.Texts.Ye.Chapter09.Section03.IterationBudget
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedAffineChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.Nonpositive
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseICappedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseIFace
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalAffineRound
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalBinaryPrimitive
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalBitAccounting
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalEliminationArithmetic
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalNormalizationCost
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalGramWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpLinearizedDual
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpFaceLayout
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpNativeSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalPhaseIQuery
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalProjectionOperationsWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalSchurWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalSquareWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalStep
import NumlibSurface.Texts.Ye.Chapter09.Section03.RelativeRounding
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedCappedGlcp
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedEncodedLcp
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedLcpBudget
import NumlibSurface.Texts.Ye.Chapter09.Section03.RowSufficient
import NumlibSurface.Texts.Ye.Chapter09.Section03.Run
import NumlibSurface.Texts.Ye.Chapter09.Section03.SmallResidual
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCap
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCapStationarity
import NumlibSurface.Texts.Ye.Chapter09.Section04.ActiveCurvature
import NumlibSurface.Texts.Ye.Chapter09.Section04.Algorithm
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateBall
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateIteration
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateRun
import NumlibSurface.Texts.Ye.Chapter09.Section04.Approximation
import NumlibSurface.Texts.Ye.Chapter09.Section04.ArithmeticBudget
import NumlibSurface.Texts.Ye.Chapter09.Section04.BallStep
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseCertifiedIteration
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseCorrection
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseInitializedRun
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseMultiplierProbe
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseMultiplierRecovery
import NumlibSurface.Texts.Ye.Chapter09.Section04.DensePreparation
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseRunCost
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseStepSelection
import NumlibSurface.Texts.Ye.Chapter09.Section04.Descent
import NumlibSurface.Texts.Ye.Chapter09.Section04.ExactMinimumWeight
import NumlibSurface.Texts.Ye.Chapter09.Section04.FullArithmeticBound
import NumlibSurface.Texts.Ye.Chapter09.Section04.InteriorGap
import NumlibSurface.Texts.Ye.Chapter09.Section04.KktStopping
import NumlibSurface.Texts.Ye.Chapter09.Section04.LowerEstimate
import NumlibSurface.Texts.Ye.Chapter09.Section04.MultiplierSearch
import NumlibSurface.Texts.Ye.Chapter09.Section04.ShiftedCandidate
import NumlibSurface.Texts.Ye.Chapter09.Section04.ShiftedSolves
import NumlibSurface.Texts.Ye.Chapter09.Section05.Arcsine
import NumlibSurface.Texts.Ye.Chapter09.Section05.ArcsineCovariance
import NumlibSurface.Texts.Ye.Chapter09.Section05.BoxRelaxation
import NumlibSurface.Texts.Ye.Chapter09.Section05.Homogenization
import NumlibSurface.Texts.Ye.Chapter09.Section05.RoundingApproximation
import NumlibSurface.Texts.Ye.Chapter09.Section05.RoundingSuccess
import NumlibSurface.Texts.Ye.Chapter09.Section05.SignCorrelation
import NumlibSurface.Texts.Ye.Chapter09.Section05.SignRounding
import NumlibSurface.Texts.Ye.Chapter09.Section05.SphericalCorrelation
import NumlibSurface.Texts.Ye.Chapter10.Section01
import NumlibSurface.Texts.Ye.Chapter10.Section02
import NumlibSurface.Texts.Ye.Chapter10.Section02.NetworkExercise
import NumlibSurface.Texts.Ye.Chapter10.Section02.NetworkPreconditioner
import NumlibSurface.Texts.Ye.Chapter10.Section02.NumericalFactorization
import NumlibSurface.Texts.Ye.Chapter10.Section02.SparseOrdering
import NumlibSurface.Texts.Ye.Chapter10.Section03
import NumlibSurface.Texts.Ye.Chapter10.Section03.ArithmeticStep
import NumlibSurface.Texts.Ye.Chapter10.Section03.CoefficientBounds
import NumlibSurface.Texts.Ye.Chapter10.Section03.Convergence
import NumlibSurface.Texts.Ye.Chapter10.Section03.CurveRemainder
import NumlibSurface.Texts.Ye.Chapter10.Section03.FactoredMethod
import NumlibSurface.Texts.Ye.Chapter10.Section03.StepBound
import NumlibSurface.Texts.Ye.Chapter10.Section04
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisPerturbation
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisStability
import NumlibSurface.Texts.Ye.Chapter10.Section05.DualPivots
import NumlibSurface.Texts.Ye.Chapter10.Section05.OptimalPivotPhases
import NumlibSurface.Texts.Ye.Chapter10.Section05.PartitionCounterexample
import NumlibSurface.Texts.Ye.Chapter10.Section05.PrimalPivotCounterexample
import NumlibSurface.Texts.Ye.Chapter10.Section05.PrimalPivots
import NumlibSurface.Texts.Ye.Chapter10.Section05.RationalBasisThreshold

/-!
# Yinyu Ye, *Interior Point Algorithms: Theory and Analysis*

This library formalizes the numbered results of the monograph [ye1997interior] (1997 edition).
The book develops interior-point methods for linear programming and its extensions: the geometry
of convex inequalities, analytic centers, potential functions and central paths (Chapters 1–2);
algorithms that compute analytic centers (Chapter 3); Karmarkar's algorithm, path-following,
potential-reduction, predictor–corrector and affine scaling methods for linear programming
(Chapter 4); their worst-case, average-case and asymptotic analysis, including the homogeneous
self-dual method (Chapters 5–7); semidefinite, convex and monotone complementarity problems
(Chapter 8); nonconvex problems such as the general linear complementarity problem and indefinite
quadratic programming (Chapter 9); and implementation issues (Chapter 10). The proofs use the
backbone modules `Numlib.LinearAlgebra.Matrix`, `Numlib.Analysis.Matrix`,
`Numlib.Analysis.Convex`, `Numlib.Analysis.Variational`, `Numlib.NumericalLinearAlgebra.Direct`
and `Numlib.Optimization.InteriorPoint`.

## Coverage

The book has 166 numbered items besides examples: 72 theorems, 38 lemmas, 17 propositions,
12 corollaries, 7 definitions, 6 assumptions and 14 algorithms. All 166 are formalized, together
with the numbered equations and unnumbered claims that their statements use; Algorithm 5.2 and
Theorem 5.14 are formalized in a corrected form (see below). Of the 30 numbered examples, Examples
2.1–2.3 and 9.1–9.6 are formalized. Exercises are formalized only where the text uses them, for
example Exercises 2.10, 2.13, 5.4, 6.4, 10.1, 10.3 and 10.4. The introduction, the notes sections
and the numerical experiments are out of scope.

## Contents

Each row names a section of the book by its number; the module doc comments give the section
titles. A section is split over several modules where its results are long.

| Source | Module | Subject |
|---|---|---|
| §1.2 | `Chapter01.Section02` | Theorems 1.1–1.4, Propositions 1.5–1.6, §1.2.4 inequalities |
| §1.3 | `Chapter01.Section03` | Theorems 1.7–1.15 and 1.18 |
| §1.3.6 | `Chapter01.Section03.QuadraticProgram` | QP KKT conditions |
| §1.3.7 | `Chapter01.Section03.Complementarity` | Theorem 1.16 |
| §1.3.7 | `Chapter01.Section03.ComplementarityExtensions` | generalized LCP, Assumptions 9.5–9.6 |
| §1.3.8 | `Chapter01.Section03.SemidefiniteDuality` | Theorem 1.17 |
| §1.3.8 | `Chapter01.Section03.SemidefiniteStrongDuality` | Corollary 1.19, Theorem 1.20 |
| §1.3.9 | `Chapter01.Section03.NonlinearProgram` | Theorem 1.21 |
| §1.3.10 | `Chapter01.Section03.NonlinearComplementarity` | Theorem 1.22 |
| §1.4 | `Chapter01.Section04` | Definitions 1.1–1.3 |
| §1.5 | `Chapter01.Section05` | §1.5.1–1.5.5 |
| §2.1.1 | `Chapter02.Section01.CentroidCut` | Theorem 2.1 |
| §2.1.2 | `Chapter02.Section01.JohnExistence` | Theorem 2.2, existence |
| §2.1.2 | `Chapter02.Section01.JohnUniqueness` | Theorem 2.2, uniqueness |
| §2.1.2 | `Chapter02.Section01.JohnDilation` | Theorem 2.2, dilation |
| §2.1.2 | `Chapter02.Section01.JohnCentralCut` | Theorem 2.3 |
| §2.1.2 | `Chapter02.Section01.LoewnerExistence` | Theorem 2.4, existence |
| §2.1.2 | `Chapter02.Section01.LoewnerUniqueness` | Theorem 2.4, uniqueness |
| §2.1.2 | `Chapter02.Section01.LoewnerContraction` | Theorem 2.4, contraction |
| §2.1.2 | `Chapter02.Section01.HalfEllipsoid` | Theorem 2.5, formula after Theorem 2.5 |
| §2.2 | `Chapter02.Section02` | Theorem 2.7, Corollaries 2.8–2.9 |
| §2.2 | `Chapter02.Section02.AnalyticExamples` | Examples 2.1–2.3 |
| §2.2 | `Chapter02.Section02.SlackEllipsoid` | Theorem 2.6 |
| §2.2.3 | `Chapter02.Section02.AnalyticCentralCut` | Theorem 2.10, Corollary 2.11 |
| §2.3 | `Chapter02.Section03` | Theorem 2.12 |
| §2.4 | `Chapter02.Section04` | Theorem 2.13, Corollaries 2.14–2.15, Exercise 2.10 |
| §2.5 | `Chapter02.Section05` | Theorems 2.16–2.18, Corollaries 2.19–2.20 |
| §2.7 | `Chapter02.Section07.MovingAnalyticCenter` | Exercise 2.13 |
| §3.1 | `Chapter03.Section01` | Lemma 3.1 |
| §3.1 | `Chapter03.Section01.Proximity` | Theorem 3.2 |
| §3.2.1 | `Chapter03.Section02.Newton` | Theorem 3.3 |
| §3.2.2 | `Chapter03.Section02.Potential` | Theorem 3.4 |
| §3.2.3 | `Chapter03.Section02.CentralSectionExact` | Algorithm 3.1 |
| §3.2.3 | `Chapter03.Section02.CentralSection` | Lemma 3.5, Algorithm 3.2 |
| §3.2.3 | `Chapter03.Section02.CentralSectionProgress` | Lemma 3.6 |
| §3.2.3 | `Chapter03.Section02.CentralSectionTermination` | Theorem 3.7 |
| §3.3.1 | `Chapter03.Section03.Newton` | Corollary 3.8 |
| §3.3.2 | `Chapter03.Section03.PotentialSteps` | Equation (3.14) |
| §3.3.2 | `Chapter03.Section03.PotentialTermination` | Theorem 3.9 |
| §3.3.3 | `Chapter03.Section03.AffineScalingPotential` | Theorem 3.10 |
| §3.4.1 | `Chapter03.Section04.Newton` | Theorem 3.11 |
| §3.4.2 | `Chapter03.Section04.Potential` | Lemma 3.12, Theorem 3.13 |
| §4.1 | `Chapter04.Section01.Algorithm` | Algorithm 4.1, Equations (4.1)–(4.9) |
| §4.1 | `Chapter04.Section01.ProjectedStep` | Lemma 4.1 |
| §4.1 | `Chapter04.Section01.PotentialBounds` | Proposition 4.2 |
| §4.1 | `Chapter04.Section01.NearCentralPotential` | Corollary 4.3 |
| §4.1 | `Chapter04.Section01.Termination` | Theorem 4.4 |
| §4.2 | `Chapter04.Section02.Algorithm` | Algorithm 4.2 |
| §4.2 | `Chapter04.Section02.RepeatedSlacks` | Lemma 4.5 |
| §4.2 | `Chapter04.Section02.PotentialProgress` | Lemma 4.6 |
| §4.2 | `Chapter04.Section02.Termination` | Theorem 4.7 |
| §4.3 | `Chapter04.Section03` | Equations (4.10)–(4.13), Lemma 4.8 |
| §4.3 | `Chapter04.Section03.Reduction` | Theorem 4.9 |
| §4.3 | `Chapter04.Section03.Algorithm` | Algorithm 4.3, Corollary 4.10 |
| §4.4 | `Chapter04.Section04` | Equations (4.17)–(4.18), Lemma 4.12 |
| §4.4 | `Chapter04.Section04.SymmetricStep` | Lemma 4.11 |
| §4.4 | `Chapter04.Section04.Algorithm` | Algorithm 4.4, Theorem 4.13 |
| §4.5 | `Chapter04.Section05` | Lemmas 4.14–4.15, Equations (4.19)–(4.21) |
| §4.5.1 | `Chapter04.Section05.PredictorCorrector` | Algorithm 4.5, Lemmas 4.16–4.17 |
| §4.5.1 | `Chapter04.Section05.PredictorCorrector` | Theorem 4.18 |
| §4.5.2 | `Chapter04.Section05.WideNeighborhoodStep` | Lemma 4.19, Equation (4.28) |
| §4.5.2 | `Chapter04.Section05.WideNeighborhood` | Algorithm 4.6, Theorem 4.20 |
| §4.6 | `Chapter04.Section06` | Assumption 4.1, Definition 4.1, Lemmas 4.23–4.24, Theorem 4.22 |
| §4.6 | `Chapter04.Section06` | Proposition 4.21 |
| §4.6 | `Chapter04.Section06.Convergence` | Theorems 4.25–4.26 |
| §4.7 | `Chapter04.Section07.Algorithm` | Equation (4.39), potential reduction for monotone LCP |
| §4.7 | `Chapter04.Section07.Termination` | its complexity |
| §5.1 | `Chapter05.Section01` | Lemma 5.1, Equations (5.1)–(5.2) |
| §5.1 | `Chapter05.Section01.SelectiveRun` | Algorithm 5.1 |
| §5.1 | `Chapter05.Section01.SelectiveComplexity` | Theorem 5.2 |
| §5.2.1 | `Chapter05.Section02.Support` | Equations (5.3)–(5.8), Theorem 5.3 |
| §5.2.2 | `Chapter05.Section02.Termination` | (PP), (DP), Theorem 5.4 |
| §5.2.2 | `Chapter05.Section02.DenseTermination` | Theorem 5.4, arithmetic counts |
| §5.2.2 | `Chapter05.Section02.EncodedSize` | Exercise 5.4 |
| §5.3.1 | `Chapter05.Section03` | Equations (5.9)–(5.13), Theorems 5.6–5.7, Corollary 5.8 |
| §5.3.1 | `Chapter05.Section03.SkewProgram` | Proposition 5.5 |
| §5.3.2 | `Chapter05.Section03.CentralUniqueness` | Theorem 5.9 |
| §5.3.2 | `Chapter05.Section03.HomogeneousMaxStep` | Equations (5.14)–(5.16) |
| §5.3.2 | `Chapter05.Section03.HomogeneousDenseExact` | Theorem 5.10, Corollary 5.11 |
| §5.3.2 | `Chapter05.Section03.HomogeneousIntegerRun` | Theorem 5.10, Corollary 5.11 (integers) |
| §5.3.3 | `Chapter05.Section03.CoordinateBounds` | Theorem 5.12 |
| §5.4 | `Chapter05.Section04` | Theorem 5.13 |
| §5.4 | `Chapter05.Section04.Iteration` | Algorithm 5.2, Lemma 5.15 |
| §5.4 | `Chapter05.Section04.CorrectedTermination` | Theorem 5.14 |
| §5.4 | `Chapter05.Section04.Projection` | Lemma 5.16 |
| §6.1 | `Chapter06.Section01` | Lemma 6.1 |
| §6.1 | `Chapter06.Section01.OneStepProgress` | Corollary 6.2 |
| §6.1.1 | `Chapter06.Section01.RandomSubspaces` | Assumption 6.1 |
| §6.1.2 | `Chapter06.Section01.ProjectionEuclideanBound` | Theorem 6.3 |
| §6.1.2 | `Chapter06.Section01.AxialBeta` | Lemma 6.4 |
| §6.1.2 | `Chapter06.Section01.SphericalConcentration` | Lemma 6.5 |
| §6.2 | `Chapter06.Section02` | Equations (6.5), (6.6), (6.11) |
| §6.2 | `Chapter06.Section02.PhaseOneDecision` | Theorem 6.6 |
| §6.2.1 | `Chapter06.Section02.IndependentPolynomialBounds` | Propositions 6.7–6.8 |
| §6.2.1 | `Chapter06.Section02.ShiftedGaussian` | Propositions 6.9–6.10, Exercise 6.4 |
| §6.2.2 | `Chapter06.Section02.GaussianFeasibilityProbability` | Corollaries 6.11–6.12 |
| §6.2.2 | `Chapter06.Section02.GaussianGeneralPosition` | Theorem 6.13 |
| §6.2.2 | `Chapter06.Section02.BasicFeasiblePartition` | Lemma 6.14 |
| §6.2.2 | `Chapter06.Section02.GaussianWitnessProbability` | Theorems 6.15–6.16 |
| §6.2.2 | `Chapter06.Section02.GaussianInhomogeneousFeasibility` | (6.14), Corollary 6.17 |
| §6.3.1 | `Chapter06.Section03.Threshold` | Lemma 6.18 |
| §6.3.1 | `Chapter06.Section03.Projections` | problems (PP1) and (DP1) |
| §6.3.1 | `Chapter06.Section03.ProjectionBound` | Equations (6.20), (6.23), (6.26), Lemma 6.19 |
| §6.3.2 | `Chapter06.Section03.ToddDegenerateModel` | Equation (6.27), Proposition 6.20 |
| §6.3.2 | `Chapter06.Section03.ToddTermination` | Equation (6.28), Lemma 6.21 |
| §6.3.2 | `Chapter06.Section03.ExtremeDensities` | Lemma 6.22 |
| §6.3.2 | `Chapter06.Section03.ToddExpectedTermination` | Theorem 6.23 |
| §7.1 | `Chapter07.Section01` | Proposition 7.1, Definition 7.1, average order, error functions |
| §7.2.1 | `Chapter07.Section02` | Lemma 7.2 |
| §7.2.1 | `Chapter07.Section02.DirectionBlocks` | Lemma 7.3 |
| §7.2.1 | `Chapter07.Section02.WeightedMinima` | Lemma 7.4 |
| §7.2.2 | `Chapter07.Section02.DirectionBound` | Theorem 7.5 |
| §7.2.2 | `Chapter07.Section02.Convergence` | Theorem 7.6 |
| §7.3.1 | `Chapter07.Section03.Support` | Assumption 7.1, Lemma 7.8 |
| §7.3.1 | `Chapter07.Section03.Predictor` | Lemma 7.7 |
| §7.3.2 | `Chapter07.Section03.MonotoneBlocks` | Lemmas 7.9–7.10 |
| §7.3.2 | `Chapter07.Section03.WeightedMinima` | Lemma 7.11 |
| §7.3.3 | `Chapter07.Section03.DirectionBound` | Theorem 7.12 |
| §7.3.3 | `Chapter07.Section03.ScalarExample` | Proposition 7.13 |
| §7.4.1 | `Chapter07.Section04.RepeatedPredictor` | Theorem 7.14 |
| §7.4.2 | `Chapter07.Section04.ShrinkingPredictor` | Theorem 7.15 |
| §8.1 | `Chapter08.Section01.Initialization` | Equations (8.1)–(8.2), Lemma 8.1 |
| §8.1.1–8.1.2 | `Chapter08.Section01.Recursion` | Equation (8.3), Theorem 8.2 |
| §8.2 | `Chapter08.Section02.SubgradientCut` | separating cuts from subgradients |
| §8.2.1 | `Chapter08.Section02.ApproximateCentralCut` | Lemma 8.3 |
| §8.2.2 | `Chapter08.Section02.CentralCutUpdate` | cut update and recentering |
| §8.2.3 | `Chapter08.Section02.CuttingPlaneAlgorithm` | Algorithm 8.1, Lemmas 8.4–8.8 |
| §8.2.3 | `Chapter08.Section02.CuttingPlaneAlgorithm` | Theorems 8.9–8.10 |
| §8.3.1 | `Chapter08.Section03` | Lemmas 8.11, 8.13 and 8.17, Theorem 8.14 |
| §8.3.1 | `Chapter08.Section03` | Corollaries 8.12 and 8.15 |
| §8.3.1 | `Chapter08.Section03` | Algorithm 8.2 |
| §8.3.2 | `Chapter08.Section03.NewtonAlgorithm` | Equations (8.18)–(8.20), Lemma 8.16 |
| §8.3.2 | `Chapter08.Section03.NewtonAlgorithm` | Algorithm 8.3, Theorem 8.18 |
| §8.4.1 | `Chapter08.Section04` | Theorem 8.19, Lemmas 8.20–8.22, Theorem 8.23 |
| §8.4.2 | `Chapter08.Section04.Homogeneous` | Equations (8.21)–(8.25), Lemma 8.24, Theorem 8.25 |
| §8.4.3 | `Chapter08.Section04.CentralPath` | Theorem 8.26 |
| §8.4.4 | `Chapter08.Section04.NewtonIteration` | Lemmas 8.27–8.28, Theorem 8.29 |
| §9.1 | `Chapter09.Section01` | Equation (9.1), Assumptions 9.1–9.4, Proposition 9.5 |
| §9.1.1 | `Chapter09.Section01.GrowthPotential` | Lemmas 9.1–9.3 |
| §9.1.2 | `Chapter09.Section01.GrowthFactorStep` | Equations (9.4)–(9.6), Lemmas 9.4 and 9.6 |
| §9.1.3 | `Chapter09.Section01.GrowthProgress` | Equation (9.7), Theorem 9.7 |
| §9.1.3 | `Chapter09.Section01.GrowthAlgorithm` | Algorithm 9.1, Theorem 9.8 |
| §9.1.3 | `Chapter09.Section01.GrowthDualLimit` | Proposition 9.9 |
| §9.2 | `Chapter09.Section02` | Definitions 9.1–9.2, Lemma 9.18 |
| §9.2.1 | `Chapter09.Section02.ProjectedStep` | Equations (9.12)–(9.17) |
| §9.2.1 | `Chapter09.Section02.ConditionRun` | Algorithm 9.2, Equation (9.18), Theorem 9.10 |
| §9.2.1 | `Chapter09.Section02.PolynomialBudget` | Corollary 9.11 |
| §9.2.2 | `Chapter09.Section02.DiagonalCondition` | Proposition 9.12 |
| §9.2.2 | `Chapter09.Section02.SmallResidual` | Lemma 9.14 |
| §9.2.2 | `Chapter09.Section02.ConditionClasses` | Propositions 9.13, 9.15, 9.16 |
| §9.2.2 | `Chapter09.Section02.CertificateClasses` | the class $\mathcal G$ and its solvability |
| §9.2.2 | `Chapter09.Section02.Examples` | Examples 9.2–9.3 |
| §9.2.3 | `Chapter09.Section02.PMatrixCondition` | Lemma 9.19, Proposition 9.17 |
| §9.2.3 | `Chapter09.Section02.PMatrixRun` | Theorem 9.20 |
| §9.2.3 | `Chapter09.Section02.RowSufficiency` | Proposition 9.21 |
| §9.3.1 | `Chapter09.Section03` | Equation (9.28) |
| §9.3.1 | `Chapter09.Section03.ProjectedStep` | the projected step |
| §9.3.1 | `Chapter09.Section03.Descent` | Equation (9.29) |
| §9.3.2 | `Chapter09.Section03.SmallResidual` | Lemma 9.22 |
| §9.3.2 | `Chapter09.Section03.Run` | Theorems 9.23–9.24 |
| §9.3.3 | `Chapter09.Section03.PhaseICappedRun` | Phase I, removal of Assumptions 9.5–9.6 |
| §9.3.3 | `Chapter09.Section03.RowSufficient` | Corollary 9.25, exact and interior clauses |
| §9.3.3 | `Chapter09.Section03.RationalLcpNativeSolve` | Corollary 9.25, binary cost model |
| §9.3.3 | `Chapter09.Section03.Examples` | Examples 9.4–9.6 |
| §9.4.1 | `Chapter09.Section04.Approximation` | Equations (9.32)–(9.34) |
| §9.4.1 | `Chapter09.Section04.BallStep` | Equations (9.36)–(9.40) |
| §9.4.1 | `Chapter09.Section04.Descent` | Equations (9.35), (9.41), Theorem 9.26 |
| §9.4.1 | `Chapter09.Section04.Algorithm` | Algorithm 9.3 |
| §9.4.2 | `Chapter09.Section04.KktStopping` | Equation (9.42), Theorem 9.27 |
| §9.4.3 | `Chapter09.Section04.ApproximateBall` | Equations (9.43)–(9.47) |
| §9.4.3 | `Chapter09.Section04.FullArithmeticBound` | Theorem 9.28 |
| §9.5.1 | `Chapter09.Section05.BoxRelaxation` | Equations (9.48)–(9.49), Proposition 9.29 |
| §9.5.1 | `Chapter09.Section05.SignRounding` | Equation (9.50), Lemma 9.30 |
| §9.5.2 | `Chapter09.Section05.Arcsine` | Lemma 9.31 |
| §9.5.2 | `Chapter09.Section05.RoundingApproximation` | Theorems 9.32, 9.33, 9.35, Corollary 9.34 |
| §10.1 | `Chapter10.Section01` | Equations (10.1)–(10.3), presolve rules |
| §10.2.1 | `Chapter10.Section02` | Equations (10.4)–(10.5) |
| §10.2.1 | `Chapter10.Section02.SparseOrdering` | minimum-degree and local fill-in orderings |
| §10.2.3 | `Chapter10.Section02.NumericalFactorization` | Equation (10.13), block Choleski |
| §10.2.4 | `Chapter10.Section02.NetworkPreconditioner` | Theorem 10.1 |
| §10.3.1 | `Chapter10.Section03` | Equations (10.16)–(10.17), Algorithm 10.1 |
| §10.3.2 | `Chapter10.Section03.Convergence` | Theorem 10.2 |
| §10.4 | `Chapter10.Section04` | the reduced Newton system |
| §10.5.1 | `Chapter10.Section05.PrimalPivots` | Algorithm 10.2 |
| §10.5.1 | `Chapter10.Section05.DualPivots` | Algorithm 10.3 |
| §10.5.2 | `Chapter10.Section05.BasisPerturbation` | Equation (10.18), Theorem 10.3 |
| §10.5.2 | `Chapter10.Section05.RationalBasisThreshold` | Theorem 10.3 with a rational threshold |
| §10.7 | `Chapter10.Section02.NetworkExercise` | Exercise 10.1 |
| §10.7 | `Chapter10.Section05.BasisStability` | Exercise 10.3 |

## Conventions

* All declarations are in the namespace `Ye`. Most numbered items are named after their numbers:
  Lemma 4.1 is `Ye.lemma_4_1`, part (iv) of Theorem 8.26 is `Ye.theorem_8_26_iv`, and Algorithm
  10.1 is `Ye.algorithm_10_1`; parts use the letter or Roman numeral of the source. Some carry a
  descriptive name that ends in the number, such as `Ye.strong_duality_theorem_1_12`, and many
  algorithms are relations between iterates, such as `Ye.IsKarmarkarIteration` for Algorithm 4.1.
  The table above and the module doc comments give the declaration of each item.
* A false printed statement is refuted by a declaration whose name usually ends in
  `_counterexample`; the corrected statement keeps the name of the item.
* Vectors and matrices are indexed by finite types: $x \in \mathbb{R}^n$ is `x : n → ℝ` and
  $A \in \mathbb{R}^{m \times n}$ is `A : Matrix m n ℝ`. A linear program in standard form is a
  `Ye.LinearProgram`.
* Interior feasibility means strict positivity of the primal variable or of the dual slack within
  the affine constraints. Inequalities between vectors are coordinatewise.
* Algorithms are encoded as relations between consecutive iterates, or as functions when the
  step is determined. Where the source minimizes along a ray without showing that the minimum is
  attained, the step may stop at a strictly feasible trial that meets the tolerance.
* Results on arithmetic or bit complexity count operations in explicit cost models: exact real
  arithmetic in Chapters 4–8 and normalized binary rationals (`Ye.BinaryRational`) in
  Chapters 5 and 9.

## Deviations from the source

A deviation is a **correction** (the printed statement is false or its printed proof does not
establish it), a **typo**, a **reading** of an ambiguous or implicit statement, or a
**generalization**.

**Chapter 1.**

* **Definition 1.1** (reading). At a zero error the successive ratio is $0$ or $+\infty$, and the
  limsup and the supremum are taken in the extended reals. See `Ye.convergenceOrder` and
  `Ye.convergenceRatio`.
* **Proposition 1.6** (correction). The source states the Hessian criterion for any convex set; it
  fails for $\Omega = \{0\}$ and $f(x) = -x^2$, see `Ye.convexOn_iff_hessian_nonneg_counterexample`.
  The library assumes the set is open. See `Ye.convexOn_iff_hessian_nonneg_proposition_1_6`.
* **Theorem 1.12** (generalization). The source assumes nonempty primal and dual feasible sets. The
  library drops these hypotheses. See `Ye.strong_duality_theorem_1_12`.
* **Theorem 1.16(iii)** (reading). The existence of a maximal pair assumes a nonempty solution set,
  which part (i) supplies for a feasible problem. See `Ye.monotone_lcp_theorem_1_16_iii`.
* **§1.3.9, convex case** (correction). The source states that a point is optimal if and only if it
  is a KKT point. Necessity fails without a constraint qualification, see
  `Ye.convex_isMinOn_iff_isKKT_counterexample`. The library proves sufficiency, and necessity under
  the regularity condition of Theorem 1.21. See `Ye.isMinOn_of_isKKT_of_convex` and
  `Ye.kkt_theorem_1_21`.
* **§1.3.10, problem (MCP)** (typo). The printed display has lost its constraints. The library uses
  the graph and nonnegativity constraints of the preceding definition. See `Ye.ncpFeasibleSet`.
* **§1.3.10, Jacobian** (reading). The claim assumes differentiability at the point and refers to
  the quadratic form of the Jacobian. See `Ye.monotone_ncp_jacobian_quadratic_nonneg`.
* **Theorem 1.22(ii)** (reading). The solution set is the set of primal vectors. The set of solution
  pairs can be nonconvex. See `Ye.monotone_ncp_theorem_1_22_ii` and
  `Ye.monotone_ncp_solution_graph_can_be_nonconvex`.
* **Theorem 1.22(iii)** (reading). The existence of a maximal solution assumes a nonempty solution
  set. See `Ye.monotone_ncp_theorem_1_22_iii`.
* **§1.5.1** (reading). The reduction records the row and column permutations behind the assumption
  that each pivot is in position $(1,1)$. See `Ye.gaussianElimination`.
* **§1.5.4, problem (BD)** (generalization). The source tests $\bar y \neq 0$, which presumes full
  row rank. The library tests $A^T\bar y \neq 0$ and assumes only that the normal equation is
  solvable, which covers rank-deficient $A$. See `Ye.linear_dual_ball_minimizer`.

**Chapter 2.**

* **§2.1.2, formula after Theorem 2.5** (typo). The source prints the update in terms of the
  quadratic-form matrix $Q$. It holds for the shape matrix $Q^{-1}$. See `Ye.halfEllipsoid_shape`.
* **§2.3.1, the projection $s(x)$** (typo). The source minimizes over the slack polytope, but the
  printed formula minimizes over the affine slack set. See `Ye.primalSlackProjection`.
* **Theorem 2.13(iii)** (reading). The statement assumes $\rho > 0$ and that $A$ has full row rank.
  See `Ye.theorem_2_13_iii`.
* **Corollary 2.15(iii)** (reading). The constraint matrices are assumed linearly independent. See
  `Ye.corollary_2_15_iii_bounded` and `Ye.corollary_2_15_iii_closure`.
* **Theorems 2.16 and 2.18(i)** (reading). The statements assume that $A$ has full row rank, for the
  uniqueness and boundedness of $y$. See `Ye.theorem_2_16` and `Ye.theorem_2_18_i`.
* **Theorem 2.17(ii)** (correction). The source prints strict monotonicity, which fails when the
  objective is constant on the feasible set, see `Ye.theorem_2_17_ii_counterexample`. The library
  proves non-strict monotonicity. See `Ye.theorem_2_17_ii`.
* **Theorem 2.18(ii)** (correction). The source allows any norm in $\mathcal N(\eta)$. The library
  assumes a residual measure that dominates negative coordinates, which includes every $p$-norm and
  the one-sided measure; no counterexample is formalized. See `Ye.theorem_2_18_ii_coordinates`.
* **Paragraph after Corollary 2.19** (correction). The source extends the convergence of the central
  path to monotone complementarity problems. The path need not converge, see
  `Ye.exists_ncpCentralPath_without_limit`. The library proves that cluster points exist and are
  maximal, and that the path converges for a semianalytic graph. See
  `Ye.ncpCentralPath_cluster_maximal` and `Ye.ncpCentralPath_tendsto_of_isSemianalytic_graph`.
* **Corollary 2.20, existence and uniqueness, and Corollary 2.20(i)** (reading). The constraint
  matrices are assumed linearly independent, the assumption of Theorem 1.17. See
  `Ye.corollary_2_20_existsUnique` and `Ye.corollary_2_20_i`.
* **Corollary 2.20(ii)** (correction). The source prints strict monotonicity. The library proves
  non-strict monotonicity, strict exactly when the matrices change; no counterexample is formalized.
  See `Ye.corollary_2_20_ii`.

**Chapter 3.**

* **Theorem 3.2(i)** (reading). The rows of $A$ are assumed linearly independent, for the inverses
  of the weighted Gram matrices. See `Ye.theorem_3_2_i`.
* **Theorem 3.3** (reading). The rows of $A$ are assumed linearly independent, for the inverse in
  Equation (3.9). See `Ye.theorem_3_3`.
* **§3.2.2, identity before Equation (3.10)** (typo). The source prints $\alpha\|p(s)\|_2^2$. The
  sum is $\alpha\|p(s)\|_2$. See `Ye.sum_dualPotentialStep_slack_displacement`.
* **Algorithm 3.2** (reading). The requested accuracy $\eta$ is positive, so that recentering takes
  finitely many Newton steps. See `Ye.algorithm_3_2`.
* **Lemma 3.6** (reading). The constant is $\delta = (1-\beta)(1-\eta)$, from the slack-ratio bound
  of Theorem 3.2(iv). See `Ye.lemma_3_6`.
* **Corollary 3.8** (reading). The rows of $A$ are assumed linearly independent, for the inverse in
  Equation (3.13). See `Ye.corollary_3_8`.
* **Equation (3.14)** (reading; generalization). Both objective values are assumed positive. The
  bound holds for $\|d\|_\infty < 1$ instead of $\|d\|_2 < 1$. See
  `Ye.primalAnalyticPotential_step_le`.
* **§3.3.2, affine potential decrease** (typo). The linear term has the unsquared proximity, and the
  last inequality of the display is reversed. See `Ye.affinePotentialStep_decrease`.
* **§3.3.2, uniform decrease** (correction). The source claims $\delta = 3\alpha/4 -
  \alpha^2/(2(1-\alpha)) > 0$ for all $0 < \alpha < 1$. It holds exactly for $\alpha < 3/5$. See
  `Ye.primalPotential_uniformDecrease_pos_iff`.
* **Theorem 3.9** (reading). The run uses the radius $1/3$ and normalizes the objective, which gives
  the explicit bound $6(\mathcal P(x)-\mathcal P(x^a))$. See `Ye.theorem_3_9`.
* **Theorem 3.10** (correction). The printed decreases can fail. The statement assumes $\eta_p(x)
  \ge \sqrt 2$. See `Ye.theorem_3_10_counterexample` and `Ye.theorem_3_10`.
* **Theorem 3.11** (correction). Under $\eta < 1$ the new slack can be negative. Strict positivity
  is proved under $\eta^2 < 4(1-\eta)$. See `Ye.theorem_3_11_counterexample` and `Ye.theorem_3_11`.
* **Equation (3.17)** (reading). The step size assumes a nonzero balanced residual. See
  `Ye.primalDualAnalyticStepSize`.

**Chapter 4.**

* **Algorithm 4.1, Step 2** (typo). The source tests $\bar z>z^k$ for the maximizing parameter; the
  cut is accepted when its dual objective $b^Ty(\bar z)$ exceeds the old one. See
  `Ye.IsKarmarkarRatioCut`.
* **Algorithm 4.1, Step 3** (reading). A cut that meets the tolerance is accepted without a
  projected step, including at zero gap. See `Ye.IsKarmarkarIteration`.
* **§4.1, projected cost** (typo). The source prints the Gram entry $n$ for the row $e^T$, whose
  squared norm is $n+1$. See `Ye.lpKarmarkarDirection`.
* **Lemma 4.1** (typo). The source prints $\delta\ge 2$; the text gives $\delta\ge .2$. See
  `Ye.lemma_4_1`.
* **§4.1, projective map** (typo). The source prints different factors for the two blocks; both are
  scaled by $(n+1)/(1+\sum_i x_i/x_i^k)$. See `Ye.lpKarmarkarProjectiveMap_eq`.
* **§4.1, inverse projective map** (reading). The inverse is used where $x'_{n+1}>0$. See
  `Ye.lpKarmarkarInverse_mem`.
* **Equation (4.9)** (typo). The source divides by $n$; the augmented vector has $n+1$ coordinates.
  See `Ye.lpObjectiveLevelProximity`.
* **Corollary 4.3** (correction). For an arbitrary interior start the loss is not $O(n)$, see
  `Ye.corollary_4_3_unbounded_initialGapPenalty`; the bound keeps the initial gap ratio and barrier
  excess. See `Ye.corollary_4_3`.
* **Theorem 4.4** (typo). The source prints $b^Ty^k<z^*$; the dual objective satisfies $b^Ty^k\le
  z^*$ and can equal $z^*$. See `Ye.theorem_4_4`.
* **Theorem 4.7** (correction). The printed stopping rule bounds the primal–dual gap but not the
  threshold gap $c^Tx(z^k)-z^k$, see `Ye.algorithm_4_2_levelGap_counterexample`; that gap needs the
  tolerance $2\epsilon/5$. See `Ye.theorem_4_7` and `Ye.theorem_4_7_levelGap`.
* **Theorem 4.9** (reading). $AX^2A^T$ is assumed nonsingular, as the inverses in (4.11) and (4.13)
  require. See `Ye.theorem_4_9`.
* **Algorithm 4.3** (reading). The line searches range over strictly feasible trials, and a trial
  within tolerance can end either search, since the infimum need not be attained. See
  `Ye.IsPrimalDualPotentialIteration`.
* **Corollary 4.10** (typo). The source refers to Algorithm 4.9; it means Algorithm 4.3. See
  `Ye.corollary_4_10`.
* **Lemma 4.11** (reading). $\gamma=n/(n+\rho)<1$ is read as $\rho>0$. See `Ye.lemma_4_11`.
* **Algorithm 4.4** (reading). The line search ranges over strictly feasible trials, with a
  tolerance exit. See `Ye.IsSymmetricPotentialIteration`.
* **Theorem 4.13** (reading). The bound for an arbitrary start keeps the initial barrier excess,
  which vanishes at a central start. See `Ye.theorem_4_13` and `Ye.theorem_4_13_centralStart`.
* **Algorithm 4.5** (reading). The predictor search is capped where the gap reaches the positive
  tolerance, so that a largest strictly feasible step exists. See
  `Ye.IsPredictorCorrectorIteration`.
* **Lemma 4.17** (reading). For the capped search the bound is the minimum of the printed root and
  the cap. See `Ye.lemma_4_17`.
* **Algorithm 4.6** (reading). The maximal prefix is capped where the gap reaches the tolerance. See
  `Ye.wideNeighborhoodDomain`.
* **Lemma 4.19** (reading). At $\|Pq\|=0$ the bound $\theta_2$ is read as $1$, and the bound is the
  minimum with the cap. See `Ye.lemma_4_19`.
* **Equation (4.28)** (correction). The printed proof drops the minimum with $1$ in
  $\theta_2\ge\min\{1,4\eta\gamma/n\}$, so it does not establish the printed coefficient for $n=1$;
  no counterexample is known. The bound keeps the minimum and equals the printed one for $n\ge2$.
  See `Ye.wideNeighborhoodUniformStep_eq_of_two_le`.
* **§4.6, Dikin ellipsoid** (correction). The source places the ellipsoid of radius $\alpha\le1$ in
  the open orthant; at $\alpha=1$ it meets the boundary, as the last conjunct of
  `Ye.dikinEllipsoid_subset_positiveOrthant` shows.
* **Proposition 4.21 and Theorem 4.22** (reading). The long-step fraction satisfies $0<\alpha<1$.
  See `Ye.proposition_4_21` and `Ye.theorem_4_22`.
* **Lemma 4.23** (generalization). The result holds for any feasible $\bar x$ and any complementary
  dual slack. See `Ye.lemma_4_23`.
* **§4.7, line search** (reading). The minimum is over strictly feasible trials, with a tolerance
  exit. See `Ye.IsMonotonePotentialIteration`.
* **§4.7, complexity** (reading). The bound for an arbitrary start keeps the initial barrier excess.
  See `Ye.monotonePotentialComplexity`.

**Chapter 5.**

* **Lemma 5.1** (typo). The reset set $I^t$ compares the old scale $d^{t-1}$ with $x^t$, as the
  recurrence does. The source writes the new scale $d^t$, which always passes. See `Ye.lemma_5_1`.
* **Algorithm 5.1, Step 2** (correction). The minimizer of the dual line search need not exist, see
  `Ye.selectivePotentialSearch_nonattainment`. The step also accepts a strictly feasible dual trial
  within the tolerance. See `Ye.IsSelectivePotentialPointStep` and
  `Ye.exists_selectivePotentialSearch_gap_le_or_update`.
* **Theorem 5.2** (reading). The work of the exact dual line search is taken as given: a total
  charge of at most $L n^2 k$ after $k$ iterations. The constants are explicit. See
  `Ye.theorem_5_2`.
* **Theorem 5.3** (reading). "Any algorithm with property (5.7)" becomes a gap threshold, $x^Ts <
  \beta\xi^2$ with $x_j s_j \ge \beta x^Ts$. The iteration count is worked out for the
  predictor–corrector algorithm. See `Ye.theorem_5_3` and `Ye.theorem_5_3_predictorCorrector`.
* **§5.2.2, the estimate of the projection corrections** (reading). The source does not name the
  norm in $\zeta$; it is read as the Euclidean norm, and the tolerance gets a factor $\sqrt n$. See
  `Ye.IsLPOptimalFaceProjection.norm_le`, `Ye.projectionConditionBound` and
  `Ye.lpProjectionTolerance`.
* **Theorem 5.4** (reading). "Any algorithm" means a run with balanced products and a gap complexity
  count, or one of the implementations that count arithmetic. See `Ye.theorem_5_4`,
  `Ye.theorem_5_4_dense_arithmetic` and `Ye.theorem_5_4_finite_selective_compatible_arithmetic`.
* **Exercise 5.4** (reading). The exponents in $\xi \ge 2^{-L}$ and $\zeta \le 2^L$ come from the
  given rational encoding and are bounded by the bit size. See
  `Ye.EncodedLinearProgram.strictComplementaritySize_ge_binary` and
  `Ye.EncodedLinearProgram.projectionConditionBound_le_binary`.
* **Theorem 5.6(iii)** (correction). The optimal set is bounded only in $x, s, \tau, \kappa$; the
  free variable $y$ can move along $\ker A^T$, so its bound assumes independent rows. The printed
  form is not established; no counterexample is formalized. See `Ye.theorem_5_6` and
  `Ye.homogeneousSelfDual_zero_multiplier_bound`.
* **Theorem 5.9(i)** (correction). Uniqueness of the central point in $y$ assumes independent rows
  of $A$. The printed form is not established; no counterexample is formalized. See `Ye.theorem_5_9`
  and `Ye.homogeneousSelfDualCentralPoint_unique`.
* **Equation (5.16)** (correction). The largest predictor step in $\mathcal{N}(2\eta)$ need not
  exist; the allowed steps can be $[0,1)$, see `Ye.homogeneousMaxPredictorStep_counterexample`. The
  predictor uses the fixed fraction `Ye.predictorCorrectorUniformStep` instead. See
  `Ye.IsHomogeneousFixedPredictorCorrectorStep`.
* **Theorem 5.10 and Corollary 5.11** (reading). The condition number $c(A,b,c)$ is
  `Ye.homogeneousAffineCorrectionCondition`, and the termination test projects onto the predicted
  face at every iterate. See `Ye.theorem_5_10_dense_arithmetic` and
  `Ye.corollary_5_11_dense_arithmetic`.
* **Theorem 5.10, integer data** (reading). The bound is $c(A,b,c) \le 2^{28L+24}$, with $L$ the bit
  size `Ye.IntegerLinearProgram.bitSize`. See `Ye.theorem_5_10_integer_dense` and
  `Ye.exists_homogeneousAffineCorrectionCondition_le_integer`.
* **Theorem 5.12** (reading). The bounds hold at every point of $\mathcal{N}(2\eta)$ with $2\eta<1$
  and $\theta\le1$, not just at the iterates. See `Ye.theorem_5_12`.
* **Theorem 5.13** (correction). The system is the central system of the shifted LP, which need not
  be strictly feasible: `Ye.theorem_5_13_counterexample` has no solution at $\nu=3$, even with
  independent rows and feasible (LP) and (LD). The shifted LP is assumed strictly feasible, which
  holds for $0<\nu\le1$. See `Ye.theorem_5_13` and `Ye.theorem_5_13_of_feasible`.
* **Algorithm 5.2** (typo). The strict radius test of the source holds with equality at the start
  (`Ye.infeasibleInteriorStart_guard_equality`); the proof derives the non-strict form, which is
  used. See `Ye.infeasibleInteriorRun`.
* **Lemma 5.15** (correction). The printed lower bound on $\bar\alpha$ fails without $d_x^Td_s\le0$,
  see `Ye.lemma_5_15_counterexample`; the gap bound holds at a positive step exactly when
  $d_x^Td_s\le0$ (`Ye.infeasibleInteriorTrial_gapEnvelope_iff`). The sign condition is added. See
  `Ye.lemma_5_15` and `Ye.correctedInfeasibleStep_admissible`.
* **Theorem 5.14** (correction). The printed proof relies on Lemma 5.15 as printed. The theorem is
  proved for a corrected algorithm with a non-strict test, a fixed step of order $1/n^2$ and a gap
  threshold that also controls the residuals. The printed form is not established; no counterexample
  is known. See `Ye.theorem_5_14_corrected` and `Ye.theorem_5_14_corrected_integer`.
* **Lemma 5.16** (generalization). The formulas hold for every affine reference point, not only the
  minimizer of (5.17); independent rows are assumed explicitly. See `Ye.lemma_5_16`.

**Chapter 6.**

* **Lemma 6.1** (reading). The source writes the events as $E_j$. The events depend on the dimension
  $n$, as in the chapter's applications. See `Ye.lemma_6_1`.
* **Corollary 6.2(i)** (typo). The source prints the coefficient $8$. Lemma 4.17 with $\eta = 1/4$
  gives $16$. See `Ye.corollary_6_2_i`.
* **Corollary 6.2(ii)** (reading). The number of variables is at least two, so that $\log n > 0$.
  See `Ye.corollary_6_2_ii`.
* **Lemma 6.4** (reading). The subspace dimension satisfies $0 < d < n$, so both beta parameters are
  positive. See `Ye.lemma_6_4`.
* **Lemma 6.14** (reading). The rows of $A$ are linearly independent, so a basic set has $m$
  columns. See `Ye.lemma_6_14`.
* **§6.2.2, remark before Corollary 6.17** (correction). The source says (6.14) is feasible iff $b$
  lies in the optimal support of (6.6). The test also needs Phase I value zero, see
  `Ye.inhomogeneousPhaseOne_positive_optimalSupport_counterexample`. See
  `Ye.inhomogeneousFeasibility_iff_phaseOne_zero_optimalSupport`.
* **Lemma 6.18** (generalization). The source requires the strict inequality in (6.16). Equality is
  allowed. See `Ye.lemma_6_18`.
* **Equations (6.23), (6.26) and Lemma 6.19** (generalization). The source uses $\hat A_B^{-1}\hat
  A_Z$ for a square basis of the optimal block. Any generalized inverse $T$ of $A_P$ may be used.
  See `Ye.lemma_6_19`.
* **Proposition 6.20** (correction). The source prints $\xi_h^* \ge \hat\xi/\hat\rho$, which ignores
  the homogenizing coordinate, see `Ye.proposition_6_20_counterexample`. The value is
  $\frac{n+1}{\hat\rho}\min(1,\hat\xi)$. See `Ye.proposition_6_20`.
* **Lemma 6.21** (correction). The printed cutoff (6.28) is proved only when $\hat\xi \le n+1$; the
  lemma uses $\min(1,\hat\xi)$ instead. The printed proof relies on Proposition 6.20 as printed; no
  counterexample to the printed lemma is known. See `Ye.lemma_6_21` and
  `Ye.lemma_6_21_printed_cutoff`.
* **Lemma 6.22** (generalization). The source takes continuous variables on $(0,\infty)$. The lemma
  holds for real variables with densities, possibly dependent, almost everywhere. See
  `Ye.lemma_6_22`.
* **Theorem 6.23** (reading). The algorithm is the homogeneous predictor–corrector run with a fixed
  step fraction. The $O(\sqrt n\log n)$ bound is made explicit as $44\sqrt{n+1}\log(n+1)$. See
  `Ye.theorem_6_23`.

**Chapter 7.**

* **Definition 7.1** (reading). The order $p_i$ of one step is read as the exact exponent
  $r^{k+i}=(r^{k+i-1})^{p_i}$, for residuals in $(0,1)$. See `Ye.definition_7_1`.
* **§7.1.3, composition formula** (typo). The source prints $(r^k)\prod_i p_i$ for $(r^k)^{\prod_i
  p_i}$. See `Ye.pow_averageConvergenceOrder`.
* **Lemma 7.4** (typo). The source prints $(d_s)_Z=A_Z^Tv$ and the objective $\|D_Zv\|^2$; (7.4)
  gives $(d_s)_Z=-A_Z^Tv$, and the objective is $\|D_ZA_Z^Tv\|^2$. See `Ye.lemma_7_4`.
* **Theorem 7.6** (reading). At a positive tolerance the run is finite. Parts (ii) and (iii) are
  read as capped local estimates, and as quadratic convergence of the uncapped run. See
  `Ye.theorem_7_6` and `Ye.uncappedPredictorCorrectorRun_convergesQuadratically`.
* **§7.3.1, the algorithm** (reading). A predictor that reaches an exact complementary solution ends
  the run there. See `Ye.IsLCPPredictorCorrectorStep`.
* **Lemma 7.7** (reading). The predictor prefix is closed and may end at an exact solution. See
  `Ye.lcpPredictorDomain`.
* **§7.3.3, quadratic convergence** (reading). Runs that terminate exactly are included. See
  `Ye.lcpQuarterPredictorCorrectorRun_convergesQuadratically`.
* **Proposition 7.13** (reading). The algorithm on the scalar instance is represented by the
  recurrence $u_{k+1}=(1-\theta_k/2)u_k$, $\theta_k\in[0,1]$. See `Ye.proposition_7_13`.
* **Theorem 7.14** (reading). "The average order is $2^{T/(T+1)}$" is read as an asymptotic lower
  bound over complete cycles, with exact termination as a separate case. See `Ye.theorem_7_14` and
  `Ye.theorem_7_14_finite_termination_example`.

**Chapter 8.**

* **Equation (8.1)** (typo). The source writes $b^k$ and $a^k$ beside $P^n$; the margin is imposed
  on the final bounds $b^n$ and $a^n$. See `Ye.NestedPolytopes.HasMargin`.
* **Lemma 8.1** (typo). The source prints $\log 2k\log(\epsilon)$; the bound is $2k\log\epsilon$, as
  in its proof. See `Ye.lemma_8_1`.
* **Lemmas 8.6 and 8.7** (reading). The source takes any $y\in\Omega^k$; the lemmas take strictly
  feasible $y$, where the weights $S^{-2}$ are defined. See `Ye.lemma_8_6`.
* **Theorem 8.10** (reading). The source calls the algorithm a fully polynomial-time approximation
  scheme for suitable parameters; the theorem fixes the tolerance $1/100$ and four Newton steps per
  cut and bounds the number of queries explicitly. See `Ye.theorem_8_10`.
* **Corollary 8.12** (reading). The positivity of the two objective gaps is a hypothesis. See
  `Ye.corollary_8_12`.
* **Corollary 8.12** (generalization). The perturbed matrix is positive definite, not only positive
  semidefinite. See `Ye.corollary_8_12`.
* **Equations (8.11)–(8.12) and Theorem 8.14** (reading). The scaled Gram matrix is assumed
  invertible, as the inverse in (8.14) requires, and the trial (8.11) takes a zero step when the
  projected gradient vanishes. See `Ye.semidefinitePrimalPotentialStep` and `Ye.theorem_8_14`.
* **Algorithm 8.2 and Corollary 8.15** (correction). The printed proof assumes that the exact line
  searches attain their minima, which it does not establish; the algorithm may stop at a strictly
  feasible trial below tolerance. No counterexample to the printed bound is known. See
  `Ye.corollary_8_15_with_tolerance`.
* **Corollary 8.15** (generalization). The bound holds at every strictly feasible start and includes
  the initial barrier excess, which vanishes at the central start assumed in §8.3. See
  `Ye.corollary_8_15`.
* **Newton direction after (8.19)** (typo). The source prints $d_y=G^{-1}\mathcal A'R'$ and
  $d_S=\mathcal A^Td_y$; equations (8.18) and (8.19) force a negative sign in both. See
  `Ye.semidefiniteScaledNewtonDirection` and `Ye.semidefiniteNewtonDirection`.
* **Equation (8.20) and Lemma 8.16** (reading). The step size (8.20) is undefined at a zero balanced
  residual; it is taken to be zero there. See `Ye.lemma_8_16`.
* **Lemma 8.17** (reading). The matrix $V$ is positive definite, so that $V^{-1/2}$ is defined. See
  `Ye.lemma_8_17`.
* **Algorithm 8.3 and Theorem 8.18** (correction). The printed proof assumes that the exact line
  search attains its minimum, which it does not establish; the algorithm may stop at a strictly
  feasible trial below tolerance. No counterexample to the printed bound is known. See
  `Ye.theorem_8_18`.
* **Theorem 8.18** (typo). The source refers to Algorithm 8.9; the algorithm is Algorithm 8.3. See
  `Ye.theorem_8_18`.
* **Theorem 8.18** (reading). The scaled Gram matrices are assumed invertible. See
  `Ye.theorem_8_18`.
* **Theorem 8.18** (generalization). A bound with the initial barrier excess holds at every strictly
  feasible start. See `Ye.theorem_8_18_of_strict_start`.
* **Theorem 8.19** (typo). The source prints the map as $(Xy,s-f(x))$ with garbled ranges; the map
  is $(x\circ s,s-f(x))$ onto $\mathbb R^n_{++}\times R_{++}$. See `Ye.theorem_8_19`.
* **Lemma 8.22** (generalization). The endpoint products $w_0,w_1$ in (8.22) are arbitrary vectors,
  not only the products of two given pairs. See `Ye.lemma_8_22`.
* **Section 8.4, asymptotic feasibility** (reading). A limit point of a bounded sequence is encoded
  as the limit of a convergent sequence. See `Ye.IsAsymptoticallyFeasiblePoint`.
* **Equation (8.24)** (typo). The lower-left block contains $\nabla f(x/\tau)^T$; differentiating
  $-x^Tf(x/\tau)$ gives $\nabla f(x/\tau)$, as (8.25) uses. See `Ye.homogeneousMcpDerivative`.
* **Theorem 8.25(iii)** (correction). The printed modulus
  $(1+2v_f(2\alpha/(1+\alpha))/(1-\alpha))/(1-\alpha)$ fails for $f(x)=x^{10}$ at $\alpha=1/2$, see
  `Ye.theorem_8_25_iii_printed_modulus_counterexample`. The library proves a modulus from
  $v_f(2\alpha/(1-\alpha))$ for $0<\alpha<1/3$ and a subdivision modulus on $(0,1)$. See
  `Ye.theorem_8_25_iii_local` and `Ye.theorem_8_25_iii_global`.
* **Equations (8.39)–(8.40)** (typo). The source prints the products as $Xz$; they are $Xs$, as in
  the starting condition and the proof. See `Ye.homogeneousMcpCentralPath`.
* **Theorem 8.26(iv)** (correction). The source asserts that the path has a limit point at
  $\theta=0$ that is a maximal complementary solution. The path need not converge
  (`Ye.exists_homogeneousMcpCentralPath_without_limit`); every cluster point is maximal, and the
  path converges when the field's graph is semianalytic. See `Ye.theorem_8_26_iv` and
  `Ye.theorem_8_26_limit_of_isSemianalytic_graph`.
* **Lemma 8.28(ii)** (typo). The statement prints $(x^+)s^+$ for $(x^+)^Ts^+$, and the proof prints
  the cross term as $d_x^Ts^k+d_x^Tx^k$ for $d_x^Ts^k+d_s^Tx^k$. See `Ye.lemma_8_28_ii`.
* **Paragraph after Theorem 8.29** (reading). The source says that the method generates a maximal
  solution; the results concern every cluster point of the iterates. See
  `Ye.IsHomogeneousMcpRunClusterPoint.maximal`.
* **Paragraph after Theorem 8.29** (correction). The source says that the maximal solution is a
  solution or an infeasibility certificate. This fails for a weakly infeasible problem, see
  `Ye.exists_scaledLipschitz_weaklyInfeasibleMcp_cluster`. See
  `Ye.IsHomogeneousMcpRunClusterPoint.solution_or_certificate`.

**Chapter 9.**

* **Theorem 9.8** (reading). The source states $O((m+n)(\log(R/\epsilon)+\log n))$ iterations. The
  library's count is explicit and keeps the initial barrier; for entries of $B$ at most one the
  printed order follows. See `Ye.theorem_9_8` and `Ye.theorem_9_8_normalized`.
* **§9.2.1, gap bound on the potential sublevel** (typo). The source prints $x^T s \le \psi^0/\rho$
  for $\log(x^T s) \le \psi^0/\rho$. The library proves the sharper exponential bound. See
  `Ye.lcpPotentialGap_le`.
* **Equation (9.13)** (typo). The first block prints the factor $(n+\rho)/(\Delta n)$ for
  $(n+\rho)/\Delta^k$. See `Ye.lcpScaledGradient`.
* **Theorem 9.10** (generalization). The source takes $\rho = \theta(n)$. The library allows every
  $\rho > 0$ with an explicit count, from a supplied strictly feasible start. See `Ye.theorem_9_10`.
* **Corollary 9.11** (reading). Polynomial solvability is stated as an explicit arithmetic count
  from a supplied strictly feasible start. See `Ye.corollary_9_11`.
* **§9.2.2, solvability from $\gamma(M,q,\epsilon) > 0$** (correction). The source asserts that
  $\gamma(M,q,\epsilon) > 0$ implies a solution. This fails at a single tolerance, see
  `Ye.lcpPositiveCondition_single_tolerance_counterexample`. The library assumes positivity at every
  $\epsilon > 0$. See `Ye.lcpSolution_exists_of_condition_pos` and `Ye.isQMatrix_of_condition_pos`.
* **Example 9.2** (correction). The source places the example in $\mathcal G$, but it has a
  negative-gap certificate. See `Ye.example_9_2_not_mem_lcpPotentialClass`.
* **Proposition 9.17** (reading). The bound $\min\{n\theta/|\lambda|, 1\}$ is taken to be $1$ when
  $\lambda(M) \ge 0$. See `Ye.lcpPMatrixResidualBound`.
* **Theorem 9.20** (reading). The assumption $\psi(x^0,s^0) \le O(n\log n)$ is made explicit as
  $n\log n + B$, and $B$ stays in the count. See `Ye.theorem_9_20`.
* **§9.3.1, the ellipsoidal problem and $p^k$** (typo). The source prints "maximize" and the garbled
  factors $(n+\rho)/(\Delta\rho)$ and $(n+\rho)/(\Delta\Delta^k)$. The library minimizes, with
  $(n+\rho)/\Delta^k$ in all blocks. See `Ye.glcpPotentialProjectedGradient`.
* **Theorem 9.23** (reading). The output is the printed disjunction of an absolute gap or a relative
  KKT certificate (the $\pi = 0$ branch has relative gap $2$), and the count keeps the initial
  potential. See `Ye.theorem_9_23`.
* **Theorem 9.24** (reading). "Generates a solution" is read as reaching gap below $\epsilon$; an
  exact solution exists by attainment. See `Ye.theorem_9_24` and `Ye.theorem_9_24_exists_solution`.
* **§9.3.3, removal of Assumption 9.6** (correction). The printed Phase I reduction can leave an
  unbounded third block (`Ye.glcpPhaseI_promotion_unbounded`), so the printed proof does not
  establish the claim. No counterexample to the conclusion is known. The library uses a dominating
  sum cap instead. See `Ye.glcpPhaseI_capped_run`.
* **Corollary 9.25** (reading). The approximation scheme is stated in an explicit binary cost model
  on the capped face of maximal support, with a normalized Farkas certificate for infeasible data.
  See `Ye.corollary_9_25_bit_complexity` and `Ye.corollary_9_25_interior_arithmetic`.
* **Examples 9.5–9.6** (typo). The printed multipliers $(0;-3;1)$ and $(0;-1;1)$ have the wrong sign
  for the convention of (9.26). See `Ye.example_9_5_kkt` and `Ye.example_9_6_kkt`.
* **Equation (9.33)** (correction). An $\epsilon$-minimizer need not be an $\epsilon$-KKT point, see
  `Ye.approxQuadraticMinimizer_not_approxKKT_counterexample`. Only the first conclusion is stated.
  See `Ye.indefiniteQpPotential_barrierBudget`.
* **Algorithm 9.3** (typo). The printed loop condition is the stopping test; the loop runs while
  both tests fail. See `Ye.algorithm_9_3`.
* **Equation (9.44)** (typo). The printed tolerance lacks the factor $\epsilon$. See
  `Ye.indefiniteQpWeight_shiftAllowance_eq`.
* **Proposition 9.29(ii)** (correction). The dual optimum of (9.49) need not be attained, see
  `Ye.quadraticBoxRelaxation_dualAttainment_counterexample`. Strict feasibility of the relaxation is
  assumed. See `Ye.proposition_9_29_upperCertificate`.
* **Theorem 9.32** (correction). A positive definite feasible matrix need not exist, see
  `Ye.theorem_9_32_posDef_counterexample`. Its existence is assumed. See `Ye.theorem_9_32`.
* **Theorem 9.35** (reading). $\hat x$ is generated from a Gram factor of an optimal relaxation
  matrix, and $q < \bar q$ is assumed. See `Ye.theorem_9_35`.

**Chapter 10.**

* **§10.1, box bounds** (typo). The infeasibility test compares the right-hand side with the lower
  bound $\underline b_i$; the printed comparisons lost their bars. See
  `Ye.presolveBoxInequality_feasible`.
* **Equation (10.13)** (typo). The printed sums omit the pivot weights $\Lambda_{kk}$ in the
  diagonal recurrence. See `Ye.choleskyColumn_pivot`.
* **§10.2.3, block Choleski factorization** (typo). Step 2 prints $L_{21} = M_{21}(L_{11}^{-1})^T$,
  missing $\Lambda_{11}^{-1}$. See `Ye.choleskyBlock_multiply`.
* **Theorem 10.1** (correction). The upper bound $(2m^3+1)I$ needs a bound on the omitted arcs and
  fails with parallel arcs, see `Ye.theorem_10_1_parallel_arc_counterexample`. It is proved for
  loopless networks with one arc per ordered pair of endpoints, and for at most $2m^2$ omitted arcs.
  See `Ye.theorem_10_1` and `Ye.theorem_10_1_of_arc_count`.
* **Exercise 10.1** (typo). The source prints $\beta m^{-2}$ and $2\beta m$. Since the normal matrix
  uses $D^2$, the bounds are $\beta^2 m^{-2}$ and $2\beta^2 m$. See `Ye.exercise_10_1`.
* **Exercise 10.1** (reading). The network is loopless, with at most one arc between any two nodes.
  See `Ye.exercise_10_1`.
* **Algorithm 10.1** (reading). The step takes the largest parameter keeping the curve in the
  neighborhood. A search that reaches the tolerance at an admissible parameter may stop there. See
  `Ye.algorithm_10_1`.
* **§10.4 and Exercise 10.4, artificial increment** (typo). The source prints $d_\theta = \gamma-1$,
  missing the factor $\theta$; the two agree at the start, where $\theta = 1$. The library uses
  $(\gamma-1)\theta$. See `Ye.homogeneousSelfDualNewton_theta_eq` and
  `Ye.homogeneousSelfDualReducedNewton`.
* **Algorithm 10.2** (correction). The initial basis must be support-compatible: from an arbitrary
  basis, a primal move can leave the optimal face, see
  `Ye.algorithm_10_2_arbitraryBasis_counterexample`. See `Ye.basisIdentifier_optimal_run`.
* **Theorem 10.3** (correction). The partition guess must be the strict complementarity partition
  $P^*$; for an arbitrary guess the conclusion fails at every gap, see
  `Ye.theorem_10_3_wrongPartition_counterexample`. See `Ye.theorem_10_3` and
  `Ye.theorem_10_3_rational_threshold`.
* **Exercise 10.3** (generalization). The radius $\zeta$ is uniform over all bases of $A$. See
  `Ye.optimalBasis_stable_nearby`.

## Not formalized

* **§1.1 and the notes sections §1.6–§10.6.** They are expository and contain no numbered results.
* **Examples other than 2.1–2.3 and 9.1–9.6.** They illustrate definitions and are out of scope.
* **Exercises not used in the text**, among them Exercises 5.5 and 5.11–5.13. They are out of scope.
* **Exercise 10.2.** Only the parts that Algorithm 10.1 uses are formalized.
* **The step bound printed before Theorem 10.2.** The printed formula is illegible; Theorem 10.2
  is proved with an explicit bound instead.
* **The second-order remark closing §9.4.3.** It is a remark without a precise statement.
* **Numerical experiments reported for the examples of Chapter 9.** They are not mathematical
  statements.
-/
