/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Introduction
import NumlibSurface.ElmanSilvesterWathen.PotentialFlow
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralMappedShapes
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralMeshGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramShape
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralEssentialBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter01.MixedParallelogramError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCellL2
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCentering
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearInterpolationError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearGalerkinError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearGeometricScaling
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearDistortion
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearLocalDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.NodalPoissonAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularPolynomialError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickMeshGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickLocalNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickNodalSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedronInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralHomogeneous
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ConformingNodalMassMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialMassBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialNodalInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonMatrixRayleigh
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.EstimatorDefinitions
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PolynomialInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ResidualLocalization
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ReducedQ4Correction
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleLift
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleLift
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleCover
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularVertexAverages
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleQ1SideTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleQ1VertexHat
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleInterfaceHat
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleInterfaceCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleNodalEnergyLower
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideContact
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleContactPoint
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPatch
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingL2
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularPatchError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleResidualReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingWeakMeans
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularClement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularMixedClement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideOscillation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMidpointCounterexampleMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMidpointCounterexample
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiencyCounterexample
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryWedges
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleFittedSobolevExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PressureVertexPatch
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingH1
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePatchCorrections
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleHatH1
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleSource
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularMassLumping
import NumlibSurface.ElmanSilvesterWathen.Chapter01.MixedPoincareCounterexample
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerProfile
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerGalerkinRate
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerDirichletRate
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerFractionalRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarPolynomialMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarPolynomialStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.MappedQuadrilateralStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter02.ConjugateGradientMinimax
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CGIterationBudget
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PoissonTotalError
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KrylovCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter02.ModifiedCholesky
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PoissonSubdomain
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter02.StationaryNeumann
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter02.MinresLocal
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1Refinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.AlgebraicMultigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareConditionAsymptotics
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquarePartition
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareLevelPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareFullMultigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.BrickJacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter02.BrickPhysicalStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.BrickConformingSpace
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicGalerkinApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicWeakApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SpatialSobolevBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SpatialGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubicMultigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.NeumannMultigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.NeumannTransferKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularQ2Stiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareQ2Multigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareCellAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareCoefficientEstimates
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.DrivenCavityReflection
import NumlibSurface.ElmanSilvesterWathen.Chapter03.DrivenCavityWeakReflection
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousAssembledRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CenteredPressureInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ContinuousPressureTest
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureProjectionForm
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionLinearRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.GradientPressureSupremum
import NumlibSurface.ElmanSilvesterWathen.Chapter03.WrongNormInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionStokesRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CoarsePressureFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualOrthogonality
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesRectangleStressResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCellResiduals
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangleCellDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementBoundaryFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementInterfaceNodes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementFluxTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementCellContainment
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementSideComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementAveragingFluxBound
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementCoefficientEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementCorrectionNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementTransferStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CoarseDivergenceDenseTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementVelocityTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementNodeGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleLowOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesNodalLift
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CollidingNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MixedStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.UniformPressureStabilization
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesStationary
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesPenalty
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesSpectralGap
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesErrorNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesMinresInertia
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TensorPressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TetrahedralPressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularPressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter04.ChebyshevPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PressurePCG
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TwoIntervalMinimax
import NumlibSurface.ElmanSilvesterWathen.Chapter04.MinresIterationScaling
import NumlibSurface.ElmanSilvesterWathen.Chapter04.MinresIntervalEnclosures
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter05.ControlTargetBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter05.ControlNodalLower
import NumlibSurface.ElmanSilvesterWathen.Chapter05.SineControl
import NumlibSurface.ElmanSilvesterWathen.Chapter05.ControlReferenceTargets
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamFunctionRegular
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Example612Coefficients
import NumlibSurface.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility
import NumlibSurface.ElmanSilvesterWathen.Chapter06.CharacteristicHeatLayer
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlinePetrovGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter06.IntervalBubbleAllWinds
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ResidualFreeBubbleInterior
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ShishkinGrid
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ResidualProjection
import NumlibSurface.ElmanSilvesterWathen.Chapter06.RectangleEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionRectangleCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionFaceMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter06.RectangularTransportAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter06.SquareTransportStencil
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TriangularTransportAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionMatrixBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionBoundaryMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter06.VerticalBottomResponse
import NumlibSurface.ElmanSilvesterWathen.Chapter06.VerticalBoundaryModes
import NumlibSurface.ElmanSilvesterWathen.Chapter06.VerticalModeNoAlternation
import NumlibSurface.ElmanSilvesterWathen.Chapter06.VerticalTopPulse
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineJacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineRegular
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareWeakMultiplication
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareDirichletNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1Nodal
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1DirichletApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1Transport
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1WeakMultiplication
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeightedSquareSine
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationProduct
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationForms
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationSpectral
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationAsymptotic
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLinePencil
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineAsymptotic
import NumlibSurface.ElmanSilvesterWathen.Chapter07.BlockLineGaussSeidel
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalQ1Jacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalSDJacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiAlgebra
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiFiniteMaximum
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiAsymptotic
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ConvectionSemicoarsening
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ConvectionMultigridGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter07.MultigridFEReconstruction
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinCoarseInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinRectangularInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StepOutletPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter08.BlasiusSlitTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StrongToWeak
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PoiseuilleReproduction
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PressureGauge
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesConformingNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NewtonInitialPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ReynoldsContinuation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilityEigenmodes
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinBranch
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinError
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealPressureJump
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealPicardCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealLinearApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealPairBestApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStabilityOfNodes
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealLinearRate
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesFirstOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilizedNavierStokesGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealNavierStokesApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealMeshDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealNavierStokesFirstOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesRate
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevTripleProduct
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesCompactNonlinearity
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedPicard
import NumlibSurface.ElmanSilvesterWathen.Chapter08.BranchRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LinearizedError
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LowOrderResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PoissonEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedStokesEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalizedResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.ContinuousSmallData
import NumlibSurface.ElmanSilvesterWathen.Chapter08.OptimalConstants
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MacroelementLeastSquaresCommutator
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MacroelementLSCInvertibility
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MixedPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressurePotential
import NumlibSurface.ElmanSilvesterWathen.Chapter09.StabilizedPCDMotivation
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureConvectionFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LiftedPicardResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter09.IdealBlockSolve
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter09.DistributiveRelaxation
import NumlibSurface.ElmanSilvesterWathen.Chapter09.NavierStokesFractionalStep
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedGradDiv
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyClassicalRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter10.HotWallFaceTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter10.ObstacleChannelSurface
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FlowRectangleCoverEmbedding
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter10.TimeAccuracy
import NumlibSurface.ElmanSilvesterWathen.Chapter10.ThetaAccuracy
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyKineticFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter10.RampedHeatBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyPerturbation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationConvectionBound
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter10.TraceAveraging
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter11.RectangularTraceValues
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityQ2Assembly
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityConductiveEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityRampEnergy

/-!
# Elman, Silvester and Wathen, *Finite Elements and Fast Iterative Solvers*

The second edition [elman2014finite] develops conforming finite element methods and iterative
solvers for incompressible flow. It starts from the Poisson and Stokes equations, covers
PDE-constrained optimization and convection–diffusion, and proceeds to steady and unsteady
Navier–Stokes equations and buoyancy-driven flow.

## Coverage

The introduction gives the classical differential operators and pointwise equations for
incompressible flow, mass localization on interior control volumes, the pressure-force Green
identity, and the divergence of Newtonian stress. Its potential-flow analysis gives
path independence of the signed line integral on simply connected open domains
and Bernoulli's pressure formula for smooth potential flow.
Chapter 1 contains the classical boundary equations, the square sine-series solution, and the
L-shaped reference domains, and the rational harmonic solution on the square. It also
gives continuous and discrete Neumann compatibility and uniqueness, the mixed-boundary
weak formulation and its classical converse under closure regularity, tensor-product
and simplex elements, global triangular nodal bases, affine triangle and tensor Gauss quadrature,
straight-edge Neumann quadrature, bilinear inversion on strictly convex quadrilaterals,
element assembly, and $P_1$ and rectangular $Q_1$ interpolation and Galerkin rates on
certified conforming meshes. The energy estimates use a minimum angle or aspect-ratio
bound and a compatible essential-edge lift. Square $Q_2$ scaling and conditional
higher-order rectangular interpolation rates use the weak top derivatives.
The matrix analysis gives stiffness and mass positivity and
diagonal mass equivalence for selected elements. For a fitted uniform square-grid
realization, the physical free-node stiffness is the tensor stencil of Problem 1.37.
The mixed weak Poisson problem
has a unique solution with an admissible lift and a positive-measure essential part
when the Sobolev inclusion is compact.
Chapter 2 gives the CG recurrence, its Galerkin characterization, and the
Chebyshev error bound, followed by the preconditioned method and stationary splittings.
The incomplete Cholesky recurrences have verified success and breakdown conditions,
including exact triangular solves, magnitude dropping, and the row-sum-preserving modification.
The domain-decomposition realization uses independent local stiffness solves and an interface block.
The singular-system analysis gives the compatible range solve, the
CG and PCG estimates, and Neumann coefficient and mass-weighted normalization.
The Lanczos compression and exact-arithmetic MINRES proofs give Algorithm 2.4,
including the local recurrence with one matrix-vector product per active step,
residual optimality, spectral bounds, and convergence by the grade for compatible data.
The geometric multigrid section gives two-grid correction and conditional energy contraction,
V- and W-cycle recursions, nested iteration, scaled Jacobi smoothing, and the sharp
square-stencil high-frequency factor. A uniform two-grid bound gives the recursive
W-cycle contraction, and contractive symmetric two-grid cycles give SPD responses.
The mass estimates relate volume loads to
coefficient norms in two and three dimensions under the uniform mass comparison.
The algebraic construction gives the first-level strength graph, coarsening pass,
and checked direct interpolation.
Chapter 3 gives the classical Stokes equations and four reference problems, including
exact Poiseuille and colliding flows, the planar stream-function–vorticity equations,
and the zero outlet pressure mean for the step under local $C^1$ velocity regularity.
A simply connected open planar domain admits a stream function for a $C^1$
divergence-free velocity.
Componentwise Green identities give the weak equations
for Sobolev-strong data and closure-regular classical fields. The weak saddle formulation
gives uniqueness under coercivity and the inf–sup condition. The mixed Galerkin analysis
gives the saddle matrix, identifies the discrete pressure kernel, proves the essential flux
condition, and gives the rectangular four-cell divergence, mass, stiffness, and jump
matrices and their checkerboard stabilization. The mixed forms
also give element assembly and affine triangle quadrature for the divergence and pressure mass.
Discrete coercivity and inf–sup yield B-stability, solvability, and quasi-optimal approximation.
The Schur analysis connects the weighted inf–sup and Rayleigh quotients, identifies
the coupling spectrum with the signed singular values of the whitened divergence,
and bounds the effective Schur condition number on the positive spectrum.
Chapter 4 gives the Uzawa pressure iteration, the weighted MINRES recurrence
and residual optimality through termination, the natural Stokes error norm,
and spectra of the ideal Schur and pressure-mass preconditioned systems. For enclosed
flow, the nonzero pressure-mass spectrum obeys the stabilized gap estimates, and
compatible singular systems admit the exact two-interval Chebyshev bound.
The logarithmic MINRES pair budget is uniform for fixed spectral endpoints and
has the corrected $\delta^{-3/4}$ dependence under the inner endpoint comparisons.
Chapter 5 gives the continuous Poisson control problem, its four reference examples,
the weak optimality characterization, and the full and reduced Galerkin systems.
The shared-basis Schur analysis gives a mesh-uniform inf–sup lower bound under
the state Poincaré inequality. Exact block preconditioning gives a three-step MINRES
bound, and the matched Schur model gives regularization-uniform spectral bounds.
Chapter 6 gives convection–diffusion scaling, exact outflow profiles, reduced streamline
transport, the Sobolev convection boundary identity, and mixed weak well-posedness.
Mixed-boundary Galerkin analysis gives gradient quasi-optimality and an explicit
mesh Péclet error bound on conforming $P_1$ triangles and fitted $Q_1$ rectangles.
It also gives streamline diffusion, vanishing cell Laplacians for triangular $P_1$ and
physical rectangular $Q_1$, and local bubble existence and positive means under
closure regularity. The error assessment gives global residual localization
on conforming triangles, conditional estimator reliability, and counterexamples to two
printed oscillation claims. The matrix analysis
gives uniform stencil formulas, sine-mode reduction, and modal oscillation criteria.
Chapter 7 gives GMRES residual estimates, exact-arithmetic GMRES, BiCG and BiCGSTAB
recurrences, stationary splittings,
and multidirectional residual sweeps. The rediscretized V-cycle and two-grid identity
give a uniform contraction under common smoothing and approximation bounds.
Chapter 8 gives the steady Navier–Stokes and Euler models, their scaling, the weak
convection form, and the boundary flux identity for smooth fields. The weak iteration
analysis gives the residual and mixed Newton derivative, the Picard–Oseen equivalence,
and local Newton and strict small-data velocity convergence under their stability hypotheses.
Under continuous coercivity, cancellation and inf–sup hypotheses, the solenoidal Oseen
fixed point gives a small-data solution and recovers its mean-zero pressure.
The Galerkin system
gives Oseen and Newton linearizations and the coefficient Jacobian. The enclosed-flow
analysis gives the mixed error identity and small-data Galerkin estimates. Chapter 9 gives block
factorizations, spectral bounds, exact-preconditioner iteration counts, and the
comparison of physical GMRES iterates. The pressure Schur approximations include the exact
commutator defect, weighted column minimization for the least-squares formula, and
the generalized pressure-potential spectrum on the rectangular four-cell patch.
The solver analysis gives the Schur and LSC isomorphisms on the enclosed-pressure gauge,
projected PCD, compatible singular GMRES termination, and the SIMPLE splitting.
The nonlinear analysis gives the Galerkin correction system,
residual stopping rule, and local inexact Newton convergence. The chapter discussion
gives Vanka patches, the distributive change of variables, and augmented block algebra.
Chapter 10 gives unsteady Navier–Stokes models, time scaling, and ramped reference data.
The temporal discretization gives the split stages and their scalar diffusion stability,
convergence to a steady heat lift under the mixed energy assumptions. For
homogeneous Dirichlet velocity, Sobolev convection cancels in the continuous
and Simo–Armero energy balances. The finite-energy class and the physical disk
trace give a concrete realization of the homogeneous case. The endpoint trapezoidal,
variable-step AB2 integration, averaging, and step-size identities are also proved.
Endpoint trapezoidal accuracy includes the extrapolated wind, weak momentum defects,
and an accumulated bound for fixed dissipative linear problems. The implicit
theta schemes have local defect bounds for the reduced momentum equation,
including frozen and extrapolated midpoint winds.
The fully discrete Oseen step gives the mass and lift contributions, the saddle
factorization, and small-step Schur limits for exact and modeled pressure blocks.
Chapter 11 gives the dimensional and scaled Boussinesq equations, rectangular
cavity data with arclength traces, the vertical conductive profile, classical lateral
thermal uniqueness, and the obstruction to a motionless laterally heated equilibrium.
The mixed Green identities use the physical no-slip and thermal wall traces. The weak
formulation gives the coupled trapezoidal increments, adaptive controls, and the assembled
block system with both essential lift contributions. The perturbation energy decays under
the stated coupled production and dissipation bounds. The solver analysis
gives block elimination, a gauge for consistent enclosed systems, and a two-step
GMRES bound for exact invertible block preconditioning.

## Contents

| Source | Module | Subject |
|---|---|---|
| Models of incompressible fluid flow | `Introduction`, `PotentialFlow` | Classical flow equations and potentials |
| §1.1 Reference problems | `Chapter01.Section01`, `Chapter01.CornerProfile` | Poisson conditions, square solution, and the L-shaped corner |
| §1.2 Weak formulation | `Chapter01.Section02` | Green’s identity and trace spaces |
| §1.3 Galerkin finite elements | `Chapter01.Section03`, `Chapter01.QuadrilateralMeshGeometry`, `Chapter01.QuadrilateralNodalAssembly` | Assembly, simplex and tensor elements, fitted triangle traces, and conforming mapped quadrilaterals |
| §1.4 Implementation | `Chapter01.Section04`, `Chapter01.QuadrilateralMappedShapes`, `Chapter01.NodalPoissonAssembly` | Element maps, weak mapped stiffness, assembly, and quadrature |
| §1.5 Error theory | `Chapter01.Section05`, `Chapter01.RectangularTensorAssembly`, `Chapter01.RectangleH2Continuity`, `Chapter01.PoissonRectangleRefinement`, `Chapter01.PoissonRectangleExtension`, `Chapter01.TriangularPolynomialError`, `Chapter01.ParallelogramError`, `Chapter01.ParallelogramShape`, `Chapter01.MixedParallelogramError`, `Chapter01.BilinearGalerkinError`, `Chapter01.EstimatorDefinitions`, `Chapter01.ResidualLocalization`, `Chapter01.RectangleSideTraceBounds`, `Chapter01.RectangularPatchError`, `Chapter01.RectangularBubbleEstimator`, `Chapter01.RectangleResidualReliability`, `Chapter01.RectangleBubbleRecovery`, `Chapter01.RectangularClement`, `Chapter01.RectangleClementReliability`, `Chapter01.RectangularMixedClement`, `Chapter01.RectangleBubbleReliability` | Galerkin error, higher-order conforming approximation, localized residuals, and fitted rectangular bubble solves |
| §1.5 Fitted rectangular domains | `Chapter01.RectangleLipschitzGeometry`, `Chapter01.RectangleFittedSobolevExtension` | Local Lipschitz charts and bounded $H^2$ extension |
| Remark 1.20 | `Chapter01.BilinearGeometricScaling`, `Chapter01.BilinearDistortion`, `Chapter01.BilinearLocalDensity` | Small-distortion chart bounds and local weak $H^2$ approximation |
| §1.5.1 Corner rate | `Chapter01.CornerGalerkinRate`, `Chapter01.CornerDirichletRate`, `Chapter01.CornerFractionalRegularity` | Full Dirichlet triangular and rectangular convergence and fractional regularity on the L-shaped domain |
| §1.6 Matrix properties | `Chapter01.Section06`, `Chapter01.PlanarStiffness`, `Chapter01.PlanarPolynomialMass`, `Chapter01.PlanarPolynomialStiffness`, `Chapter01.MappedQuadrilateralStiffness` | Mass, stiffness, and diagonal scaling |
| §2.1 The conjugate gradient method | `Chapter02.Section01`, `Chapter02.ConjugateGradientMinimax`, `Chapter02.CGIterationBudget`, `Chapter02.PoissonTotalError`, `Chapter02.KrylovCorrection` | CG convergence, mesh-scaled stopping, total gradient error, and exact Krylov correction |
| §2.2 Preconditioning | `Chapter02.Section02`, `Chapter02.ModifiedCholesky`, `Chapter02.PoissonSubdomain` | PCG, splittings, incomplete Cholesky, and subdomain solves |
| §2.3 Singular systems | `Chapter02.Section03`, `Chapter02.StationaryNeumann` | Compatible range solve, CG, and PCG |
| §2.4 Lanczos and MINRES | `Chapter02.Section04`, `Chapter02.MinresLocal` | Short recurrence and spectral bounds |
| §2.5 Multigrid | `Chapter02.Section05`, `Chapter02.PlanarP1Refinement`, `Chapter02.RectangularGeometricApproximation` | Galerkin correction, physical prolongation, rectangular two-grid approximation, cycles, and smoothing |
| §3.1 Reference problems | `Chapter03.Section01` | Classical equations, flux, reference flows |
| §3.2 Weak formulation | `Chapter03.Section02` | Stokes saddle problem and uniqueness |
| §3.3 Mixed Galerkin approximation | `Chapter03.Section03`, `Chapter03.RectangularDiscontinuousPressure` | Saddle matrix, pressure kernels, and cell flux |
| §3.4 Mixed approximation error | `Chapter03.Section04` | Mixed forms and quasi-optimality |
| §3.4.1 Discontinuous pressure cell tests | `Chapter03.RectangularDiscontinuousCellRows`, `Chapter03.RectangularDiscontinuousAssembledRows` | Assembled Q₂ weak divergence rows and the centered cell flux test |
| §3.5 Matrix properties | `Chapter03.Section05` | Weighted Schur forms and inf–sup |
| §4.1 Preconditioned MINRES | `Chapter04.Section01` | Weighted residuals and Uzawa |
| §4.2 Preconditioning | `Chapter04.Section02`, `Chapter04.StokesStationary`, `Chapter04.StokesPenalty`, `Chapter04.StokesErrorNorm`, `Chapter04.TensorPressureMass`, `Chapter04.TriangularPressureMass`, `Chapter04.ChebyshevPressure`, `Chapter04.PressurePCG`, `Chapter04.TwoIntervalMinimax` | Schur bounds, error norms, pressure mass, and MINRES |
| §4.2.4 MINRES convergence | `Chapter04.MinresIterationScaling`, `Chapter04.MinresIntervalEnclosures` | Residual tolerances and spectral enclosures |
| §5.1 Reference problems | `Chapter05.Section01` | Tracking objective and reference data |
| §5.2 Optimization and discretization | `Chapter05.Section02` | Galerkin KKT system and reduction |
| §5.3 Preconditioning | `Chapter05.Section03` | Ideal MINRES, Richardson, and matched Schur bounds |
| §6.1 Reference problems | `Chapter06.Section01` | Nondimensionalization and exact layers |
| §6.2 Weak formulation and the convection term | `Chapter06.Section02` | Flux and solvability |
| §6.3 Streamline diffusion | `Chapter06.Section03` | Residual-free bubble condensation and stabilized stencils |
| §6.4 Theory of errors | `Chapter06.Section04`, `Chapter06.StreamlineError` | Galerkin and streamline rates, residual bounds |
| §6.5 Matrix properties | `Chapter06.Section05` | Stencils, sine modes and oscillation |
| §7.1 Krylov subspace methods | `Chapter07.Section01` | GMRES, BiCG and BiCGSTAB |
| §7.2 Preconditioning and splittings | `Chapter07.Section02` | Spectra and block sweeps |
| §7.3 Multigrid | `Chapter07.Section03` | Rediscretized V-cycle and two-grid contraction |
| §8.1 Reference problems | `Chapter08.Section01` | Steady equations, scaling, exact flows |
| §8.2 Weak formulation | `Chapter08.Section02`, `Chapter08.StrongToWeak`, `Chapter08.ContinuousSmallData`, `Chapter08.PerturbationEnergy`, `Chapter08.OptimalConstants`, `Chapter08.StabilityEigenmodes` | Weak equations, optimal constants, and stability |
| §8.3 Galerkin approximation | `Chapter08.Section03` | Oseen and Newton assembly |
| §8.4 Error analysis | `Chapter08.Section04`, `Chapter08.LinearizedError` | Mixed error identity and small-data Galerkin estimates |
| §9.1 General strategies for preconditioning | `Chapter09.Section01` | Block algebra, Theorem 9.2 |
| §9.2 Schur approximations | `Chapter09.Section02`, `Chapter09.MixedPCD`, `Chapter09.PressureConvectionFlux`, `Chapter09.PressurePotential`, `Chapter09.StabilizedPCDMotivation` | Physical pressure stencils, commutators, and the mixed pressure-potential pencil |
| §9.2.2 Pressure gradient | `Chapter09.PressureGradient` | Physical boundary correction |
| §9.3 Solvers and performance | `Chapter09.Section03` | Pressure gauge, GMRES, and SIMPLE |
| §9.4 Nonlinear iteration | `Chapter09.Section04`, `Chapter09.AugmentedGradDiv` | Inexact Newton, relaxation, and grad–div augmentation |
| §10.1 Reference problems | `Chapter10.Section01` | Unsteady models, ramps, circulation, and weak transfer |
| §10.2 Temporal discretization | `Chapter10.Section02`, `Chapter10.TimeAccuracy`, `Chapter10.ThetaAccuracy` | Split stages, energy, and temporal accuracy |
| §10.2 Kinetic energy | `Chapter10.UnsteadyEnergy`, `Chapter10.UnsteadyPerturbation` | No-slip convection, energy class, and perturbation decay |
| §10.3 Iterative solvers | `Chapter10.Section03` | Oseen blocks and mass limits |
| §11.1 Reference problems | `Chapter11.Section01` | Boussinesq scaling, cavity traces and profiles |
| §11.2 Weak and discrete formulations | `Chapter11.Section02` | Physical Green identities and coupled steps |
| §11.3 Iterative solvers | `Chapter11.Section03` | Elimination and block preconditioning |

## Conventions

* The space of positions and velocities is `ElmanSilvesterWathen.FlowSpace n`, the Euclidean
  space with $n$ coordinates. A time-dependent field has domain $\mathbb{R}\times\mathbb{R}^n$.
* The module uses classical Fréchet derivatives for the pointwise equations, Mathlib's gradient
  and Laplacian, and the divergence defined by `EuclideanSpace.div`.
* The pressure in the steady Navier–Stokes equations has been divided by the constant density.

## Deviations from the source

* **Introduction, Newtonian shear stress** (correction). The stress uses twice the strain so
  that in incompressible flow the dynamic viscosity is the coefficient of the vector Laplacian.
  See `ElmanSilvesterWathen.newtonianShearStress`.
* **Introduction, fluid potential** (correction). The integral has a minus sign to give the
  printed negative gradient convention. See `ElmanSilvesterWathen.flowPotential`.
* **Example 1.1.3** (reading). The continuous Dirichlet problem uses the analytic trace as
  boundary data. The source specifies its finite element interpolant as discrete boundary
  data. See `ElmanSilvesterWathen.Chapter01.example_1_1_3`.
* **Section 1.2, classical converse** (reading). The interior equation follows pointwise
  for a sufficiently regular representative and continuous source. With a closed
  Dirichlet part, the boundary equalities hold almost everywhere on their respective
  surface measures.
* **Sections 1.3.2 and 1.3.4** (reading). The tensor polynomial spaces are the spans of
  products. The general element is a linear combination of the monomials listed in the text.
* **Section 1.4.1** (reading). The triangle gradient transform uses the signed inverse
  Jacobian. Integration uses the absolute determinant. Exact load quadrature depends on
  the degree of both the source and the shape function.
* **Section 1.4.2** (reading). Tensor Gauss exactness uses the degree in each reference
  coordinate. The physical polynomial stiffness rule uses a constant Jacobian.
* **Lemma 1.2** (correction). The mixed Poincaré–Friedrichs constant depends on both
  the domain and the essential boundary part. The abstract compact inclusion and trace
  hypotheses are proved for bounded $C^1$ domains and triangulated polygons without slits.
* **Lemma 1.5** (reading). The trace estimate uses the $H^1$ norm. Smooth boundary
  cutoffs rule out a bounded extension of classical restriction from $L^2(\Omega)$.
* **Equations (1.93)–(1.94)** (correction). In the subtractive residual convention,
  the natural boundary residual is the outward trial flux minus the prescribed flux.
  The fitted rectangular localization uses matching full sides in a triangular refinement.
* **Lemma 1.26** (reading). On fitted mixed meshes, side-connected incident
  cells supply the averaging chains at each vertex. A locally preconnected
  domain intersection at each boundary vertex suffices. The full Dirichlet
  case also admits the separate whole-side construction at pinched vertices.
* **Theorem 1.24** (correction). A rectangular $Q_1$ flux jump can be
  affine along a side. Two unit squares give zero midpoint corrections and
  positive energy error in `Chapter01.RectangleMidpointCounterexample`.
  The reliability theorem includes side oscillation around the midpoint-weighted
  constant. With constant side residuals the estimate has the form (1.101).
* **Proposition 1.29** (correction). On a fixed square, a sequence of mean-one
  sources gives positive midpoint estimators and arbitrarily small energy
  errors in `Chapter01.RectangleBubbleEfficiencyCounterexample`. The general
  efficiency estimate includes volume oscillation.
* **Theorem 1.33** (reading). The mixed problem has a fixed positive-measure essential part
  and compact Sobolev inclusion. Fitted free nodes remain after deleting those on the
  prescribed whole essential edges.
* **Problem 1.38** (normalization). The exact row load for a constant physical source
  $a$ on the cubic grid is $h^3 a$. In the displayed convention $h^2 f_{i,j,k}$ this
  corresponds to $f_{i,j,k}=ha$.
* **Algorithm 2.1** (reading). The sequence is constant after exact convergence.
* **Equation (2.11)** (reading). The relative error is zero for an exact initial iterate by
  total division. The finite-spectrum infimum is attained.
* **Section 2.3** (reading). The singular PCG energy estimate uses a positive
  definite preconditioner. The stationary convergence proof uses an invariant
  complement with spectral radius below one.
* **Equation (2.49)** (correction). The kernel of exact coarse correction is the
  prolongated coarse space. A single cycle can also remove error through smoothing.
* **Figure 2.4** (qualification). The midpoint oscillations span the
  transpose-restriction kernel. On a five-node Neumann grid, a midpoint
  oscillation gives a nonzero stiffness-weighted restriction.
* **Section 2.5.3** (reading). The direct interpolation formula uses the full
  row sum. The checked construction requires a strong coarse neighbor for each
  fine row and establishes positive definiteness of the Galerkin coarse problem.
  The recursive construction promotes uncovered fine rows and stops when the
  repaired splitting no longer reduces dimension.
* **Algorithm 2.2** (reading). The PCG state is fixed after exact termination.
* **Algorithm 2.3** (correction). The retained off-diagonal formula divides the
  entire difference between the matrix entry and the inner-product sum by the pivot.
* **Equation (2.23)** (correction). The symmetric change of coordinates preserves the
  norm, with the same power on both sides. See
  `ElmanSilvesterWathen.Chapter02.poissonCongruence_energy_spectrum`.
* **Equations (2.28)–(2.29)** (reading). Stationary convergence uses the unit disk for
  a general complex spectrum and the interval $(0,2)$ for the real-spectrum case.
* **Equations (2.20)–(2.21)** (generalization). An upper bound on the spectral condition
  number suffices for the residual-to-error estimate.
* **Equations (3.20) and (3.24)** (correction). The essential trace fibre is closed, and
  the quadratic term in the saddle functional carries a factor of one half.
* **Section 3.1** (reading). The smooth classical predicate uses continuous velocity,
  pressure, and velocity-derivative traces on the closure. The step geometry and data
  are defined separately, permitting singularities in later solution theories.
* **Section 3.3.2, jump stabilization** (reading). The four-cell parameter $1/4$ is
  sharp on the four-cell patch. A two-by-three equal-area patch has a jump mode
  with relative eigenvalue $5/4$ at that parameter.
* **Equation (3.187)** (correction). A sum-of-roots lower bound with constant
  $\delta$ gives a squared Schur lower bound with constant $\delta^2/2$.
* **Section 4.2** (reading). The positive enclosed-flow Schur lower bound uses
  a pressure gauge. The ideal three-step MINRES bound allows earlier convergence.
* **Equation (5.11)** (correction). The multiplier Schur block eliminates state
  and control from the full system and state from the reduced system.
* **Example 6.1.1** (typo). The layer decays with exponent $(y-1)/\epsilon$ as in (6.7).
* **Examples 6.1.2–6.1.4** (reading). The variable-wind side profiles form a family,
  and discontinuous wall data are specified pointwise on open faces.
* **Definitions 6.1 and 6.2** (generalization). The bounds are stated on real normed spaces.
* **Equation (6.14)** (reading). One zero essential trace suffices to restrict the
  flux to the Neumann boundary. The wind is continuous on the closure with a
  continuous extension of its derivative. Outflow yields a nonnegative flux.
* **Section 6.2, Lax–Milgram** (generalization). An admissible lift allows nonzero
  Dirichlet data. The mixed Poincaré–Friedrichs inequality with constant $C$
  gives full Sobolev-norm coercivity with constant $\epsilon/C^2$.
* **Equations (6.29)–(6.41)** (reading). Constant cell source and wind give a
  constant residual for affine shapes. The conforming Neumann load retains the
  viscosity factor from (6.11).
* **Equations (6.61)–(6.62)** (correction). The outgoing computed Neumann derivative minus
  the prescribed derivative is the flux residual subtracted in the local equation.
* **Theorem 6.9 and Remark 6.10** (correction). Zero wind can hide nonzero cell oscillation
  in (6.65). The corrected weight is $h_T/\epsilon$ under the residual test stability
  hypotheses. Constant data on rectangular $Q_1$ cells can still produce oscillation.
* **Section 6.5** (correction). The Neumann load uses the viscosity factor from (6.15).
  At small mesh Péclet number a high Q₁ mode can have two negative roots.
* **Problem 6.1** (correction). The blow-up of the interval bubble derivative is at
  $x=L$. The printed $x=1$ is the outflow on the unit interval.
* **Algorithm 7.1** (reading). An exact Hessenberg least-squares minimizer specifies the
  iterate, and its coordinates solve the Givens triangular system. A zero Arnoldi
  remainder can report breakdown on a singular system.
* **Theorems 7.1 and 7.2** (reading). The minimax is an infimum over complex polynomials.
  For a complex ellipse the Chebyshev denominator uses the modulus at the exterior
  Joukowski preimage.
* **Equation (7.10)** (typo). The transpose acts on the current left vector.
* **Equation (7.12)** (correction). The residual is the negative trailing projected term.
* **Section 8.1** (reading). The classical traction uses continuous closure extensions
  of pressure and the velocity derivative. The step geometry and the conditional
  outlet-pressure theorem are separate from this regular solution class.
* **Equations (8.10) and (8.52)** (correction). A body force pairs with velocity over
  the volume. The mixed weak formulation also accepts any continuous momentum load.
* **Equation (4.25)** (correction). The consistent affine triangular pressure mass matrix
  has multiplier \(\lvert K\rvert/12\) when the integer matrix has diagonal entries two.
* **Remark 4.4** (reading). The assembled rectangular and brick Q₁ comparison uses
  affine cells with matching traces on their intersections.
  The biquadratic rectangle comparison is in `Chapter04.RectangularQ2PressureMass`.
  The tetrahedral pressure shapes in `Chapter04.TetrahedralPressureMass` are affine
  barycentric coordinates.
* **Section 4.2.2, spectral gap** (correction). The leading negative endpoint term is
  `-γθ√δ`. The square Dirichlet Jacobi comparison has a sharp quadratic mesh limit.
* **Equations (4.51)–(4.52)** (correction). The two-interval quadratic reflects about
  the midpoint `(c - b) / 2` of the inner endpoints.
* **Section 9.1 and Problem 9.2** (correction). The exact diagonal and triangular
  preconditioners give upper bounds of three and two GMRES steps. The triangular bound
  is attained exactly when the lower block acts nontrivially on the initial residual.
* **Problem 9.1** (reading). Each pressure mode gives two distinct roots. The additional
  eigenvalues are counted with multiplicity across modes.
* **Equation (9.73)** (correction). Residual-power forcing with exponent $\alpha>0$
  guarantees local order $\min(2,1+\alpha)$.
* **Equation (9.75)** (correction). The nonlinear residual evaluates the Picard
  block at the current velocity. The Newton derivative also acts on the increment
  through the wind slot.
* **Equations (10.13)–(10.18)** (correction). Subtracting a time-dependent
  boundary lift adds the negative of its time derivative to the heat source.
  Unforced exponential decay applies to the homogeneous steady-state perturbation.
* **Equations (10.19)–(10.20)** (correction). Both fractional substeps require
  an interior split parameter, since their denominators are nonzero.
* **Section 10.2.3** (correction). Endpoint trapezoidal and midpoint convection
  differ by one quarter of the convection pairing of the two endpoint differences.
* **Equation (10.37)** (reading). The step-size formula and retry threshold use a
  strictly positive error estimate. The source supplies no zero-error controller branch.
* **Section 10.3** (reading). The exact small-step LSC identity uses the full
  velocity mass metric. A diagonal metric gives a comparison under mass
  equivalence assumptions.
* **Example 11.1.2** (reading). The reference uses the benchmark coordinates
  $(0,4)\times(0,1)$ and the reported nondimensional coefficients.
* **Equations (11.27)–(11.29)** (reading). The thermal coefficient represents
  the scaled temperature increment, matching the buoyancy factor in the momentum row.

* **Problem 9.4** (correction). The Riesz gradient uses the velocity mass inverse.
* **Section 9.4, augmented velocity equation** (correction). The positive weak grad–div
  term has strong form `-γ ∇(div u)` when the test velocity has homogeneous trace.

## Not formalized

* **Chapter 1.** The regularity of the corner profile is pending. Global tetrahedral and tensor-product spaces, concrete essential
  trace assembly for cut edges, stiffness pullback for the resulting mapped shapes,
  construction of the canonical uniform square grid and other rectangular refinement
  certificates, higher-order conformity, and higher-order
  or spatial mass and stiffness scaling remain open.
* **Chapter 2.** Incomplete Cholesky condition-number scaling, sparse complexity,
  broader geometric multigrid approximation and convergence, and concrete
  algebraic coarse-approximation rates remain open.
* **Chapter 3.** Corner results, concrete mesh-pair stability, geometric rates,
  stabilized consistency, and coupled residual estimates are pending.
* **Chapter 4.** Geometric stability and stabilization constants for concrete mixed
  families, practical multigrid, and remaining inexact block estimates are pending.
* **Chapter 5.** The analytic optimality and trace proofs for the reference examples,
  the concrete planar nodal Rayleigh estimate and quantitative
  bounds for a concrete inexact multigrid realization of the preconditioners are pending.
* **Chapter 6.** The exact side profiles in Example 6.1.2, characteristic and interior
  layer widths, and the stream-function existence and level parametrization are pending.
  The convection boundary identity for winds of lower regularity and the domain results for
  general bounded Lipschitz domains are pending. The fitted rectangular rate is proved in `Chapter06.StreamlineError`. For the error estimators, rectangular
  residual localization, mesh-uniform stability of the coarse and correction-space tests,
  the streamline diffusion coarse-test bound, and patch efficiency are pending.
  Section 6.3 still needs higher-order mesh-uniform inverse constants, condensation with
  variable cell residuals, strict pointwise positivity, and explicit two-dimensional
  bubble profiles.
  Section 6.5 still needs the conforming assembly bridge and general transformed boundary load.
* **Chapter 7.** The line-splitting stencil estimates, continuum spectral limits,
  multidirectional sweep estimates, concrete streamline mesh hierarchies, and geometric
  two-grid smoothing and approximation bounds are pending.
* **Chapter 8.** The step outlet trace regularity, one-sided plate traces, Sobolev
  convection cancellation, geometric hypotheses for continuous small-data existence,
  existence for general forcing, approximation of general
  nonsingular branches, geometric rates, mixed-boundary and rectangular residual localization,
  and the estimator inequalities are pending.
* **Chapter 9.** Mesh boundary conditions for the pressure models, the remaining pressure stabilizers,
  the assembled gauge pressure-operator hypotheses, PCD spectral bounds, and iterative
  experiments are pending.
* **Chapter 10.** Obstacle-domain traces and Sobolev regularity for the reference domains,
  existence, open-boundary Sobolev kinetic fluxes, and global temporal and spatial
  approximation analysis remain pending.
* **Chapter 11.** Concrete conforming cavity spaces and pressure blocks,
  discrete stability, and periodic
  branches are pending.
-/
