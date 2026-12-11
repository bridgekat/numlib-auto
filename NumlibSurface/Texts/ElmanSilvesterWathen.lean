/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCellL2
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearCentering
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearDistortion
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearFittedError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearGalerkinError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearGeometricScaling
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearH2Continuity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearInterpolationError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearLocalDensity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearVertexStars
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearWeakInterpolation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickInterpolation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickLocalNodal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickMeshGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BrickNodalSpaces
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ConformingNodalMassMatrix
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerDirichletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerFractionalRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerGalerkinRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerProfile
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.MappedQuadrilateralStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.MixedParallelogramError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.MixedPoincareCounterexample
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ParallelogramError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarPolynomialMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarPolynomialStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonMatrixRayleigh
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PolynomialInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PressureVertexPatch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralEssentialBoundary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralMappedShapes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralMeshGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBoundaryWedges
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiencyCounterexample
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleReliability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleSource
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleClementReliability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleContactPoint
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCover
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleHatH1
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleInterfaceCorrection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleInterfaceHat
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePatchCorrections
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1SideTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1VertexHat
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleResidualReliability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideContact
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideOscillation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSimpsonQuadrature
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPatch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingH1
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingL2
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingWeakMeans
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularClement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularMixedClement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularPatchError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularVertexAverages
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ReducedQ4Correction
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ResidualLocalization
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.SpatialMassBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.SpatialNodalInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.SpatialStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedronInterpolation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleClementAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleClementLocal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleClementVertex
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleNodalEnergyLower
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleResidualDual
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangularMassLumping
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangularPolynomialError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BoxTensorCycles
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BoxTensorMultigrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BrickJacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BrickPhysicalStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.CGIterationBudget
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.ConjugateGradientMinimax
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.CubicMultigrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.GalerkinSymmetricSmoothing
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.IncompleteCholeskyRounding
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.MinresLocal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.MinresSourceCheck
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.ModifiedCholesky
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.NeumannMultigrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Jacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1JacobiCycles
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Multigrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Refinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PoissonModifiedIC
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PoissonTotalError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareCellAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareCoefficientEstimates
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareConditionAsymptotics
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePoissonIC0
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePoissonICComparison
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.UniformSquarePartition
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CenteredPressureInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CoarseDivergenceDenseTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CoarsePressureFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ContinuousPressureTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedStabilizedLiftRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedTaylorHoodLiftRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1NaturalOutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1NaturalOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1OutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionOutlet
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletData
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedStabilizedTheorems
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedTaylorHoodTheorem
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FullPressureOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.GradientPressureSupremum
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedPressureTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementAveragingFluxBound
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementBoundaryFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCellContainment
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCoefficientEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCorrectionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementInterfaceNodes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementMassConservation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementNodeGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementSideComparison
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementTransferStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementVelocityTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MixedStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MixedTaylorHoodLiftEstimate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.NaturalOutletTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PlanarStokesStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleLowOrder
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleTaylorHood
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureProjectionForm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionLinearRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangleCellDivergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousAssembledRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCenterMoments
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousEdgeMoments
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousGeneralGrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousMeshStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPairKernel
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressureExpansion
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2PZeroTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1AssembledTests
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1Connected
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1LocalControl
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1LocalInfSup
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1PressureRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1UniformInfSup
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2SideCorrection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularSideMidpointLocalRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.SimplexVelocityBubbles
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.SmoothNaturalOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesBogovskiiBoundedSmooth
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesCellResiduals
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesDirichletSchurBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesDivergenceCover
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesMixedBrickSchur
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesMixedLipschitzDivergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesNaturalBoundaryFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesPressureOverlap
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesPressurePoisson
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesStepCartesian
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesStepInletLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesStepWeakInterior
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesStepWeakRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesStepWeakSolution
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroExtension
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarInteriorBubble
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularBisectedEdgeFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularCellFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularJumpStabilization
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularRedMacroelement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodEdgeTests
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMacroPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.UniformPressureStabilization
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.WeakFittedPressureApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.WrongNormInfSup
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.ChebyshevPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.EnclosedStokesUngauged
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.MinresIntervalEnclosures
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.PressurePCG
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesErrorNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesMinresInertia
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesPenalty
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesStationary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TensorPressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TetrahedralPressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TriangularPressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TwoIntervalMinimax
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.ControlReferenceTargets
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.ControlTargetBoundary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.SineControl
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.CharacteristicEllipticLayer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.CharacteristicHeatLayer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.CharacteristicWeakSolution
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ConstantWindInteriorRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ConvectionMatrixBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Example612Coefficients
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.IntervalBubbleAllWinds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.MixedWeakComparison
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ObliqueDirichletJumpLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.RectangleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.RectangularTransportAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ReferenceSquarePoissonRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ResidualProjection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.SquareTransportStencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamFunctionRegular
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedCorrectionBoundary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedInteriorLayer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedJumpDistribution
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedJumpWeakCorrection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedLayerBarriers
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedLayerLower
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedPhysicalSolution
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TriangularTransportAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalBottomResponse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalBoundaryModes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalModeNoAlternation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.VerticalTopPulse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.ConvectionMultigridGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareDirichletNodal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareLineAsymptotic
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareLineJacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareLinePencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareLineRegular
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1DirichletApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Nodal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Transport
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1WeakMultiplication
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareWeakMultiplication
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalJacobiAlgebra
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalJacobiBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalQ1Jacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.VerticalSDJacobi
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.WeakMultiplicationAsymptotic
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.WeakMultiplicationForms
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.WeakMultiplicationProduct
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.WeakMultiplicationSpectral
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.WeightedSquareSine
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.BlasiusSimilarity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.BlasiusSlitTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.BranchRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.ContinuousSmallData
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.EnclosedIdealStokesStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesConformingNorms
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataNewton
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinBranch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinCompactBranch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealLinearApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealLinearRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealPairBestApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealPicardCorrection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealPressureJump
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealStokesStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealStokesStabilityOfNodes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.OptimalConstants
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.PerturbationEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.PoiseuilleReproduction
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.PressureGauge
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.SobolevTripleProduct
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StepOutletPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesFirstOrder
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StrongToWeak
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.AugmentedGradDiv
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.FractionalStepDiscreteProjection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.FractionalStepProjectionBoundary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.FractionalStepWeakMassProjection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.FractionalStepWeakNeumann
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.MixedPCD
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.FlowRectangleCoverEmbedding
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.HotWallFaceTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.ObstacleChannelSurface
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.ThetaAccuracy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.TimeAccuracy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.UnsteadyEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavityConductiveEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavityHeatMaximumPrinciple
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavityQ2Assembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.RectangularTraceValues
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Introduction
import NumlibSurface.Texts.ElmanSilvesterWathen.PotentialFlow

/-!
# Elman, Silvester and Wathen, *Finite Elements and Fast Iterative Solvers*

The second edition [elman2014finite] develops conforming finite elements and iterative solvers
for incompressible flow. The formalization follows the weak equations, discrete approximations,
and solver analysis from the Poisson equation through the Boussinesq system. The proofs use
Sobolev spaces, mixed variational forms, finite element assembly, and matrix and iterative
method results from the backbone.

## Coverage

The 43 numbered sections and the introduction contain formalized definitions, equations,
algorithms, examples, and error or convergence results. The discrete analysis includes
fitted planar Poisson meshes, geometric cycle estimates for selected Poisson hierarchies,
and rectangular Stokes approximation with velocity and pressure gauges. The contents
table lists the section modules. The index also imports their geometric and algebraic
supporting results. Computed tables, figures, and performance experiments are outside the scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| Introduction | `Introduction`, `PotentialFlow` | Incompressibility, stress, potential |
| §1.1 Reference problems | `Chapter01.Section01` | Poisson problems and exact solutions |
| §1.2 Weak formulation | `Chapter01.Section02` | Green’s identity and traces |
| §1.3 The Galerkin finite element method | `Chapter01.Section03` | Conforming polynomial spaces |
| §1.4 Implementation aspects | `Chapter01.Section04` | Element maps, assembly and quadrature |
| §1.5 Theory of errors | `Chapter01.Section05` | Galerkin error and residual estimators |
| §1.6 Matrix properties | `Chapter01.Section06` | Stiffness and mass matrices |
| §2.1 The conjugate gradient method | `Chapter02.Section01` | CG recurrence and convergence |
| §2.2 Preconditioning | `Chapter02.Section02` | PCG, splittings and incomplete Cholesky |
| §2.3 Singular systems are not a problem | `Chapter02.Section03` | Compatible singular systems |
| §2.4 The Lanczos and minimum residual methods | `Chapter02.Section04` | Lanczos, MINRES |
| §2.5 Multigrid | `Chapter02.Section05` | Galerkin transfers and cycle estimates |
| §3.1 Reference problems | `Chapter03.Section01` | Strong equations and reference flows |
| §3.2 Weak formulation | `Chapter03.Section02` | Weak mixed formulation and gauges |
| §3.3 Approximation using mixed finite elements | `Chapter03.Section03` | Mixed spaces |
| §3.4 Theory of errors | `Chapter03.Section04` | Stability, approximation, residual error |
| §3.5 Matrix properties | `Chapter03.Section05` | Schur complements and pressure mass |
| §4.1 The preconditioned MINRES method | `Chapter04.Section01` | Weighted MINRES and Uzawa |
| §4.2 Preconditioning | `Chapter04.Section02` | Stokes Schur preconditioning |
| §5.1 Reference problems | `Chapter05.Section01` | Tracking objective and targets |
| §5.2 Optimization, discretization | `Chapter05.Section02` | Discrete optimality systems |
| §5.3 Preconditioning | `Chapter05.Section03` | Block preconditioning |
| §6.1 Reference problems | `Chapter06.Section01` | Scaled equations and layers |
| §6.2 Weak formulation and the convection term | `Chapter06.Section02` | Weak forms |
| §6.3 Approximation by finite elements | `Chapter06.Section03` | Streamline diffusion, bubbles |
| §6.4 Theory of errors | `Chapter06.Section04` | Conforming error estimates |
| §6.5 Matrix properties | `Chapter06.Section05` | Stencil spectra and oscillation |
| §7.1 Krylov subspace methods | `Chapter07.Section01` | Krylov recurrences and convergence |
| §7.2 Preconditioning methods and splitting operators | `Chapter07.Section02` | Line relaxation |
| §7.3 Multigrid | `Chapter07.Section03` | Multigrid and regularity |
| §8.1 Reference problems | `Chapter08.Section01` | Steady equations and reference flows |
| §8.2 Weak formulation and linearization | `Chapter08.Section02` | Newton, Picard |
| §8.3 Mixed finite element approximation | `Chapter08.Section03` | Oseen, Newton systems |
| §8.4 Theory of errors | `Chapter08.Section04` | Branch approximation and error |
| §9.1 General strategies for preconditioning | `Chapter09.Section01` | Block factorizations |
| §9.2 Approximations to the Schur complement operator | `Chapter09.Section02` | Schur complements |
| §9.3 Performance and analysis | `Chapter09.Section03` | Pressure gauges and algebraic estimates |
| §9.4 Nonlinear iteration | `Chapter09.Section04` | Nonlinear correction and stopping |
| §10.1 Reference problems | `Chapter10.Section01` | Unsteady equations and reference domains |
| §10.2 Weak formulation and implicit time stepping | `Chapter10.Section02` | Time stepping |
| §10.3 Fast iterative solvers for the linearized systems | `Chapter10.Section03` | Block solvers |
| §11.1 Reference problems | `Chapter11.Section01` | Boussinesq equations and cavity data |
| §11.2 Implicit time stepping | `Chapter11.Section02` | Coupled discrete systems |
| §11.3 Fast iterative solvers for the linearized systems | `Chapter11.Section03` | Block solvers |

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
* **Equation (2.23)** (correction). The symmetric change of coordinates preserves the
  norm, with the same power on both sides. See
  `ElmanSilvesterWathen.Chapter02.poissonCongruence_energy_spectrum`.

**Chapter 1.**

* The mapped shape regularity and quasi-uniformity hypotheses are expressed by explicit scaled
  Jacobian bounds throughout each cell. The free space imposes homogeneous conditions on the entire
  boundary.
* **Example 1.1.3** (reading). The continuous Dirichlet condition uses the analytic trace. The
  source uses its interpolant for the discrete problem. See
  `ElmanSilvesterWathen.Chapter01.example_1_1_3`.
* **Discontinuous source example** (correction). The jump forces the Laplacian to be
  discontinuous. The obstruction follows from continuity of the sum of second derivatives.
* **Classical and weak formulations** (reading). The direct implication uses a trace
  family on the bounded domain. The converse identifies the data of an $H^2$ weak
  solution. A $C^2$ representative and continuous forcing give the pointwise interior
  equation, and the boundary conditions hold almost everywhere for surface measure.
* **Equation (1.28)** (reading). The delta conditions are established on a single reference
  tetrahedron. Global node identification belongs to the mesh construction.
* The separate-degree spaces are spans of products of univariate polynomials. A general element is a
  sum of such products, as described by the monomial lists in the source.
* **Equations (1.38)–(1.45) and (1.48)–(1.51)** (reading). The source Jacobian is the
  transpose of the derivative matrix. The gradient inverse uses the signed determinant and the
  integration formula uses its absolute value.
* **Section 1.4.2** (reading). Nonsingularity on the closed reference cell uses
  strictly convex cyclic vertices. Collinearity of incident edges makes the
  Jacobian singular at the corresponding corner.

The companion module `NodalPoissonAssembly` verifies cell and Neumann trace
support for conforming physical nodal bases on finite affine-sided meshes.
* **Lemma 1.2 and Proposition 1.6** (correction). In the mixed case the constant depends on the
  domain and the essential boundary part. `MixedPoincareCounterexample` proves failure of a uniform
  bound on the smooth unit disk. The enclosing-square bound applies in the full Dirichlet estimate
  for an axis-aligned square.
* **Definition 1.9** (reading). The regularity bound uses the homogeneous boundary problem because
  its right-hand side depends only on the interior source.
* **Theorem 1.10 and Proposition 1.16** (reading). Nodal values use a closure-continuous
  representative of the $H^2$ solution. Bounded Sobolev extension domains supply such a
  representative. For nonzero data the discrete lift matches the exact solution at the designated
  Dirichlet nodes. For homogeneous data on a selected union of boundary edges, those nodal values
  follow from vanishing Sobolev trace.
* **Equations (1.79) and (1.84)** (correction). The tensor interpolant can have nonzero mixed
  derivatives of the indicated total order. The error bound comes from Bramble–Hilbert and
  reproduction of polynomials of the indicated total degree.

**Chapter 2.**

* **Algorithm 2.1** (reading). Exact termination extends the sequence by the terminal state.
* **Equation (2.11)** (reading). A zero initial error gives a relative error of zero by total
  division, and the spectral bound is stated as an infimum.
* **Equations (2.20)–(2.21)** (generalization). A spectral upper bound suffices for the relative
  residual estimate and the mesh-dependent stopping criterion.

The Cayley–Hamilton correction is in `ElmanSilvesterWathen.Chapter02.KrylovCorrection`. The attained
spectral bound and its interval version are in
`ElmanSilvesterWathen.Chapter02.ConjugateGradientMinimax`. The mesh-dependent iteration bounds are
in `ElmanSilvesterWathen.Chapter02.CGIterationBudget`.

Equation (2.7) and Remark 2.3 are in `ElmanSilvesterWathen.Chapter02.PoissonTotalError`.
* Algorithm 2.4 uses the equivalent banded Givens factor of the extended Lanczos matrix. The two
  previous directions determine the next update. These definitions read entries from the backbone
  rotations globally. The companion `Chapter02.MinresLocal` gives the state-cached recurrence. At a
  zero QR pivot the algorithm preserves the achieved residual and reports breakdown. A zero Lanczos
  remainder is processed as the last column, including the case of exact convergence.
* The two-interval Chebyshev estimate is an extension of (2.41). The even and odd bounds have
  exponents $j$ at steps $2j$ and $2j+1$.
* **Paragraph after (2.49)** (correction). With a positive-definite fine operator and an exact
  Galerkin solve, the kernel of the coarse correction is the range of prolongation, as stated in
  `ElmanSilvesterWathen.Chapter02.poissonCoarseCorrection_ker`.
* **Remark 2.6** (reading). A statement of positive definiteness needs a contraction or a suitable
  smoothing hypothesis in addition to equal sweep counts.
* **Theorem 2.10** (implicit hypothesis). Uniformity uses a common upper bound on the Jacobi
  denominator in two dimensions, and an upper bound proportional to $h$ for the scaling in (2.57).
* **Theorem 2.15** (scope). The estimate assumes an explicit common spectral enclosure and
  denominator scaling, and the scaled Galerkin approximation bound.
* **Proposition 2.12** (reading). The optimum is for a common bound across the square grid family,
  as in Problem 2.16 and the footnote to the proposition.
* **Section 2.5.3** (reading). Strength excludes self edges and absent entries. The zero-importance
  branch empties the undecided class after assigning it to the fine class. Direct interpolation
  retains the full row sum printed in the source, including the diagonal. Its existence requires
  fine-row coverage for M-matrices.

**Chapter 3.**

* **Equation (3.20)** (correction). The essential trace fibre is closed for a continuous
  trace. For nonzero trace data it is affine.
* **Equation (3.24)** (correction). The energy has a factor of one half so its first
  variation gives the viscous term of (3.22).
* **Classical-to-weak implication** (reading). A trace family supplies Green's identities on
  the bounded domain. The trace-linked formulation assumes $H^2$ velocity and $H^1$ pressure
  representatives. The separate closure-regular corollary constructs these representatives
  for $C^2$ velocity and $C^1$ pressure on the closure with unique derivatives there.
* **Equation (3.27)** (qualification). On bounded connected Lipschitz domains,
  `Chapter03.StokesLipschitzDivergence` gives the enclosed pressure gauge.
  `Chapter03.StokesMixedLipschitzDivergence` gives the mixed pressure gauge when
  the natural boundary contains a nonempty relatively open patch.
* Equations (3.162) and (3.164) use a specified pressure subspace. Enclosed flow requires a pressure
  gauge that removes the hydrostatic line. Orthogonality to the full algebraic Schur kernel controls
  the nonzero spectrum. Stability for the physical gauge also requires identification of that kernel
  with the hydrostatic line.
* The sum-of-roots constant in (3.185) gives a squared Schur lower bound with factor one half. The
  converse uses the square root of the Schur lower bound, so the two optimal constants satisfy
  inequalities.

The physical nodal stiffness bounds are in `Chapter03.PlanarStokesStiffness`.
`Chapter03.StokesDirichletSchurBounds` proves the assembled Dirichlet bounds in arbitrary dimension
and the mixed-boundary bounds from discrete stability. `Chapter03.StokesPressurePoisson` identifies
the velocity mass and conforming pressure Laplacian, relates them to the consistent pressure-Poisson
operator, and proves the upper bound using the vanishing normal velocity trace.
* **Remark 3.31** of [elman2014finite]. The assembled divergence transpose on the step is injective
  for at least two cells across the inlet. Neighboring interior rows transfer both local parity
  classes to the free outlet. The pressure Schur complement is positive definite at each such
  resolution.
* **Remark 3.10** of [elman2014finite]. The full pressure and the scalar curl are harmonic
  distributions, and both velocity components are biharmonic distributions in the actual step
  interior. The passage to classical representatives and the corner expansion are separate
  regularity questions.
* **Remark 3.10** of [elman2014finite]. These results concern open subdomains compactly contained in
  the fluid interior. Corner expansion and nonvanishing of its leading coefficient are separate.

**Chapter 4.**

* Equation (4.9) (correction). The lower bound is on a pressure gauge in enclosed flow.
* Equation (4.28) uses the physical cell-area weights on fitted Q₁–P₀ grids. The unit stabilization
  bound follows for equal areas within each four-cell patch.
* Equation (4.17) (reading). The displayed condition $C=0$ specifies unstabilized approximation.
* Section 4.2.1, ideal Schur preconditioning (reading). Three iterations are an upper bound.
* In (4.25), the common factor is area divided by twelve. The corresponding off-diagonal barycentric
  integral is area divided by twelve and the diagonal one is area divided by six.
* The assembled comparison uses local quadratic forms, including zero local coefficient vectors. The
  Rayleigh quotient in (4.24) is for nonzero global coefficient vectors.
* **Equation (4.53)** (correction). The reflection center of the quadratic and the composed
  polynomial is $(c-b)/2$.

**Chapter 5.**

* **Equation (5.11)** (correction). The Schur block acts on the multiplier and
  is obtained by eliminating the state and control variables.
* In Theorem 5.1 the Euclidean contraction holds for every initial error.
* A one-step Chebyshev mass solve multiplies the inverse diagonal by the reciprocal interval
  midpoint. Both blocks recover the inverse diagonal exactly when both midpoints are normalized to
  one.
* Three ideal MINRES steps are an upper bound. The eigenvalue factors with exponent zero disappear
  in the corresponding degenerate dimensions.

**Chapter 6.**

* **Example 6.1.1** (typo). The exponent in (6.7) is $(y-1)/\epsilon$. It is negative inside the
  square, as required for decay away from the top.
* **Examples 6.1.3 and 6.1.4** (reading). Discontinuous boundary values are specified on the open
  faces as pointwise benchmark data.
* **Definitions 6.1 and 6.2 and continuity of the load** (generalization). The
  bounds are stated on real normed spaces.
* **Weak solvability** (generalization). The bounded Dirichlet trace has an admissible
  lift, and coercivity is posed in the full Sobolev norm on its kernel.
* **Equation (6.14)** (reading). The wind is continuous up to the boundary and
  its interior derivative extends continuously there. The full-boundary formula
  retains the divergence term. The outflow contribution is nonnegative, and
  may vanish even when the normal wind is positive on part of the boundary.
* **Equation (6.17)** (reading). For the full $H^1$ norm the coercivity constant
  is $\epsilon/C^2$, where $C$ is the mixed Poincaré–Friedrichs constant of
  Proposition 1.6 for the domain and the essential boundary part.
* **Equations (6.38)–(6.41)** (reading). The Neumann data are kept in the Galerkin load with the
  factor $\epsilon$ from (6.11). Only the extra streamline test is broken.
* **Equations (6.29)–(6.35)** (reading). The scalar weight derivation uses both cellwise constant
  source and wind for affine shapes. A rectangular $Q_1$ directional derivative can vary even with
  constant wind, as shown by the counterexample to Remark 6.10.
* **Equation (6.44)** (reading). For a nonzero frozen wind on an axis-aligned rectangle, the
  streamline length in the footnote is the longest parallel chord. The smart parameter has the
  additional cap $h^2/(16\epsilon)$ and is strictly below the exact interval bubble weight for
  positive wind and viscosity.
* **Problem 6.1** (correction). The derivative diverges at the outflow $x=L$. The printed point
  $x=1$ is the outflow only on the unit interval. When $L>1$ the derivative there converges to
  $1/w$.
* **Equations (6.22)–(6.23)** (correction). In the mixed problem the length in the continuity
  constant is the actual Poincaré–Friedrichs constant for the chosen essential boundary, as in the
  correction to Lemma 1.2.
* **Equation (6.48)** (reading). The proof uses $h\|w\|_\infty/\epsilon$, twice the mesh Péclet
  convention of (6.24).
* **Equations (6.61)–(6.62)** (correction). With the exterior normal and the minus sign in (6.62),
  the Neumann residual is the computed normal derivative minus the datum.
* **Remark 6.10** (correction). Constant source and wind can give a nonconstant residual on
  rectangular $Q_1$ cells.
* **Theorem 6.9** (correction). Zero wind suppresses the printed oscillation term even for a nonzero
  exact error with zero local estimators. The corrected weight is $h_T/\epsilon$ under the stated
  residual test stability bounds.
* The load in (6.67) carries the factor $\epsilon$ on the Neumann term, as in (6.15). The stabilized
  load also includes the cell source term from (6.41).
* In the quotient after (6.70) the flux contribution carries the factor $1/2$.
* In (6.73)–(6.75) the lower block has eigenvalues $\theta_i$ and the upper block has eigenvalues
  $\sigma_i$.
* In Lemma 6.15 a high mode at small Péclet number can have two negative roots. The larger root can
  be negative. The alternating component is governed by the dominant negative root. Theorem 6.16
  uses top data in the first sine mode to give the existence assertion.
* The endpoint limits after (6.87) are for $\delta_i^c/h$ as $k$ grows at fixed $P_h$. The stated
  high-Péclet limit of $1/2$ also uses this normalization. On the unit square $h=1/k$, with
  $\epsilon=h/(2P_h)$ along a refinement sequence at fixed $P_h$.
* **Equation (6.58)** (correction). The planar Laplacian has an $L^2$ bound by twice the weak
  Hessian seminorm. The unit constant fails for $u=x^2+y^2$.
* **Remark 6.8** (reading). In the convention $P_h=h/(2\epsilon)$, the crosswind scaling from the
  energy estimate is $\sqrt{2P_h}h$ times the Hessian factor and the energy constant.

**Chapter 7.**

* **Algorithm 7.1** (reading). The least-squares solve is specified by choice, and the residual
  test uses the Givens recurrence. The initial exact solution and zero Arnoldi remainder stop.
* **Theorem 7.1** (reading). The minimax uses an infimum over complex polynomials.
* **Theorem 7.2** (reading). The finite-degree expression bounds the minimax root, and its
  limiting value bounds the asymptotic factor. For arbitrary complex foci the denominator
  uses the modulus at the exterior Joukowski preimage.
* **Equation (7.10)** (typo). The transpose acts on the current left vector.
* **Equation (7.12)** (correction). The residual is the negative of the trailing projected
  term, with the coefficient determined by the chosen basis scaling.
* **Equations (7.33)–(7.34)** (correction). The weak multiplication defect is bounded
  in absolute value by the stated expression. In particular, the defect vanishes when
  either discrete function is zero.
* The vertical Galerkin spectrum and Theorem 7.4 are in `VerticalQ1Jacobi` and
  `VerticalJacobiBounds`. The block Gauss–Seidel identity (7.19) is in `BlockLineGaussSeidel`.

**Chapter 8.**

* The body-force functional in (8.52) is a volume integral, as in (8.10).
* The small-data uniqueness argument uses a strict margin, a load bound on the specified continuity
  kernel, and convection cancellation there.
* The small-data estimates are at a fixed viscosity.
* The localized residual uses half the sum of the two outward tractions on each interior edge
  incidence. The printed natural-boundary sign in (8.62) would need reversing to use the subtraction
  convention of (8.63) with zero datum. The enclosed case has only essential exterior edges.

**Chapter 9.**

* In (9.34) the normal is outward, so the surface pairing in the stiffness Green identity has a plus
  sign.
* For a wind with nonzero divergence, the conservative operator in (9.36) includes
  $(\nabla\cdot w)p$. In the advective weak representation of the Robin operator this volume term is
  retained and the normal-wind pairing is subtracted.
* **Section 9.1 after (9.6)** (correction). The three listed eigenvalues are possible values and
  three steps is an upper bound for exact diagonal GMRES.
* **Theorem 9.1** (generalization). The enclosing pressure rectangle can have zero imaginary
  half-width.
* **Equation (9.8)** (generalization). The velocity identity also holds with stabilization.
* **Problem 9.2** (correction). The exact triangular GMRES step count depends on the initial
  residual.
* **Problem 9.1** (reading). The root pair for each pressure mode is distinct. Different pressure
  modes may share eigenvalues.
* **Equation (9.13)** (reading). Both terms use divergence, so the commutator maps velocity fields
  to scalar pressure fields.
* **Equations (9.16) and (9.19)** (reading). The exact identity with vanishing discrete commutator
  applies to the unstabilized Schur block. The preconditioner for stabilized systems is defined by
  the same pressure model.

The four-cell pressure-potential matrices in (9.52)–(9.53) share the Chapter 3 modes. Their gauged
generalized eigenvalues are the three nonconstant ratios in Table 9.1, and both operators are
invertible on mean-zero pressures.

For the equal-order rectangular method the first and second projection stabilizers use the cell
weights $|T|^{-1}$ and $\nu |T|^{-2}$, respectively, in their assembled bilinear forms.
* **Equation (9.73)** (reading). The guaranteed local order under residual-power forcing is the
  minimum of two and one plus the forcing exponent.
* **Equation (9.75)** (correction). Evaluating the nonlinear residual uses the Picard block at the
  current velocity. The additional Newton block would subtract the derivative of the wind applied to
  that velocity.

**Chapter 11.**

* (11.17) uses all $L^2$ pressures at continuum level, as specified in the text.
* In (11.27), the temperature coordinate is the increment of (11.19). The zero continuity load holds
  for an old discretely solenoidal velocity and zero velocity lift.
* The scalar coefficients in (11.27) represent the scaled temperature increment of (11.19). The
  known affine temperature lift contributes to both loads.
* The zero continuity load in (11.27) uses a discretely divergence-free old velocity and zero
  velocity lift. The general continuity load is retained.
* Quadratic positivity of the Oseen blocks does not require symmetry.
* The no-slip trace puts the constant pressure in the kernel. The claim that this is the entire
  kernel also uses discrete inf–sup on the mean-zero space.

## Not formalized

**Chapter 1.**

* **Section 1.3, spatial mesh realizations.** General fitted brick and tetrahedral
  trace and assembly results require a theory of three-dimensional mesh interfaces.

* **Theorem 1.24 and Remark 1.28, general estimator bounds.** Reliability and efficiency
  beyond the formalized mesh classes require shape-uniform patch interpolation and trace liftings.

**Chapter 2.**

* **Theorems 2.14–2.15, general geometric multigrid.** The mesh-independent rates on
  general quasi-uniform hierarchies require physical transfer bounds and approximation estimates.
* **Remark 2.17, higher-order geometric multigrid.** The comparison with low-order cycles
  requires stable transfers between polynomial degrees.

**Chapter 3.**

* **Examples 3.1.2–3.1.4, corner and discrete refinements.** Corner expansions and
  symmetry on physical meshes require compatible traces and elliptic corner regularity.

* **Sections 3.3.3–3.3.4, uniform stability for the remaining mixed pairs.** This requires
  shape-uniform divergence liftings and pressure-kernel control on general triangular,
  tetrahedral and brick meshes.

* **Lemma 3.7 and Equations (3.119)–(3.129), general fitted macroelements.** Extending the
  rectangular local tests to general fitted bilinear meshes requires uniform pressure tests
  and conservative transfers between patches.
* **Remark 3.10, the step singularity.** The claimed rate needs a corner expansion for
  the prescribed Stokes solution and a nonzero leading singular coefficient.
* **Lemma 3.15, general mixed outlets.** The corresponding full-pressure estimate requires
  a uniform discrete flux lifting on the natural boundary.
* **Theorem 3.18, Equation (3.147) with general natural traction.** Midpoint testing can miss
  an odd affine traction component, so the estimate requires an oscillation term or a
  restriction on the traction.
* **Remark 3.20, an equilibrated upper bound.** A guaranteed bound needs compatible
  stresses and traction equilibrations on the mesh.

* **Remark 3.31, spectral rates for fitted outlets.** The mesh-dependent pressure
  eigenvalue estimates require physical divergence-kernel and pressure-chain bounds.
* **Section 3.5, polynomial-degree-uniform stability.** The high-order mixed pairs require
  divergence lifts with bounds independent of degree.

**Chapter 4.**

* **Section 4.2, general physical Schur bounds.** Uniform condition estimates and exact
  pressure gauges for further mixed pairs require discrete inf–sup bounds and flux assembly.

**Chapter 5.**

* **Section 5.3, geometric multigrid for the shifted blocks.** Uniform convergence on
  physical hierarchies requires compatible transfers and smoothing estimates.

**Chapter 6.**

* **Example 6.1, additional boundary-layer estimates.** Uniform estimates at the
  inflow corners require trace liftings and regularity for discontinuous or mixed boundary data.

* **Section 6.4, estimator efficiency on further fitted meshes.** The local bounds require
  trace liftings and patch interpolation estimates uniform in mesh shape.

**Chapter 7.**

* **Sections 7.3.1–7.3.4, physical mesh-uniform cycles.** The general convergence claims
  require nonsymmetric smoothing and approximation estimates and mixed-outflow regularity.

**Chapter 8.**

* **Section 8.2, arbitrary-wind Oseen initialization and additional step-flow results.**
  These require control of the solenoidal Oseen kernel and regularity at reentrant corners.

* **Proposition 8.1, general physical stabilization.** Mesh-uniform pressure control with
  general wind and outlet data needs additional inf–sup and velocity stability estimates.

* **Remark 8.3, physical symmetry-breaking branches.** These require a symmetric branch
  with verified transversality and mesh-uniform augmented stability.
* **Remark 8.7, layer and corner rates for the step flow.** These require a physical
  finite-channel Blasius limit and a singular expansion for the Navier–Stokes solution.
* **Equations (8.62)–(8.63), residual localization on additional meshes.** The facet estimates
  need physical trace and lifting bounds for fitted polyhedral partitions.

**Chapter 9.**

* **Remark 9.6, physical PCD auxiliary operators.** Identifying the auxiliary operators
  requires boundary regularity and discrete inf–sup estimates for the chosen pressure gauges.
* **Sections 9.2.2–9.2.4, physical PCD and LSC convergence.** Uniform estimates for general
  outflow, winds and wall weights require discrete pressure transport and flux control.

* **Theorem 9.9, physical mesh-uniform PCD estimates.** The spectral annulus requires
  uniform transport estimates for the auxiliary pressure operators on the chosen meshes.

* **Section 9.4, Vanka and augmented-Lagrangian multigrid.** The mesh-uniform rates
  require mixed transfers, stable coarse solves and uniform smoothing.
* **Equations (9.81)–(9.83), full fractional-step error.** A first-order time error for
  physical data needs pressure boundary compatibility and mesh-uniform projection estimates.

**Chapter 10.**

* **Section 10.1, Sobolev regularity of the unsteady reference problems.** The prescribed
  problems require boundary regularity at reentrant corners and the obstacle surface.

* **Section 10.2.1, long-time behavior with the inflow ramp.** This needs an existence
  theory with inhomogeneous data, weak outlet flux and pressure reconstruction.

* **Section 10.3, mesh-uniform unsteady preconditioners.** The comparison on fitted outlet
  domains requires pressure transport and mixed regularity estimates uniform in the time step.

**Chapter 11.**

* **Example 11.1, coupled ramped trajectories.** Constructing the physical transient
  solution and its pressure requires mixed heat evolution and nonlinear stability estimates.

* **Section 11.2, physical cavity time stepping.** Uniform stability requires estimates
  for the coupled temperature and velocity lifts and their boundary traces.

* **Section 11.3, geometry-dependent PCD and LSC convergence.** Uniform rates for the
  physical cavity require auxiliary wall-weight, transport, and inexact block-solve estimates.
-/
