/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter04.Section01.NormalCellGeometry
import NumlibSurface.FacchineiPang.Chapter04.Section01.NormalManifold
import NumlibSurface.FacchineiPang.Chapter04.Section01.NormalPieces
import NumlibSurface.FacchineiPang.Chapter04.Section01.PiecewiseAffine
import NumlibSurface.FacchineiPang.Chapter04.Section01.Projection
import NumlibSurface.FacchineiPang.Chapter04.Section02.CoherentDegree
import NumlibSurface.FacchineiPang.Chapter04.Section02.FacetOrientation
import NumlibSurface.FacchineiPang.Chapter04.Section02.MixedMinimumOrientation
import NumlibSurface.FacchineiPang.Chapter04.Section02.OpenMap
import NumlibSurface.FacchineiPang.Chapter04.Section02.Orientation
import NumlibSurface.FacchineiPang.Chapter04.Section02.PiecewiseAffine
import NumlibSurface.FacchineiPang.Chapter04.Section02.ProjectionCounterexample
import NumlibSurface.FacchineiPang.Chapter04.Section02.ProjectionMaps
import NumlibSurface.FacchineiPang.Chapter04.Section02.ProjectionOrientation
import NumlibSurface.FacchineiPang.Chapter04.Section02.SubdivisionOrientation
import NumlibSurface.FacchineiPang.Chapter04.Section03.Counterexamples
import NumlibSurface.FacchineiPang.Chapter04.Section03.NaturalCounterexample
import NumlibSurface.FacchineiPang.Chapter04.Section03.Orientation
import NumlibSurface.FacchineiPang.Chapter04.Section03.UniqueSolvability
import NumlibSurface.FacchineiPang.Chapter04.Section03.WeightedProjection
import NumlibSurface.FacchineiPang.Chapter04.Section04.Consistency
import NumlibSurface.FacchineiPang.Chapter04.Section05.PiecewiseSmooth
import NumlibSurface.FacchineiPang.Chapter04.Section06.Homeomorphism
import NumlibSurface.FacchineiPang.Chapter04.Section06.PiecewiseSmooth
import NumlibSurface.FacchineiPang.Chapter04.Section07
import NumlibSurface.FacchineiPang.Chapter04.Section07.Example
import NumlibSurface.FacchineiPang.Chapter04.Section07.LocalContinuity

/-!
# Chapter 4. The Euclidean projector and piecewise functions

The projector onto a polyhedron is locally given by the projector onto the critical cone
and has a global piecewise-affine representation. Piecewise affine maps admit finite
polyhedral subdivisions. Coherent orientation gives coercivity and finite fibers.
-/
