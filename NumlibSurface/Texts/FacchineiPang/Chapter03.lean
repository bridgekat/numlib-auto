/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section01
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section01.Operations
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.AmbientCRCQMultipliers
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.BoundedCRCQMultipliers
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.ConstantRankLimits
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.ConstraintQualification
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.FeasibleRankCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.Hoffman
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.HoffmanPerturbation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.MultiplierStability
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.BasicMatrix
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.KKTIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.KKTSecondOrderIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.NLPIsolatedMinimum
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.PolyhedralIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.VerticalIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section04
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Coercivity
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.ConeExistence
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.ConeIndex
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Derivative
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.PFunctions
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Regularization
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Semicopositive
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.StrictFeasibility
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.StrictFeasibilityNecessity
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.Connectedness
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.LinearConverse
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.LinearExamples
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.NaturalMap
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.WeakUnivalence
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.WeakUnivalenceLine
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.WeakUnivalenceProduct
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section07.Semicopositive

/-!
# Solution analysis II

Chapter 3 of [facchinei2003finite] uses directional differentiability and
constraint qualifications to study local properties of variational inequalities.
-/
