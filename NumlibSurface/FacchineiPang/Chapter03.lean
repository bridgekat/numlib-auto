/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter03.Section01
import NumlibSurface.FacchineiPang.Chapter03.Section01.Operations
import NumlibSurface.FacchineiPang.Chapter03.Section02.ConstraintQualification
import NumlibSurface.FacchineiPang.Chapter03.Section02.FeasibleRankCounterexample
import NumlibSurface.FacchineiPang.Chapter03.Section02.Hoffman
import NumlibSurface.FacchineiPang.Chapter03.Section02.HoffmanPerturbation
import NumlibSurface.FacchineiPang.Chapter03.Section02.MultiplierLimits
import NumlibSurface.FacchineiPang.Chapter03.Section02.MultiplierStability
import NumlibSurface.FacchineiPang.Chapter03.Section03
import NumlibSurface.FacchineiPang.Chapter03.Section03.BasicMatrix
import NumlibSurface.FacchineiPang.Chapter03.Section03.KKTIsolation
import NumlibSurface.FacchineiPang.Chapter03.Section03.PolyhedralIsolation
import NumlibSurface.FacchineiPang.Chapter03.Section03.VerticalIsolation
import NumlibSurface.FacchineiPang.Chapter03.Section04
import NumlibSurface.FacchineiPang.Chapter03.Section05.Coercivity
import NumlibSurface.FacchineiPang.Chapter03.Section05.ConeExistence
import NumlibSurface.FacchineiPang.Chapter03.Section05.ConeIndex
import NumlibSurface.FacchineiPang.Chapter03.Section05.Derivative
import NumlibSurface.FacchineiPang.Chapter03.Section05.PFunctions
import NumlibSurface.FacchineiPang.Chapter03.Section05.Regularization
import NumlibSurface.FacchineiPang.Chapter03.Section05.Semicopositive
import NumlibSurface.FacchineiPang.Chapter03.Section05.StrictFeasibility
import NumlibSurface.FacchineiPang.Chapter03.Section05.StrictFeasibilityNecessity
import NumlibSurface.FacchineiPang.Chapter03.Section06.Connectedness
import NumlibSurface.FacchineiPang.Chapter03.Section06.LinearConverse
import NumlibSurface.FacchineiPang.Chapter03.Section06.LinearExamples
import NumlibSurface.FacchineiPang.Chapter03.Section06.NaturalMap
import NumlibSurface.FacchineiPang.Chapter03.Section06.WeakUnivalence
import NumlibSurface.FacchineiPang.Chapter03.Section06.WeakUnivalenceLine
import NumlibSurface.FacchineiPang.Chapter03.Section07.Semicopositive

/-!
# Solution analysis II

Chapter 3 of [facchinei2003finite] uses directional differentiability and
constraint qualifications to study local properties of variational inequalities.
-/
