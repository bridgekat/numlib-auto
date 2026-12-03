/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter09.Section01.Algorithm
import NumlibSurface.FacchineiPang.Chapter09.Section01.Continuity
import NumlibSurface.FacchineiPang.Chapter09.Section01.Differential
import NumlibSurface.FacchineiPang.Chapter09.Section01.MatrixClasses
import NumlibSurface.FacchineiPang.Chapter09.Section01.Merit
import NumlibSurface.FacchineiPang.Chapter09.Section01.RayJacobian
import NumlibSurface.FacchineiPang.Chapter09.Section01.Regularity
import NumlibSurface.FacchineiPang.Chapter09.Section01.SignedExample
import NumlibSurface.FacchineiPang.Chapter09.Section03.BlockModels
import NumlibSurface.FacchineiPang.Chapter09.Section03.ChenChenKanzow
import NumlibSurface.FacchineiPang.Chapter09.Section03.Coercivity
import NumlibSurface.FacchineiPang.Chapter09.Section03.Counterexample
import NumlibSurface.FacchineiPang.Chapter09.Section03.Endpoint
import NumlibSurface.FacchineiPang.Chapter09.Section03.Families
import NumlibSurface.FacchineiPang.Chapter09.Section03.KanzowKleinmichel
import NumlibSurface.FacchineiPang.Chapter09.Section03.LuoTseng
import NumlibSurface.FacchineiPang.Chapter09.Section03.Merit
import NumlibSurface.FacchineiPang.Chapter09.Section03.Models
import NumlibSurface.FacchineiPang.Chapter09.Section04.BlockModels
import NumlibSurface.FacchineiPang.Chapter09.Section04.Counterexample
import NumlibSurface.FacchineiPang.Chapter09.Section04.Mixed
import NumlibSurface.FacchineiPang.Chapter09.Section04.QiMerit
import NumlibSurface.FacchineiPang.Chapter09.Section04.QiModels
import NumlibSurface.FacchineiPang.Chapter09.Section04.QiRegularity
import NumlibSurface.FacchineiPang.Chapter09.Section04.Regularity
import NumlibSurface.FacchineiPang.Chapter09.Section04.Stationarity
import NumlibSurface.FacchineiPang.Chapter09.Section05.CompositeMerit
import NumlibSurface.FacchineiPang.Chapter09.Section05.DirectionCorrection
import NumlibSurface.FacchineiPang.Chapter09.Section05.DirectionFeasibility
import NumlibSurface.FacchineiPang.Chapter09.Section05.HomogeneousPenalty
import NumlibSurface.FacchineiPang.Chapter09.Section05.Kink
import NumlibSurface.FacchineiPang.Chapter09.Section05.LineSearchCorrection
import NumlibSurface.FacchineiPang.Chapter09.Section05.Mangasarian
import NumlibSurface.FacchineiPang.Chapter09.Section05.MangasarianJacobian
import NumlibSurface.FacchineiPang.Chapter09.Section05.Merit
import NumlibSurface.FacchineiPang.Chapter09.Section05.MinimumStationarity
import NumlibSurface.FacchineiPang.Chapter09.Section05.MonotoneClarke
import NumlibSurface.FacchineiPang.Chapter09.Section05.OrthantMerit
import NumlibSurface.FacchineiPang.Chapter09.Section05.OrthantSublevels
import NumlibSurface.FacchineiPang.Chapter09.Section05.RawDirectionStationarity
import NumlibSurface.FacchineiPang.Chapter09.Section05.RowSignCorrection
import NumlibSurface.FacchineiPang.Chapter09.Section05.Semicopositive
import NumlibSurface.FacchineiPang.Chapter09.Section05.SequentialExample
import NumlibSurface.FacchineiPang.Chapter09.Section05.SmallSublevels
import NumlibSurface.FacchineiPang.Chapter09.Section05.SuperlinearProduct

/-!
# Chapter 9. Merit methods for complementarity problems

Fischer–Burmeister merit functions, their derivatives and regularity, and
matrix conditions for stationary points to be complementarity solutions.
The hybrid Newton line search converges to stationary points under the stated local conditions.
-/
