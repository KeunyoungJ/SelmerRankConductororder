import SelmerRank.QuarticFiniteAdeles
import SelmerRank.LocalMatrixGL
import SelmerRank.LocalCompactness
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank

/-- The topology of PGL is the quotient topology of the actual GL group. -/
instance projectiveGLTopology {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] : TopologicalSpace (PGL(n,R)) :=
  inferInstanceAs (TopologicalSpace (GL n R ⧸ Subgroup.center (GL n R)))

instance projectiveGLTopologicalGroup {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : IsTopologicalGroup (PGL(n,R)) :=
  inferInstanceAs (IsTopologicalGroup (GL n R ⧸ Subgroup.center (GL n R)))

theorem projectiveGL_mk_continuous {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] : Continuous (ProjGenLinGroup.mk : GL n R→PGL(n,R)) :=
  QuotientGroup.continuous_mk

theorem projectiveGL_mk_isOpenMap {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : IsOpenMap (ProjGenLinGroup.mk : GL n R→PGL(n,R)) :=
  QuotientGroup.isOpenMap_coe

end SelmerRank
