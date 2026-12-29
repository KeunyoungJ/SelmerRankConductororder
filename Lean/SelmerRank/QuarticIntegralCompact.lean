import SelmerRank.QuarticIntegralTopologicalMap

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticU_isCompact : IsCompact (localQuarticU v : Set (LocalQuarticPGL v)) := by
  rw [←localQuarticIntegralMap_range]
  have hm : Continuous (GeneralLinearGroup.map (n:=Fin 2) (LocalIntegers v).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  have hc : Continuous (localQuarticIntegralMap v) :=
    (MulOpposite.opHomeomorph.continuous).comp (projectiveGL_mk_continuous.comp hm)
  let : CompactSpace (Matrix (Fin 2) (Fin 2) (LocalIntegers v)) := by
    change CompactSpace (Fin 2→Fin 2→LocalIntegers v)
    infer_instance
  let : CompactSpace (GL (Fin 2) (LocalIntegers v)) := by
    change CompactSpace (Matrix (Fin 2) (Fin 2) (LocalIntegers v))ˣ
    infer_instance
  exact isCompact_range hc


end SelmerRank
