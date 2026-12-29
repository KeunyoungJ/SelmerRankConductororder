import SelmerRank.QuarticLocalSections
import SelmerRank.QuarticLocalUFamily
import SelmerRank.QuarticLocalChartMeasureFormula

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Matrix Matrix.ProjGenLinGroup MulOpposite Set
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.QuarticLocalSection
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}
variable {f : BinaryQuartic (LocalField v)} (S : QuarticLocalSection v f)

def base : Set (Fin 2→LocalField v) := S.family.parameters '' S.domain

theorem base_open : IsOpen S.base := by
  unfold base
  rw [←S.param_eq]
  exact S.param.isOpen_image_of_subset_source S.domain_open S.domain_subset

theorem base_compact : IsCompact S.base := by
  unfold base
  rw [←S.param_eq]
  exact S.domain_compact.image_of_continuousOn (S.param.continuousOn.mono S.domain_subset)

theorem parameters_injOn : InjOn S.family.parameters S.domain := by
  rw [←S.param_eq]
  exact S.param.injOn.mono S.domain_subset

theorem center_base : quarticNormalizedInvariantPair f∈S.base := by
  refine ⟨S.s₀,S.center_mem,?_⟩
  rw [←quarticSectionModel_invariants S.family S.G S.det_ne_zero,S.center_eq]

def arrivalMatrix (q : LocalQuarticAdmissible v f) : Matrix (Fin 2) (Fin 2) (LocalField v) :=
  S.G * (quarticProjectiveRepresentative q.out.val.unop).val

theorem arrivalMatrix_det (q : LocalQuarticAdmissible v f) :
    (S.arrivalMatrix q).det≠0 := by
  rw [arrivalMatrix,Matrix.det_mul]
  exact mul_ne_zero S.det_ne_zero (quarticProjectiveRepresentative _).det_ne_zero

theorem arrivalMatrix_model (q : LocalQuarticAdmissible v f) (s : Fin 2→LocalField v) :
    quarticSectionModel S.family (S.arrivalMatrix q) s =
      q.out.val • quarticSectionModel S.family S.G s := by
  let g := quarticProjectiveRepresentative q.out.val.unop
  have he : op (ProjGenLinGroup.mk g)=q.out.val :=
    unop_injective (quarticProjectiveRepresentative_spec _)
  rw [←he,quarticProjective_smul_mk,quarticSectionModel,quarticSectionModel,arrivalMatrix,
    BinaryQuartic.transform_mul]

theorem chartPiece (q : LocalQuarticAdmissible v f)
    (b : Bool)
    (a : quarticLocalChartResidues v (quarticLocalUChartDepth v) (quarticChartResidueSet v b))
    (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d) :
    QuarticLocalChartPiece v S.family (S.arrivalMatrix q) (quarticChartSwap v b)
      (quarticLocalUFieldBall v (quarticLocalUChartDepth v) a.val) S.domain d := by
  let n := quarticLocalUChartDepth v
  have hn : 1≤n := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hDo,hDc⟩ := quarticLocalUFieldBall_open_compact v n a.val
  refine ⟨S.arrivalMatrix_det q,localGL2_det_ne_zero v (quarticChartSwap_integral v b),
    hDo,hDc,S.domain_open,S.domain_compact,?_,hd,hjac,S.parameters_injOn,?_⟩
  · intro x hx
    let y : QuarticChartAxis→LocalField v := Sum.elim x S.s₀
    have he : localValuation v (x 0-x 1*x 2)=1 :=
      (quarticLocalUFieldBall_den v n hn b a y hx).1
    exact Valued.toNormedField.norm_eq_one_iff.mpr he
  · have hnonsing : ∀ s∈S.domain,(S.family.model (QuarticChartFamily.center s)).nonsingular := by
      intro s hs
      exact ((S.family.model (QuarticChartFamily.center s)).normalized_transform S.G S.det_ne_zero).2.2.mp
        (S.nonsingular s hs)
    exact quarticLocalUFamily_injOn v n le_rfl b a S.family (S.arrivalMatrix q)
      (S.arrivalMatrix_det q) S.domain S.parameters_injOn hnonsing

end SelmerRank.QuarticLocalSection
