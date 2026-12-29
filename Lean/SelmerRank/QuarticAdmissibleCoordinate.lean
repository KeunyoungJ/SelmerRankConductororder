import SelmerRank.QuarticAdelicLocalFactors
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticAdelicAdmissible (f : BinaryQuartic K) :=
  AdmissibleCoset (quarticAdelicU (K:=K)) f quarticAdelicModel quarticAdelicIntegral

local instance admissibleProductCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

def quarticAdelicAdmissibleCoordinate (f : BinaryQuartic K) (v : FinitePrime K) :
    QuarticAdelicAdmissible f → LocalQuarticAdmissible v (quarticAdelicModel f v) :=
  Quotient.map (fun l=>⟨l.val v,l.property v⟩) (by
    intro l l' he
    change QuotientGroup.rightRel quarticAdelicU l.val l'.val at he
    change QuotientGroup.rightRel (localQuarticU v) (l.val v) (l'.val v)
    rw [QuotientGroup.rightRel_apply] at he ⊢
    exact he v)

theorem quarticAdelicAdmissibleCoordinate_injective (f : BinaryQuartic K) :
    Function.Injective (fun q : QuarticAdelicAdmissible f=>fun v=>quarticAdelicAdmissibleCoordinate f v q) := by
  intro q q' he
  induction q using Quotient.inductionOn with
  | _ l =>
    induction q' using Quotient.inductionOn with
    | _ l' =>
      apply Quotient.sound
      change QuotientGroup.rightRel quarticAdelicU l.val l'.val
      rw [QuotientGroup.rightRel_apply]
      intro v
      have h := congrFun he v
      unfold quarticAdelicAdmissibleCoordinate at h
      simp only [Quotient.map_mk] at h
      have hr := Quotient.exact h
      change QuotientGroup.rightRel (localQuarticU v) (l.val v) (l'.val v) at hr
      rw [QuotientGroup.rightRel_apply] at hr
      exact hr

end SelmerRank
