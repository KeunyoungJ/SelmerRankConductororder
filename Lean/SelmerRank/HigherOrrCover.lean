import SelmerRank.HigherOrrProduct
import SelmerRank.HigherArchApprox

/-! The two actual arithmetic covers, for every finite adelic
twist. The five-dimensional first block uses the last four indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups Pointwise
namespace SelmerRank.HigherSiegel
open HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K]

theorem orr_cover_four (O : OrrBlock K 1 4) (P : OrrBlock K 3 4)
    (q : QuadricWeilBeta.Class K) : Nonempty (CoverFour q) := by
  obtain ⟨B,D,hP,h⟩ := orr_product (m:=1) (n:=3) (k:=1) (a:= -2) (b:=1) (by decide)
    O P (by decide) (by decide) firstFour secondFour fourTorus
    (fun x y => ⟨Fin.cons (x 0) y,funext (fun i => by fin_cases i; rfl),funext fun _ => rfl⟩)
    (fun _ _ => rfl) norm_four_pair (QuadricWeilAdeles.δGroup K) (QuadricWeilAdeles.quotientU K)
    (fun _ _ => rfl) orr_rational_four
  obtain ⟨E,hE⟩ := higher_beta_cover B _ _ (QuadricWeilAdeles.quotientU_compact K)
    (QuadricWeilAdeles.quotientU_open K) D h (QuadricWeilBeta.beta q)
  refine ⟨⟨E,B,fun x => ?_,fun i => i.val,hE⟩⟩
  rw [hP]
  exact orr_unipotent _ (fourDual K) rootsFour (fun _ => rfl) x

theorem orr_cover_five (O : OrrBlock K 4 5) (q : PfaffianWeilBeta.Class K) :
    Nonempty (CoverFive q) := by
  obtain ⟨B,D,hP,h⟩ := orr_product (m:=4) (n:=4) (k:=2) (a:=1) (b:= -2) (by decide)
    O O (by decide) (by decide) firstFive secondFive fiveTorus
    (fun x y => ⟨Fin.append y x,funext (fun i => by fin_cases i <;> rfl),funext (fun i => by simp [secondFive])⟩)
    (fun _ _ => rfl) norm_five_pair (PfaffianWeilAdeles.δGroup K) (PfaffianWeilAdeles.quotientU K)
    (fun _ _ => rfl) orr_rational_five
  obtain ⟨E,hE⟩ := higher_beta_cover B _ _ (PfaffianWeilAdeles.quotientU_compact K)
    (PfaffianWeilAdeles.quotientU_open K) D h (PfaffianWeilBeta.beta q)
  refine ⟨⟨E,B,fun x => ?_,fun i => i.val,hE⟩⟩
  rw [hP]
  exact orr_unipotent _ (fiveDual K) rootsFive (fun _ => rfl) x

theorem orr_covers (h₂ : OrrSingle K 1 4) (h₄ : OrrSingle K 3 4) (h₅ : OrrSingle K 4 5) :
    Nonempty (∀ q : QuadricWeilBeta.Class K, CoverFour q) ∧
      Nonempty (∀ q : PfaffianWeilBeta.Class K, CoverFive q) := by
  obtain ⟨O⟩ := h₂
  obtain ⟨P⟩ := h₄
  obtain ⟨Q⟩ := h₅
  exact ⟨⟨fun q => (orr_cover_four O P q).some⟩,⟨fun q => (orr_cover_five Q q).some⟩⟩

end SelmerRank.HigherSiegel
