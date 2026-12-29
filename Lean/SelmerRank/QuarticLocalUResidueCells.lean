import SelmerRank.QuarticLocalUFamily

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

abbrev QuarticLocalResidueCells (n : ℕ) :=
  quarticLocalChartResidues v n (quarticResidueChart0 (k:=LocalResidue v)) ⊕
  quarticLocalChartResidues v n (quarticResidueChart1 (k:=LocalResidue v))

def quarticLocalResidueCellIndex (n : ℕ) (a : QuarticLocalResidueCells v n) : QuarticLocalUIndex v n := by
  cases a with
  | inl a =>
      refine ⟨Sum.inl a.val,?_⟩
      obtain ⟨x,hx,he⟩ := a.property
      refine ⟨quarticLocalUChartMap v (Sum.inl ⟨x,hx⟩),?_⟩
      rw [quarticLocalUCode_apply_chart]
      exact congrArg Sum.inl he
  | inr a =>
      refine ⟨Sum.inr a.val,?_⟩
      obtain ⟨x,hx,he⟩ := a.property
      refine ⟨quarticLocalUChartMap v (Sum.inr ⟨x,hx⟩),?_⟩
      rw [quarticLocalUCode_apply_chart]
      exact congrArg Sum.inr he

def quarticLocalResidueCellEquiv (n : ℕ) : QuarticLocalResidueCells v n ≃ QuarticLocalUIndex v n := by
  apply Equiv.ofBijective (quarticLocalResidueCellIndex v n)
  constructor
  · rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
    · have h : (Sum.inl a.val : QuarticLocalUChartIndex v n)=Sum.inr b.val := congrArg Subtype.val he
      cases h
    · have h : (Sum.inr a.val : QuarticLocalUChartIndex v n)=Sum.inl b.val := congrArg Subtype.val he
      cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
  · rintro ⟨i,u,rfl⟩
    obtain ⟨x,rfl⟩ := quarticLocalUChartMap_surjective v u
    have he := (quarticLocalUCode_apply_chart v n x).symm
    cases x with
    | inl x => exact ⟨Sum.inl ⟨_,x.val,x.property,rfl⟩,Subtype.ext he⟩
    | inr x => exact ⟨Sum.inr ⟨_,x.val,x.property,rfl⟩,Subtype.ext he⟩

def quarticLocalResidueCellBall (n : ℕ) (a : QuarticLocalResidueCells v n) : Set (Fin 3→LocalField v) :=
  Sum.elim (fun a=>quarticLocalUFieldBall v n a.val) (fun a=>quarticLocalUFieldBall v n a.val) a

theorem quarticLocalResidueCells_volume_sum (n : ℕ) (hn : 1≤n) :
    ∑ᶠ a : QuarticLocalResidueCells v n,(localFieldVectorHaar v 3).real (quarticLocalResidueCellBall v n a)=
      1-(primeNorm v)⁻¹^2 := by
  let := quarticLocalChartResidues_finite v n (quarticResidueChart0 (k:=LocalResidue v))
  let := quarticLocalChartResidues_finite v n (quarticResidueChart1 (k:=LocalResidue v))
  let : Fintype (quarticLocalChartResidues v n (quarticResidueChart0 (k:=LocalResidue v))) := Fintype.ofFinite _
  let : Fintype (quarticLocalChartResidues v n (quarticResidueChart1 (k:=LocalResidue v))) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sum_type]
  simp only [quarticLocalResidueCellBall,Sum.elim_inl,Sum.elim_inr,quarticLocalUFieldBall_mass,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,mul_one_div,←add_div]
  exact quarticLocalChartResidues_mass_sum v n hn

end SelmerRank
