import SelmerRank.LocalVectorResidue
import SelmerRank.QuarticChartCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank
variable {k : Type} [Field k] [Fintype k]

def quarticResidueChart0 : Set (Fin 3→k) := {x | x 0-x 1*x 2≠0}
def quarticResidueChart1 : Set (Fin 3→k) := {x | x 0≠0 ∧ x 2=0}

def quarticResidueChart0Equiv : quarticResidueChart0 (k:=k) ≃ k×k×kˣ where
  toFun x := (x.val 1,x.val 2,Units.mk0 (x.val 0-x.val 1*x.val 2) x.property)
  invFun x := ⟨![x.2.2.val+x.1*x.2.1,x.1,x.2.1],by
    change x.2.2.val+x.1*x.2.1-x.1*x.2.1≠0
    rw [add_sub_cancel_right]
    exact x.2.2.ne_zero⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i
    · change (x.val 0-x.val 1*x.val 2)+x.val 1*x.val 2=x.val 0
      exact sub_add_cancel _ _
    · rfl
    · rfl
  right_inv x := by
    rcases x with ⟨b,c,d⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Units.ext
        change d.val+b*c-b*c=d.val
        exact add_sub_cancel_right _ _

def quarticResidueChart1Equiv : quarticResidueChart1 (k:=k) ≃ k×kˣ where
  toFun x := (x.val 1,Units.mk0 (x.val 0) x.property.1)
  invFun x := ⟨![x.2.val,x.1,0],x.2.ne_zero,rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [x.property.2]
  right_inv x := by
    rcases x with ⟨b,d⟩
    apply Prod.ext
    · rfl
    · apply Units.ext
      rfl

theorem quarticResidueChart0_card :
    Nat.card (quarticResidueChart0 (k:=k))=Fintype.card k^2*(Fintype.card k-1) := by
  rw [Nat.card_congr quarticResidueChart0Equiv,Nat.card_prod,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_units]
  ring

theorem quarticResidueChart1_card :
    Nat.card (quarticResidueChart1 (k:=k))=Fintype.card k*(Fintype.card k-1) := by
  rw [Nat.card_congr quarticResidueChart1Equiv,Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_units]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localVectorResidueField (n : ℕ) (x : Fin n→LocalIntegers v) : Fin n→LocalResidue v :=
  IsLocalRing.residue (LocalIntegers v) ∘ x

theorem localVectorResidueField_fiber_mass (n : ℕ) (a : Fin n→LocalResidue v) :
    (localVectorHaar v n).real (localVectorResidueField v n ⁻¹' {a})=1/primeNorm v^n := by
  have he : localVectorResidueField v n ⁻¹' {a}=Set.pi Set.univ
      (fun i=>IsLocalRing.residue (LocalIntegers v) ⁻¹' {a i}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [he,localVectorHaar,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [←Measure.real_def,localResidueField_fiber_mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow]

def quarticLocalChart0 : Set (Fin 3→LocalIntegers v) :=
  localVectorResidueField v 3 ⁻¹' quarticResidueChart0

def quarticLocalChart1 : Set (Fin 3→LocalIntegers v) :=
  localVectorResidueField v 3 ⁻¹' quarticResidueChart1

end SelmerRank
