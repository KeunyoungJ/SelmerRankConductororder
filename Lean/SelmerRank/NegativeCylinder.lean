import SelmerRank.RawCylinderDiscrepancy
import SelmerRank.NegativeSieve

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def negativeCylinder (hC : LocalConductorInput K) {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K)) : LocalCylinderData (S ∪ J) where
  precision := fun v => if hv : v.val ∈ S then C.precision ⟨v.val,hv⟩ else 6
  region := fun v => if hv : v.val ∈ S then C.region ⟨v.val,hv⟩ else (localQuotientStratum hC v.val 0)ᶜ
  stable := by
    intro v p q he
    split_ifs at he ⊢ with hv
    · exact C.stable ⟨v.val,hv⟩ p q he
    · exact not_congr (tameStratum_congruent hC v.val (fun hw => hv (hS ((mem_wildPlaces v.val).mpr hw))) 0 p q he)

theorem negativeCylinder_norm (hC : LocalConductorInput K) {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K))
    (hJ : Disjoint S J) :
    excessNorm (cylinderModulus (negativeCylinder hC C hS J)) =
      excessNorm (cylinderModulus C)*(primeSetNorm J)^6 := by
  rw [cylinderModulus_norm,cylinderModulus_norm]
  let f : FinitePrime K → ℝ := fun v => primeNorm v^(if hv : v ∈ S then C.precision ⟨v,hv⟩ else 6)
  change (∏ v ∈ (S∪J).attach, f v.val) = (∏ v ∈ S.attach, primeNorm v.val^(C.precision v)) * (primeSetNorm J)^6
  rw [Finset.prod_attach (S∪J) f,Finset.prod_union hJ,primeSetNorm,← Finset.prod_pow]
  rw [← Finset.prod_attach S f]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [f,v.property]
  · apply Finset.prod_congr rfl
    intro v hv
    have hn : v ∉ S := fun hs => Finset.disjoint_left.mp hJ hs hv
    simp [f,hn]

theorem negativeCylinder_mass (hC : LocalConductorInput K) (hSt : LocalConductorStability hC) {S : Finset (FinitePrime K)}
    (C : LocalCylinderData S) (hS : wildPlaces K ⊆ S) (J : Finset (FinitePrime K))
    (hJ : Disjoint S J) :
    cylinderMass (negativeCylinder hC C hS J) =
      cylinderMass C*∏ v ∈ J, sieveNegativeMass hC v := by
  unfold cylinderMass
  let f : FinitePrime K → ℝ := fun v => (localPairHaar v).real
    (if hv : v ∈ S then C.region ⟨v,hv⟩ else (localQuotientStratum hC v 0)ᶜ)
  change ∏ v ∈ (S∪J).attach, f v.val = _
  rw [Finset.prod_attach,Finset.prod_union hJ,← Finset.prod_attach]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [f,v.property]
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [f,dite_eq_right (show ¬ v ∈ S from fun hs => Finset.disjoint_left.mp hJ hs hv)]
    rw [measureReal_compl (localQuotientStratum_measurable hC hSt v 0),probReal_univ,sieveNegativeMass,localDensity]

end SelmerRank
