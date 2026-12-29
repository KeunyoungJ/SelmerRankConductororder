import SelmerRank.HigherWeilLocalSections
import SelmerRank.WeilPairAdmissible
import SelmerRank.QuadricSmoothCosets
import SelmerRank.PfaffianSmoothCosets

/-! The actual short Weierstrass coefficient pair on the two local
representations. The scaling factors are the fourth and sixth powers
of 24 in level four and 6 in level five. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
noncomputable section
open Set NumberField Matrix
open scoped Classical NumberField

namespace SelmerRank.HigherWeilNormalized
open WeilPairAction WeilPairCoset

section Fields
variable {F : Type} [Field F] [CharZero F]

def regular (z : Fin 2 → F) : Prop := 4 * z 0 ^ 3 + 27 * z 1 ^ 2 ≠ 0

def invFour (x : Fin 20 → F) : Fin 2 → F :=
  ![quadricDeltaStarInvariantPair.evalA x / 331776,
    quadricDeltaStarInvariantPair.evalB x / 191102976]

def sectionFour (z : Fin 2 → F) := SectionKernel.quadricSection (z 0) (z 1)

theorem invFour_section (z : Fin 2 → F) : invFour (sectionFour z) = z := by
  have h := quadricSection_invariant_values (z 0) (z 1)
  funext i
  fin_cases i <;> simp [invFour,sectionFour,h.1,h.2,mul_div_cancel_left₀ _ (by norm_num : (331776:F) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (191102976:F) ≠ 0)]

theorem invFour_act (g : QuadricWeilGroup.GroupFour F) (x : Fin 20 → F) :
    invFour ((four F).act g x) = invFour x := by
  let a := (four F).inverseLift g
  have hd := (four F).character a
  rw [pow_one] at hd
  have he := quadricVectorTransform_invariants x _ _ hd
  change invFour (quadricVectorTransform x ((four F).span a) ((four F).quad a)) = _
  unfold invFour
  rw [he.1,he.2]

theorem discr_four (x : Fin 20 → F) (h : regular (invFour x)) :
    quadricDiscriminant x ≠ 0 := by
  intro he
  have he' := quadricDeltaStarInvariantPair.eval_formula x
  rw [quadricDeltaStarData_eval,he,mul_zero] at he'
  apply h
  change 4 * (quadricDeltaStarInvariantPair.evalA x / 331776) ^ 3 +
    27 * (quadricDeltaStarInvariantPair.evalB x / 191102976) ^ 2 = 0
  linear_combination (1 / (16*331776^3:F)) * he'

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

def invFive (x : Fin 50 → F) : Fin 2 → F :=
  ![(pfaffianActualInvariantPair hD N₀).evalA x / 1296,
    (pfaffianActualInvariantPair hD N₀).evalB x / 46656]

def sectionFive (z : Fin 2 → F) := SectionKernel.pfaffianSection (z 0) (z 1)

theorem invFive_section (z : Fin 2 → F) : invFive hD N₀ (sectionFive z) = z := by
  have h := pfaffianActualInvariantPair_section hD N₀ (z 0) (z 1)
  funext i
  fin_cases i <;> simp [invFive,sectionFive,h.1,h.2,mul_div_cancel_left₀ _ (by norm_num : (1296:F) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (46656:F) ≠ 0)]

include hInv in
theorem invFive_act (g : PfaffianWeilGroup.GroupFive F) (x : Fin 50 → F) :
    invFive hD N₀ ((five F).act g x) = invFive hD N₀ x := by
  let a := (five F).inverseLift g
  have hd := (five F).character a
  have he := pfaffianVectorTransform_invariants hInv hD N₀ x _ _ hd
  change invFive hD N₀ (pfaffianVectorTransform x ((five F).span a) ((five F).quad a)) = _
  unfold invFive
  rw [he.1,he.2]

theorem discr_five (x : Fin 50 → F) (h : regular (invFive hD N₀ x)) :
    pfaffianDiscriminant x ≠ 0 := by
  intro he
  have he' := (pfaffianActualInvariantPair hD N₀).eval_formula x
  rw [pfaffianScaledDiscriminantData_eval,he,mul_zero] at he'
  apply h
  change 4 * ((pfaffianActualInvariantPair hD N₀).evalA x / 1296) ^ 3 +
    27 * ((pfaffianActualInvariantPair hD N₀).evalB x / 46656) ^ 2 = 0
  linear_combination (1 / (16*1296^3:F)) * he'

end Fields

section Places
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "O" => LocalIntegers v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

theorem integral_value {n e : ℕ} (D : HomogeneousDiscriminant n e) (x : Fin (n+1) → O) :
    (integralPolynomialValue v D.polynomial x : F) = D.eval ((LocalIntegers v).subtype ∘ x) := by
  unfold integralPolynomialValue
  rw [MvPolynomial.eval₂_eq_eval_map]
  exact D.eval_map (LocalIntegers v).subtype x

theorem sectionFour_integral (z : Fin 2 → F) (hz : localVectorIntegral v z) :
    localVectorIntegral v (sectionFour z) := by
  let a : O := ⟨z 0,hz 0⟩
  let b : O := ⟨z 1,hz 1⟩
  have he : (fun i => (LocalIntegers v).subtype (SectionKernel.quadricSection a b i)) =
      sectionFour z := quadricSection_map _ _ _
  rw [←he]
  exact fun i => (SectionKernel.quadricSection a b i).property

theorem sectionFive_integral (z : Fin 2 → F) (hz : localVectorIntegral v z) :
    localVectorIntegral v (sectionFive z) := by
  let a : O := ⟨z 0,hz 0⟩
  let b : O := ⟨z 1,hz 1⟩
  have he : (fun i => (LocalIntegers v).subtype (SectionKernel.pfaffianSection a b i)) =
      sectionFive z := pfaffianSection_map _ _ _
  rw [←he]
  exact fun i => (SectionKernel.pfaffianSection a b i).property

theorem finite_of_integral {G N : Type} [Group G] [Group N] {m n k d : ℕ}
    (C : Chart F N G m n k d) (U : Subgroup G) (x : Fin d → F)
    (h : ∀ (g : G) (a : Fin d → O), C.act g x = (LocalIntegers v).subtype ∘ a →
      Finite (arrivals v C U ((LocalIntegers v).subtype ∘ a) (localVectorIntegral v))) :
    Finite (arrivals v C U x (localVectorIntegral v)) := by
  let := C.action
  by_cases hh : Nonempty (arrivals v C U x (localVectorIntegral v))
  · obtain ⟨⟨_,g,hg,rfl⟩⟩ := hh
    let a : Fin d → O := fun i => ⟨C.act g x i,hg i⟩
    have ht : Finite (arrivals v C U (C.act g x) (localVectorIntegral v)) := h g a rfl
    exact Finite.of_equiv _ (((WeilPairAdmissible.arrival v C U (C.act g x)
      (localVectorIntegral v)).symm.trans (AdmissibleCoset.translateEquiv U g x
        (localVectorIntegral v))).trans (WeilPairAdmissible.arrival v C U x (localVectorIntegral v)))
  · have := not_nonempty_iff.mp hh
    infer_instance

theorem four_finite (x : Fin 20 → F) (h : regular (invFour x)) :
    Finite (arrivals v (four F) (QuadricWeilLocal.groupU v) x (localVectorIntegral v)) := by
  apply finite_of_integral
  intro g a ha
  obtain ⟨_,_,hb⟩ := allFour_bound (K:=K)
  apply (hb v a ?_).1
  intro he
  have hd : quadricDiscriminant ((four F).act g x) = 0 := by
    rw [ha,←quadricDiscriminantData_eval,←integral_value]
    change (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a : F) = 0
    rw [he,ZeroMemClass.coe_zero]
  exact discr_four _ (by rw [invFour_act]; exact h) hd

theorem five_finite (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (x : Fin 50 → F) (h : regular (invFive hD N₀ x)) :
    Finite (arrivals v (five F) (PfaffianWeilLocal.groupU v) x (localVectorIntegral v)) := by
  apply finite_of_integral
  intro g a ha
  obtain ⟨_,_,hb⟩ := allFive_bound (K:=K) hInv
  apply (hb v a ?_).1
  intro he
  have hd : pfaffianDiscriminant ((five F).act g x) = 0 := by
    rw [ha,←pfaffianDiscriminantData_eval hD,←integral_value,
      pfaffianDiscriminantData_polynomial,he,ZeroMemClass.coe_zero]
  exact discr_five hD N₀ _ (by rw [invFive_act hInv]; exact h) hd

end Places
end SelmerRank.HigherWeilNormalized
