import SelmerRank.PfaffianPairWeights

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

theorem pfaffianWeightedSection_monomial (P : MvPolynomial (Fin 2) ℤ) (i : Fin 2)
    (h : P.IsWeightedHomogeneous ![4,6] (![4,6] i)) :
    P=C (P.coeff (Finsupp.single i 1))*X i := by
  rw [C_mul_X_eq_monomial]
  ext m
  rw [coeff_monomial]
  by_cases hm : Finsupp.single i 1=m
  · subst m
    simp
  · rw [ite_eq_right hm]
    by_contra hn
    have hw := h hn
    rw [Finsupp.weight_eq_sum,Fin.sum_univ_two] at hw
    simp only [nsmul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one] at hw
    apply hm
    apply Finsupp.ext
    intro j
    fin_cases i <;> fin_cases j <;> simp at * <;> omega

theorem pfaffianSectionInvariant_eval_linear {R : Type} [CommRing R]
    (P : MvPolynomial (Fin 50) ℤ) (i : Fin 2) (c : ℤ)
    (h : pfaffianSectionInvariantPolynomial P=C c*X i) (a : Fin 2→R) :
    pfaffianInvariantEval P (SectionKernel.pfaffianSection (a 0) (a 1))=(c:R)*a i := by
  rw [←pfaffianSectionInvariantPolynomial_eval P a,h]
  simp

/-- Normalized integral polynomial witnesses. Their existence will use
the previously allowed Fisher invariant-existence and relative inputs. -/
structure PfaffianNormalizedPair where
  c4 : MvPolynomial (Fin 50) ℤ
  c6 : MvPolynomial (Fin 50) ℤ
  discr : c4^3-c6^2=MvPolynomial.C (54:ℤ)*pfaffianDiscriminantPolynomial
  homogeneous4 : c4.IsHomogeneous 20
  homogeneous6 : c6.IsHomogeneous 30
  section4 : pfaffianSectionInvariantPolynomial c4=C (-48:ℤ)*X 0
  section6 : pfaffianSectionInvariantPolynomial c6=C (-864:ℤ)*X 1

theorem pfaffianNormalizedPair_nonempty (hInv : FisherPfaffianRelativeInvariantInput)
    (hDisc : FisherPfaffianDiscriminantInput) (hI : FisherPfaffianIntegralInvariantsInput) :
    Nonempty PfaffianNormalizedPair := by
  obtain ⟨c4,c6,s,hs,he⟩ := hI
  obtain ⟨h₄,h₆⟩ := pfaffianPair_homogeneous hInv hDisc c4 c6 s hs he
  obtain ⟨hW₄,hW₆⟩ := pfaffianPair_section_weighted hInv hDisc c4 c6 s hs he
  let a := (pfaffianSectionInvariantPolynomial c4).coeff (Finsupp.single 0 1)
  let b := (pfaffianSectionInvariantPolynomial c6).coeff (Finsupp.single 1 1)
  have hA : pfaffianSectionInvariantPolynomial c4=C a*X 0 :=
    pfaffianWeightedSection_monomial _ 0 hW₄
  have hB : pfaffianSectionInvariantPolynomial c6=C b*X 1 :=
    pfaffianWeightedSection_monomial _ 1 hW₆
  have hA' (x y : ℤ) : pfaffianInvariantEval c4 (SectionKernel.pfaffianSection x y)=a*x :=
    pfaffianSectionInvariant_eval_linear c4 0 a hA ![x,y]
  have hB' (x y : ℤ) : pfaffianInvariantEval c6 (SectionKernel.pfaffianSection x y)=b*y :=
    pfaffianSectionInvariant_eval_linear c6 1 b hB ![x,y]
  have hsa : a^3= -110592*s := by
    have h := pfaffianInvariantEval_relation c4 c6 s he (SectionKernel.pfaffianSection (1:ℤ) 0)
    rw [hA',hB',pfaffianSection_discriminant] at h
    norm_num at h
    linear_combination h
  have hsb : b^2=746496*s := by
    have h := pfaffianInvariantEval_relation c4 c6 s he (SectionKernel.pfaffianSection (0:ℤ) 1)
    rw [hA',hB',pfaffianSection_discriminant] at h
    norm_num at h
    linear_combination h
  have hs' : s=1 := by
    rcases hs with hs|hs
    · exact hs
    · rw [hs] at hsb
      nlinarith [sq_nonneg b]
  have ha : a= -48 := by
    apply (show Odd (3:ℕ) by decide).pow_injective
    change a^3=(-48:ℤ)^3
    rw [hsa,hs']
    norm_num
  have hb : b=864∨b= -864 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hsb,hs']
    norm_num
  have he' : c4^3-c6^2=C (54:ℤ)*pfaffianDiscriminantPolynomial := by rwa [hs',mul_one] at he
  rw [ha] at hA
  rcases hb with hb|hb
  · refine ⟨⟨c4,-c6,by simpa only [neg_sq] using he',h₄,h₆.neg,hA,?_⟩⟩
    have hn : pfaffianSectionInvariantPolynomial (-c6)= -pfaffianSectionInvariantPolynomial c6 := by
      unfold pfaffianSectionInvariantPolynomial pfaffianInvariantEval
      rw [map_neg,map_neg]
    rw [hn,hB,hb,←neg_mul,←C_neg]
  · rw [hb] at hB
    exact ⟨⟨c4,c6,he',h₄,h₆,hA,hB⟩⟩

def pfaffianActualInvariantPair (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) :
    IntegralInvariantDiscriminant (pfaffianScaledDiscriminantData hD) where
  A := -27*N.c4
  B := -54*N.c6
  disc_formula := by
    change MvPolynomial.C (68024448:ℤ)*(pfaffianDiscriminantData hD).polynomial=_
    rw [pfaffianDiscriminantData_polynomial,invariantPair_clearing,N.discr]
    rw [show MvPolynomial.C (68024448:ℤ)=(68024448:MvPolynomial (Fin 50) ℤ) from map_intCast _ _,
      show MvPolynomial.C (54:ℤ)=(54:MvPolynomial (Fin 50) ℤ) from map_intCast _ _]
    ring

theorem pfaffianActualInvariantPair_eval {R : Type} [CommRing R]
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (a : Fin 50→R) :
    (pfaffianActualInvariantPair hD N).evalA a=-27*pfaffianInvariantEval N.c4 a ∧
      (pfaffianActualInvariantPair hD N).evalB a=-54*pfaffianInvariantEval N.c6 a := by
  constructor <;> simp [pfaffianActualInvariantPair,IntegralInvariantDiscriminant.evalA,
    IntegralInvariantDiscriminant.evalB,pfaffianInvariantEval,map_ofNat]

theorem pfaffianActualInvariantPair_section {R : Type} [CommRing R]
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (A B : R) :
    (pfaffianActualInvariantPair hD N).evalA (SectionKernel.pfaffianSection A B)=1296*A ∧
      (pfaffianActualInvariantPair hD N).evalB (SectionKernel.pfaffianSection A B)=46656*B := by
  rw [(pfaffianActualInvariantPair_eval hD N _).1,(pfaffianActualInvariantPair_eval hD N _).2]
  have h₄ := pfaffianSectionInvariant_eval_linear N.c4 0 (-48) N.section4 ![A,B]
  have h₆ := pfaffianSectionInvariant_eval_linear N.c6 1 (-864) N.section6 ![A,B]
  norm_num at h₄ h₆
  rw [h₄,h₆]
  constructor <;> ring

theorem pfaffianActualInvariantPair_relative {R : Type} [CommRing R]
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) (a : Fin 50→R) (g h : Matrix (Fin 5) (Fin 5) R) :
    let b := pfaffianActionMatrix g h *ᵥ a
    let χ := pfaffianMatrixCharacter g h
    (pfaffianActualInvariantPair hD N).evalA b=χ^4*(pfaffianActualInvariantPair hD N).evalA a ∧
      (pfaffianActualInvariantPair hD N).evalB b=χ^6*(pfaffianActualInvariantPair hD N).evalB a := by
  have hn : N.c4^3-N.c6^2=C (54*(1:ℤ))*pfaffianDiscriminantPolynomial := by rw [mul_one,N.discr]
  have hp := pfaffianPair_relative hInv hD N.c4 N.c6 1 (Or.inl rfl) hn a g h
  dsimp only
  rw [(pfaffianActualInvariantPair_eval hD N _).1,(pfaffianActualInvariantPair_eval hD N _).1,
    (pfaffianActualInvariantPair_eval hD N _).2,(pfaffianActualInvariantPair_eval hD N _).2,hp.1,hp.2]
  constructor <;> ring

end SelmerRank
