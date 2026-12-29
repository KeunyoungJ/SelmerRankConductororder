import SelmerRank.PfaffianAugmentTransport
import SelmerRank.PfaffianTangentPolynomial
import SelmerRank.PfaffianSectionIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem pfaffianSection_map (φ : R→+*S) (A B : R) :
    (fun i=>φ (SectionKernel.pfaffianSection A B i))=SectionKernel.pfaffianSection (φ A) (φ B) := by
  funext i
  fin_cases i <;> simp [SectionKernel.pfaffianSection]

theorem pfaffianSectionDirections_map (φ : R→+*S) :
    (pfaffianSectionDirections (R:=R)).map φ=pfaffianSectionDirections := by
  apply Matrix.ext
  intro i j
  change φ (pfaffianSectionDirections i j)=pfaffianSectionDirections i j
  rw [pfaffianSectionDirections_apply,pfaffianSectionDirections_apply]
  split_ifs <;> simp

theorem pfaffianAugment_map (φ : R→+*S) (T : Matrix (Fin 50) (Fin 48) R)
    (V : Matrix (Fin 50) (Fin 2) R) :
    (pfaffianAugment T V).map φ=pfaffianAugment (T.map φ) (V.map φ) := by
  unfold pfaffianAugment
  rw [fromCols_map]
  rfl

def pfaffianBasisColumns (i j : Fin 50) : Matrix (Fin 50) (Fin 2) R :=
  fun l r=>if r=0 then if l=i then 1 else 0 else if l=j then 1 else 0

theorem pfaffianBasisColumns_map (φ : R→+*S) (i j : Fin 50) :
    (pfaffianBasisColumns (R:=R) i j).map φ=pfaffianBasisColumns i j := by
  apply Matrix.ext
  intro l r
  change φ (pfaffianBasisColumns i j l r)=pfaffianBasisColumns i j l r
  unfold pfaffianBasisColumns
  split_ifs <;> simp

def pfaffianAugmentedPolynomial (i j : Fin 50) : MvPolynomial (Fin 50) R :=
  (pfaffianAugment (pfaffianTangentMatrix X) (pfaffianBasisColumns i j)).det

def pfaffianInvariantMinorPolynomial (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (i j : Fin 50) : MvPolynomial (Fin 50) R :=
  pderiv i ((pfaffianActualInvariantPair hD N).A.map (Int.castRingHom R)) *
    pderiv j ((pfaffianActualInvariantPair hD N).B.map (Int.castRingHom R)) -
    pderiv j ((pfaffianActualInvariantPair hD N).A.map (Int.castRingHom R)) *
    pderiv i ((pfaffianActualInvariantPair hD N).B.map (Int.castRingHom R))

def pfaffianRatioPolynomial (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (u v : R) : MvPolynomial (Fin 50) R :=
  (pfaffianAugment (pfaffianTangentMatrix (SectionKernel.pfaffianSection
    (C u*((pfaffianActualInvariantPair hD N).A.map (Int.castRingHom R)))
    (C v*((pfaffianActualInvariantPair hD N).B.map (Int.castRingHom R))))) pfaffianSectionDirections).det*C (u*v)

theorem pfaffianAugmentedPolynomial_eval (x : Fin 50→R) (i j : Fin 50) :
    eval x (pfaffianAugmentedPolynomial i j)=(pfaffianAugment (pfaffianTangentMatrix x) (pfaffianBasisColumns i j)).det := by
  unfold pfaffianAugmentedPolynomial
  rw [RingHom.map_det]
  change ((pfaffianAugment (pfaffianTangentMatrix X) (pfaffianBasisColumns i j)).map (eval x)).det=_
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianBasisColumns_map]
  simp only [eval_X]

theorem pfaffianBasisColumns_product (D : Matrix (Fin 2) (Fin 50) R) (i j : Fin 50) :
    D*pfaffianBasisColumns i j=!![D 0 i,D 0 j;D 1 i,D 1 j] := by
  apply Matrix.ext
  intro l r
  fin_cases l <;> fin_cases r <;>
    simp [Matrix.mul_apply,pfaffianBasisColumns,mul_ite,Finset.sum_ite_eq']

theorem pfaffianInvariantMinorPolynomial_eval (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (x : Fin 50→R) (i j : Fin 50) :
    eval x (pfaffianInvariantMinorPolynomial hD N i j)=
      (invariantJacobian (pfaffianActualInvariantPair hD N) x*pfaffianBasisColumns i j).det := by
  rw [pfaffianBasisColumns_product,det_fin_two_of]
  simp [pfaffianInvariantMinorPolynomial,invariantJacobian]

theorem pfaffianRatioPolynomial_eval (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (u v : R) (x : Fin 50→R) :
    eval x (pfaffianRatioPolynomial hD N u v)=
      (pfaffianAugment (pfaffianTangentMatrix (SectionKernel.pfaffianSection
        (u*(pfaffianActualInvariantPair hD N).evalA x) (v*(pfaffianActualInvariantPair hD N).evalB x)))
        pfaffianSectionDirections).det*(u*v) := by
  unfold pfaffianRatioPolynomial
  rw [map_mul,eval_C,RingHom.map_det]
  change ((pfaffianAugment _ _).map (eval x)).det*(u*v)=_
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianSectionDirections_map,pfaffianSection_map]
  simp only [map_mul,eval_C,IntegralInvariantDiscriminant.evalA,IntegralInvariantDiscriminant.evalB]

theorem pfaffianRatioPolynomial_map (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (φ : R→+*S) (u v : R) :
    map φ (pfaffianRatioPolynomial hD N u v)=pfaffianRatioPolynomial hD N (φ u) (φ v) := by
  unfold pfaffianRatioPolynomial
  rw [map_mul,map_C,map_mul,RingHom.map_det]
  change ((pfaffianAugment _ _).map (map φ)).det*C (φ u*φ v)=_
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianSectionDirections_map,pfaffianSection_map]
  simp only [map_mul,map_C,MvPolynomial.map_map]
  rw [show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

/-- A degree bound for the section ratio chosen in one universal
parameter ring. No degree computation in a varying finite field is
necessary. -/
theorem pfaffianRatioPolynomial_uniform_degree (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) :
    ∃ d : ℕ,∀ {k : Type} [Field k] (u v : k),
      (pfaffianRatioPolynomial hD N u v).totalDegree≤d := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let Q := pfaffianRatioPolynomial hD N (X 0 : R₀) (X 1 : R₀)
  refine ⟨Q.totalDegree,?_⟩
  intro k _ u v
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![u,v]
  have hu : φ (X 0)=u := eval₂Hom_X' _ _ _
  have hv : φ (X 1)=v := eval₂Hom_X' _ _ _
  have he := pfaffianRatioPolynomial_map hD N φ (X 0) (X 1)
  rw [hu,hv] at he
  change (pfaffianRatioPolynomial hD N u v).totalDegree≤Q.totalDegree
  rw [←he]
  exact totalDegree_map_le' φ Q

theorem pfaffianAugmentedPolynomial_degree {k : Type} [Field k] (i j : Fin 50) :
    (pfaffianAugmentedPolynomial (R:=k) i j).totalDegree≤48 := by
  unfold pfaffianAugmentedPolynomial
  let P := MvPolynomial (Fin 50) k
  let M : Matrix (Fin 48⊕Fin 2) (Fin 48⊕Fin 2) P :=
    pfaffianAugment (pfaffianTangentMatrix X) (pfaffianBasisColumns i j)
  change M.det.totalDegree≤48
  have hcol (r c : Fin 48⊕Fin 2) :
      (M r c).totalDegree≤Sum.elim (fun _=>1) (fun _=>0) c := by
    cases c with
    | inl c =>
      change (pfaffianTangentMatrix (X : Fin 50→P) (pfaffianAugmentIndex r) c).totalDegree≤1
      exact pfaffianTangentMatrix_degree X 1 (fun _=>by simp [totalDegree_X]) _ _
    | inr c =>
      change (pfaffianBasisColumns (R:=P) i j (pfaffianAugmentIndex r) c).totalDegree≤0
      unfold pfaffianBasisColumns
      split_ifs <;> simp
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>hcol (σ c) c)
  simpa [Fintype.sum_sum_type] using he

theorem pfaffianActualInvariantPair_homogeneous (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) :
    (pfaffianActualInvariantPair hD N).A.IsHomogeneous 20 ∧
      (pfaffianActualInvariantPair hD N).B.IsHomogeneous 30 := by
  have h₄ : (pfaffianActualInvariantPair hD N).A.IsHomogeneous 20 := by
    change ((-27:MvPolynomial (Fin 50) ℤ)*N.c4).IsHomogeneous 20
    rw [←show C (-27:ℤ)=(-27:MvPolynomial (Fin 50) ℤ) by norm_num]
    exact N.homogeneous4.C_mul _
  have h₆ : (pfaffianActualInvariantPair hD N).B.IsHomogeneous 30 := by
    change ((-54:MvPolynomial (Fin 50) ℤ)*N.c6).IsHomogeneous 30
    rw [←show C (-54:ℤ)=(-54:MvPolynomial (Fin 50) ℤ) by norm_num]
    exact N.homogeneous6.C_mul _
  exact ⟨h₄,h₆⟩

theorem pfaffianInvariantMinorPolynomial_homogeneous {k : Type} [Field k]
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (i j : Fin 50) :
    (pfaffianInvariantMinorPolynomial (R:=k) hD N i j).IsHomogeneous 48 := by
  obtain ⟨h₄,h₆⟩ := pfaffianActualInvariantPair_homogeneous hD N
  have hA := h₄.map (Int.castRingHom k)
  have hB := h₆.map (Int.castRingHom k)
  unfold pfaffianInvariantMinorPolynomial
  exact (hA.pderiv.mul hB.pderiv).sub (hA.pderiv.mul hB.pderiv)

end SelmerRank
