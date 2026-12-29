import SelmerRank.QuadricAugmentTransport
import SelmerRank.QuadricTangentPolynomial
import SelmerRank.QuadricSectionIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem quadricSection_map (φ : R→+*S) (A B : R) :
    (fun i=>φ (SectionKernel.quadricSection A B i))=SectionKernel.quadricSection (φ A) (φ B) := by
  funext i
  fin_cases i <;> simp [SectionKernel.quadricSection,map_ofNat]

theorem quadricSectionDirections_map (φ : R→+*S) :
    (quadricSectionDirections (R:=R)).map φ=quadricSectionDirections := by
  apply Matrix.ext
  intro i j
  change φ (quadricSectionDirections i j)=quadricSectionDirections i j
  rw [quadricSectionDirections_apply,quadricSectionDirections_apply]
  split_ifs <;> simp [map_ofNat]

theorem quadricAugment_map (φ : R→+*S) (T : Matrix (Fin 20) (Fin 18) R)
    (V : Matrix (Fin 20) (Fin 2) R) :
    (quadricAugment T V).map φ=quadricAugment (T.map φ) (V.map φ) := by
  unfold quadricAugment
  rw [fromCols_map]
  rfl

def quadricBasisColumns (i j : Fin 20) : Matrix (Fin 20) (Fin 2) R :=
  fun l r=>if r=0 then if l=i then 1 else 0 else if l=j then 1 else 0

theorem quadricBasisColumns_map (φ : R→+*S) (i j : Fin 20) :
    (quadricBasisColumns (R:=R) i j).map φ=quadricBasisColumns i j := by
  apply Matrix.ext
  intro l r
  change φ (quadricBasisColumns i j l r)=quadricBasisColumns i j l r
  unfold quadricBasisColumns
  split_ifs <;> simp

def quadricAugmentedPolynomial (i j : Fin 20) : MvPolynomial (Fin 20) R :=
  (quadricAugment (quadricTangentMatrix X) (quadricBasisColumns i j)).det

def quadricInvariantMinorPolynomial (i j : Fin 20) : MvPolynomial (Fin 20) R :=
  pderiv i (quadricDeltaStarInvariantPair.A.map (Int.castRingHom R)) *
    pderiv j (quadricDeltaStarInvariantPair.B.map (Int.castRingHom R)) -
    pderiv j (quadricDeltaStarInvariantPair.A.map (Int.castRingHom R)) *
    pderiv i (quadricDeltaStarInvariantPair.B.map (Int.castRingHom R))

def quadricRatioPolynomial (u v : R) : MvPolynomial (Fin 20) R :=
  (quadricAugment (quadricTangentMatrix (SectionKernel.quadricSection
    (C u*(quadricDeltaStarInvariantPair.A.map (Int.castRingHom R)))
    (C v*(quadricDeltaStarInvariantPair.B.map (Int.castRingHom R))))) quadricSectionDirections).det*C (u*v)

theorem quadricAugmentedPolynomial_eval (x : Fin 20→R) (i j : Fin 20) :
    eval x (quadricAugmentedPolynomial i j)=(quadricAugment (quadricTangentMatrix x) (quadricBasisColumns i j)).det := by
  unfold quadricAugmentedPolynomial
  rw [RingHom.map_det]
  change ((quadricAugment (quadricTangentMatrix X) (quadricBasisColumns i j)).map (eval x)).det=_
  rw [quadricAugment_map,quadricTangentMatrix_map,quadricBasisColumns_map]
  simp only [eval_X]

theorem quadricBasisColumns_product (D : Matrix (Fin 2) (Fin 20) R) (i j : Fin 20) :
    D*quadricBasisColumns i j=!![D 0 i,D 0 j;D 1 i,D 1 j] := by
  apply Matrix.ext
  intro l r
  fin_cases l <;> fin_cases r <;>
    simp [Matrix.mul_apply,quadricBasisColumns,mul_ite,Finset.sum_ite_eq']

theorem quadricInvariantMinorPolynomial_eval (x : Fin 20→R) (i j : Fin 20) :
    eval x (quadricInvariantMinorPolynomial i j)=
      (invariantJacobian quadricDeltaStarInvariantPair x*quadricBasisColumns i j).det := by
  rw [quadricBasisColumns_product,det_fin_two_of]
  simp [quadricInvariantMinorPolynomial,invariantJacobian]

theorem quadricRatioPolynomial_eval (u v : R) (x : Fin 20→R) :
    eval x (quadricRatioPolynomial u v)=
      (quadricAugment (quadricTangentMatrix (SectionKernel.quadricSection
        (u*quadricDeltaStarInvariantPair.evalA x) (v*quadricDeltaStarInvariantPair.evalB x)))
        quadricSectionDirections).det*(u*v) := by
  unfold quadricRatioPolynomial
  rw [map_mul,eval_C,RingHom.map_det]
  change ((quadricAugment _ _).map (eval x)).det*(u*v)=_
  rw [quadricAugment_map,quadricTangentMatrix_map,quadricSectionDirections_map,quadricSection_map]
  simp only [map_mul,eval_C,IntegralInvariantDiscriminant.evalA,IntegralInvariantDiscriminant.evalB]

theorem quadricRatioPolynomial_map (φ : R→+*S) (u v : R) :
    map φ (quadricRatioPolynomial u v)=quadricRatioPolynomial (φ u) (φ v) := by
  unfold quadricRatioPolynomial
  rw [map_mul,map_C,map_mul,RingHom.map_det]
  change ((quadricAugment _ _).map (map φ)).det*C (φ u*φ v)=_
  rw [quadricAugment_map,quadricTangentMatrix_map,quadricSectionDirections_map,quadricSection_map]
  simp only [map_mul,map_C,MvPolynomial.map_map]
  rw [show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

/-- A degree bound for the section ratio chosen in one universal
parameter ring. No degree computation in a varying finite field is
necessary. -/
theorem quadricRatioPolynomial_uniform_degree :
    ∃ d : ℕ,∀ {k : Type} [Field k] (u v : k),
      (quadricRatioPolynomial u v).totalDegree≤d := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let Q := quadricRatioPolynomial (X 0 : R₀) (X 1 : R₀)
  refine ⟨Q.totalDegree,?_⟩
  intro k _ u v
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![u,v]
  have hu : φ (X 0)=u := eval₂Hom_X' _ _ _
  have hv : φ (X 1)=v := eval₂Hom_X' _ _ _
  have he := quadricRatioPolynomial_map φ (X 0) (X 1)
  rw [hu,hv] at he
  change (quadricRatioPolynomial u v).totalDegree≤Q.totalDegree
  rw [←he]
  exact totalDegree_map_le' φ Q

theorem quadricAugmentedPolynomial_degree {k : Type} [Field k] (i j : Fin 20) :
    (quadricAugmentedPolynomial (R:=k) i j).totalDegree≤18 := by
  unfold quadricAugmentedPolynomial
  let P := MvPolynomial (Fin 20) k
  let M : Matrix (Fin 18⊕Fin 2) (Fin 18⊕Fin 2) P :=
    quadricAugment (quadricTangentMatrix X) (quadricBasisColumns i j)
  change M.det.totalDegree≤18
  have hcol (r c : Fin 18⊕Fin 2) :
      (M r c).totalDegree≤Sum.elim (fun _=>1) (fun _=>0) c := by
    cases c with
    | inl c =>
      change (quadricTangentMatrix (X : Fin 20→P) (quadricAugmentIndex r) c).totalDegree≤1
      exact quadricTangentMatrix_degree X 1 (fun _=>by simp [totalDegree_X]) _ _
    | inr c =>
      change (quadricBasisColumns (R:=P) i j (quadricAugmentIndex r) c).totalDegree≤0
      unfold quadricBasisColumns
      split_ifs <;> simp
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>hcol (σ c) c)
  simpa [Fintype.sum_sum_type] using he

theorem quadricInvariantMinorPolynomial_homogeneous {k : Type} [Field k] (i j : Fin 20) :
    (quadricInvariantMinorPolynomial (R:=k) i j).IsHomogeneous 18 := by
  have hA := quadricInvariantPair_homogeneous.1.map (Int.castRingHom k)
  have hB := quadricInvariantPair_homogeneous.2.map (Int.castRingHom k)
  unfold quadricInvariantMinorPolynomial
  exact (hA.pderiv.mul hB.pderiv).sub (hA.pderiv.mul hB.pderiv)

end SelmerRank
