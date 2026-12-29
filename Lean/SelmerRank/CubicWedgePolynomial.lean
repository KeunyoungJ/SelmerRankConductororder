import SelmerRank.CubicAugmentTransport
import SelmerRank.CubicTangentPolynomial
import SelmerRank.CubicSectionIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem cubicSection_map (φ : R→+*S) (A B : R) :
    (fun i=>φ (cubicWeierstrassCoordinates A B i))=cubicWeierstrassCoordinates (φ A) (φ B) := by
  funext i
  fin_cases i <;> simp [cubicWeierstrassCoordinates]

theorem cubicSectionDirections_map (φ : R→+*S) :
    (cubicSectionDirections (R:=R)).map φ=cubicSectionDirections := by
  apply Matrix.ext
  intro i j
  change φ (cubicSectionDirections i j)=cubicSectionDirections i j
  rw [cubicSectionDirections_apply,cubicSectionDirections_apply]
  split_ifs <;> simp

theorem cubicAugment_map (φ : R→+*S) (T : Matrix (Fin 10) (Fin 8) R)
    (V : Matrix (Fin 10) (Fin 2) R) :
    (cubicAugment T V).map φ=cubicAugment (T.map φ) (V.map φ) := by
  unfold cubicAugment
  rw [fromCols_map]
  rfl

def cubicBasisColumns (i j : Fin 10) : Matrix (Fin 10) (Fin 2) R :=
  fun l r=>if r=0 then if l=i then 1 else 0 else if l=j then 1 else 0

theorem cubicBasisColumns_map (φ : R→+*S) (i j : Fin 10) :
    (cubicBasisColumns (R:=R) i j).map φ=cubicBasisColumns i j := by
  apply Matrix.ext
  intro l r
  change φ (cubicBasisColumns i j l r)=cubicBasisColumns i j l r
  unfold cubicBasisColumns
  split_ifs <;> simp

def cubicAugmentedPolynomial (i j : Fin 10) : MvPolynomial (Fin 10) R :=
  (cubicAugment (cubicTangentMatrix X) (cubicBasisColumns i j)).det

def cubicInvariantMinorPolynomial (i j : Fin 10) : MvPolynomial (Fin 10) R :=
  pderiv i (ternaryCubicExplicitInvariantPair.A.map (Int.castRingHom R)) *
    pderiv j (ternaryCubicExplicitInvariantPair.B.map (Int.castRingHom R)) -
    pderiv j (ternaryCubicExplicitInvariantPair.A.map (Int.castRingHom R)) *
    pderiv i (ternaryCubicExplicitInvariantPair.B.map (Int.castRingHom R))

def cubicRatioPolynomial (u v : R) : MvPolynomial (Fin 10) R :=
  (cubicAugment (cubicTangentMatrix (cubicWeierstrassCoordinates
    (C u*(ternaryCubicExplicitInvariantPair.A.map (Int.castRingHom R)))
    (C v*(ternaryCubicExplicitInvariantPair.B.map (Int.castRingHom R))))) cubicSectionDirections).det*C (u*v)

theorem cubicAugmentedPolynomial_eval (x : Fin 10→R) (i j : Fin 10) :
    eval x (cubicAugmentedPolynomial i j)=(cubicAugment (cubicTangentMatrix x) (cubicBasisColumns i j)).det := by
  unfold cubicAugmentedPolynomial
  rw [RingHom.map_det]
  change ((cubicAugment (cubicTangentMatrix X) (cubicBasisColumns i j)).map (eval x)).det=_
  rw [cubicAugment_map,cubicTangentMatrix_map,cubicBasisColumns_map]
  simp only [eval_X]

theorem cubicBasisColumns_product (D : Matrix (Fin 2) (Fin 10) R) (i j : Fin 10) :
    D*cubicBasisColumns i j=!![D 0 i,D 0 j;D 1 i,D 1 j] := by
  apply Matrix.ext
  intro l r
  fin_cases l <;> fin_cases r <;>
    simp [Matrix.mul_apply,cubicBasisColumns,mul_ite,Finset.sum_ite_eq']

theorem cubicInvariantMinorPolynomial_eval (x : Fin 10→R) (i j : Fin 10) :
    eval x (cubicInvariantMinorPolynomial i j)=
      (invariantJacobian ternaryCubicExplicitInvariantPair x*cubicBasisColumns i j).det := by
  rw [cubicBasisColumns_product,det_fin_two_of]
  simp [cubicInvariantMinorPolynomial,invariantJacobian]

theorem cubicRatioPolynomial_eval (u v : R) (x : Fin 10→R) :
    eval x (cubicRatioPolynomial u v)=
      (cubicAugment (cubicTangentMatrix (cubicWeierstrassCoordinates
        (u*ternaryCubicExplicitInvariantPair.evalA x) (v*ternaryCubicExplicitInvariantPair.evalB x)))
        cubicSectionDirections).det*(u*v) := by
  unfold cubicRatioPolynomial
  rw [map_mul,eval_C,RingHom.map_det]
  change ((cubicAugment _ _).map (eval x)).det*(u*v)=_
  rw [cubicAugment_map,cubicTangentMatrix_map,cubicSectionDirections_map,cubicSection_map]
  simp only [map_mul,eval_C,IntegralInvariantDiscriminant.evalA,IntegralInvariantDiscriminant.evalB]

theorem cubicRatioPolynomial_map (φ : R→+*S) (u v : R) :
    map φ (cubicRatioPolynomial u v)=cubicRatioPolynomial (φ u) (φ v) := by
  unfold cubicRatioPolynomial
  rw [map_mul,map_C,map_mul,RingHom.map_det]
  change ((cubicAugment _ _).map (map φ)).det*C (φ u*φ v)=_
  rw [cubicAugment_map,cubicTangentMatrix_map,cubicSectionDirections_map,cubicSection_map]
  simp only [map_mul,map_C,MvPolynomial.map_map]
  rw [show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

/-- A degree bound for the section ratio chosen in one universal
parameter ring. No degree computation in a varying finite field is
necessary. -/
theorem cubicRatioPolynomial_uniform_degree :
    ∃ d : ℕ,∀ {k : Type} [Field k] (u v : k),
      (cubicRatioPolynomial u v).totalDegree≤d := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let Q := cubicRatioPolynomial (X 0 : R₀) (X 1 : R₀)
  refine ⟨Q.totalDegree,?_⟩
  intro k _ u v
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![u,v]
  have hu : φ (X 0)=u := eval₂Hom_X' _ _ _
  have hv : φ (X 1)=v := eval₂Hom_X' _ _ _
  have he := cubicRatioPolynomial_map φ (X 0) (X 1)
  rw [hu,hv] at he
  change (cubicRatioPolynomial u v).totalDegree≤Q.totalDegree
  rw [←he]
  exact totalDegree_map_le' φ Q

theorem cubicAugmentedPolynomial_degree {k : Type} [Field k] (i j : Fin 10) :
    (cubicAugmentedPolynomial (R:=k) i j).totalDegree≤8 := by
  unfold cubicAugmentedPolynomial
  let P := MvPolynomial (Fin 10) k
  let M : Matrix (Fin 8⊕Fin 2) (Fin 8⊕Fin 2) P :=
    cubicAugment (cubicTangentMatrix X) (cubicBasisColumns i j)
  change M.det.totalDegree≤8
  have hcol (r c : Fin 8⊕Fin 2) :
      (M r c).totalDegree≤Sum.elim (fun _=>1) (fun _=>0) c := by
    cases c with
    | inl c =>
      change (cubicTangentMatrix (X : Fin 10→P) (cubicAugmentIndex r) c).totalDegree≤1
      exact cubicTangentMatrix_degree X 1 (fun _=>by simp [totalDegree_X]) _ _
    | inr c =>
      change (cubicBasisColumns (R:=P) i j (cubicAugmentIndex r) c).totalDegree≤0
      unfold cubicBasisColumns
      split_ifs <;> simp
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>hcol (σ c) c)
  simpa [Fintype.sum_sum_type] using he

theorem cubicInvariantMinorPolynomial_homogeneous {k : Type} [Field k] (i j : Fin 10) :
    (cubicInvariantMinorPolynomial (R:=k) i j).IsHomogeneous 8 := by
  have hA := ternaryCubicAStar_homogeneous.map (Int.castRingHom k)
  have hB := ternaryCubicBStar_homogeneous.map (Int.castRingHom k)
  unfold cubicInvariantMinorPolynomial
  exact (hA.pderiv.mul hB.pderiv).sub (hA.pderiv.mul hB.pderiv)

end SelmerRank
