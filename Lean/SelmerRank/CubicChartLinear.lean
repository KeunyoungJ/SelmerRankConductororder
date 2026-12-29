import SelmerRank.CubicChartDiscriminant
import SelmerRank.QuadricChartLinear

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def cubicLinearForms (g : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) : MvPolynomial (Fin 3) R :=
  ∑ j,C (g i j)*X j

def cubicLinearSubstitution (g : Matrix (Fin 3) (Fin 3) R) :
    MvPolynomial (Fin 3) R→ₐ[R] MvPolynomial (Fin 3) R :=
  bind₁ (cubicLinearForms g)

theorem cubicLinearSubstitution_homogeneous (g : Matrix (Fin 3) (Fin 3) R)
    {f : MvPolynomial (Fin 3) R} {d : ℕ} (hf : f.IsHomogeneous d) :
    (cubicLinearSubstitution g f).IsHomogeneous d := by
  unfold cubicLinearSubstitution bind₁
  have hg (i : Fin 3) : (cubicLinearForms g i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun _ _=>isHomogeneous_C_mul_X _ _
  simpa only [one_mul] using hf.aeval (cubicLinearForms g) hg

theorem cubicLinearSubstitution_one (f : MvPolynomial (Fin 3) R) :
    cubicLinearSubstitution 1 f=f := by
  have h (i : Fin 3) : cubicLinearForms (1:Matrix (Fin 3) (Fin 3) R) i=X i := by
    unfold cubicLinearForms
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  unfold cubicLinearSubstitution
  rw [show cubicLinearForms (1:Matrix (Fin 3) (Fin 3) R)=X from funext h,bind₁_X_left,AlgHom.id_apply]

theorem cubicLinearSubstitution_mul (g h : Matrix (Fin 3) (Fin 3) R)
    (f : MvPolynomial (Fin 3) R) :
    cubicLinearSubstitution h (cubicLinearSubstitution g f)=cubicLinearSubstitution (g*h) f := by
  unfold cubicLinearSubstitution
  rw [bind₁_bind₁]
  have he : (fun i=>bind₁ (cubicLinearForms h) (cubicLinearForms g i))=cubicLinearForms (g*h) := by
    funext i
    unfold cubicLinearForms
    simp only [map_sum,map_mul,bind₁_C_right,bind₁_X_right,Finset.mul_sum,Matrix.mul_apply,map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]

theorem cubicLinearSubstitution_map (φ : R→+*S) (g : Matrix (Fin 3) (Fin 3) R)
    (f : MvPolynomial (Fin 3) R) :
    map φ (cubicLinearSubstitution g f)=cubicLinearSubstitution (g.map φ) (map φ f) := by
  unfold cubicLinearSubstitution
  rw [map_bind₁]
  have he : (fun i=>map φ (cubicLinearForms g i))=cubicLinearForms (g.map φ) := by
    funext i
    simp [cubicLinearForms,Matrix.map_apply]
  rw [he]

theorem cubicHomogeneous_reconstruct (f : MvPolynomial (Fin 3) R) (hf : f.IsHomogeneous 3) :
    ternaryCubicOfCoeffs (fun i=>f.coeff (cubicCoefficientMonomial i))=f := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree=3
  · obtain ⟨i,rfl⟩ := cubicCoefficientMonomial_complete m hm
    exact ternaryCubicOfCoeffs_coeff _ i
  · rw [(ternaryCubicOfCoeffs_homogeneous _).coeff_eq_zero hm,hf.coeff_eq_zero hm]

theorem cubicOfCoeffs_single (j : Fin 10) :
    ternaryCubicOfCoeffs (Pi.single j (1:R))=monomial (cubicCoefficientMonomial j) 1 := by
  rw [ternaryCubicOfCoeffs_sum,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The actual polynomial substitution representation in the ten
coefficient coordinates, valid over every commutative ring. -/
def cubicActionMatrix (g : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 10) (Fin 10) R :=
  fun i j=>(cubicLinearSubstitution g (monomial (cubicCoefficientMonomial j) 1)).coeff
    (cubicCoefficientMonomial i)

theorem cubicActionMatrix_mulVec (g : Matrix (Fin 3) (Fin 3) R) (a : Fin 10→R) (i : Fin 10) :
    (cubicActionMatrix g *ᵥ a) i=
      (cubicLinearSubstitution g (ternaryCubicOfCoeffs a)).coeff (cubicCoefficientMonomial i) := by
  rw [ternaryCubicOfCoeffs_sum,map_sum,coeff_sum]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  have h : monomial (cubicCoefficientMonomial j) (a j)=
      C (a j)*monomial (cubicCoefficientMonomial j) (1:R) := by rw [C_mul_monomial,mul_one]
  rw [h,map_mul,show cubicLinearSubstitution g (C (a j))=C (a j) by
    exact bind₁_C_right _ _,coeff_C_mul,mul_comm]
  rfl

theorem cubicActionMatrix_reconstruct (g : Matrix (Fin 3) (Fin 3) R) (a : Fin 10→R) :
    ternaryCubicOfCoeffs (cubicActionMatrix g *ᵥ a)=cubicLinearSubstitution g (ternaryCubicOfCoeffs a) := by
  rw [show cubicActionMatrix g *ᵥ a=fun i=>(cubicLinearSubstitution g (ternaryCubicOfCoeffs a)).coeff
    (cubicCoefficientMonomial i) from funext (cubicActionMatrix_mulVec g a)]
  exact cubicHomogeneous_reconstruct _ (cubicLinearSubstitution_homogeneous g (ternaryCubicOfCoeffs_homogeneous a))

theorem cubicActionMatrix_map (φ : R→+*S) (g : Matrix (Fin 3) (Fin 3) R) :
    (cubicActionMatrix g).map φ=cubicActionMatrix (g.map φ) := by
  ext i j
  change φ ((cubicLinearSubstitution g (monomial (cubicCoefficientMonomial j) 1)).coeff
    (cubicCoefficientMonomial i))=_
  rw [←coeff_map,cubicLinearSubstitution_map,map_monomial,map_one]
  rfl

theorem cubicActionMatrix_mul (g h : Matrix (Fin 3) (Fin 3) R) :
    cubicActionMatrix h*cubicActionMatrix g=cubicActionMatrix (g*h) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [←mulVec_mulVec]
  funext i
  rw [cubicActionMatrix_mulVec,cubicActionMatrix_reconstruct,cubicLinearSubstitution_mul,
    cubicActionMatrix_mulVec]

theorem cubicActionMatrix_one : cubicActionMatrix (1:Matrix (Fin 3) (Fin 3) R)=1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  funext i
  rw [cubicActionMatrix_mulVec,cubicLinearSubstitution_one,ternaryCubicOfCoeffs_coeff,one_mulVec]

theorem cubicSLChart_action_matrix (a : Fin 10→R) (t : Fin 8→R) :
    (fun i=>eval t (cubicSLChart a i))=
      cubicActionMatrix (slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))) *ᵥ a := by
  funext i
  rw [cubicActionMatrix_mulVec]
  have he := cubicSLChart_map (RingHom.id R) a t i
  rw [MvPolynomial.map_id] at he
  exact he

end SelmerRank
