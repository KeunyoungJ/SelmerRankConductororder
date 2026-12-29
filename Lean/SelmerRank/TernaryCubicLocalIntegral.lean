import SelmerRank.TernaryCubicCoordinates
import SelmerRank.LocalMatrixCartan
import SelmerRank.TernaryCubicDiscriminantVanishing

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem ternaryCubicOfCoeffs_map (φ : R→+*S) (a : Fin 10→R) :
    MvPolynomial.map φ (ternaryCubicOfCoeffs a)=ternaryCubicOfCoeffs (fun i=>φ (a i)) := by
  simp [ternaryCubicOfCoeffs]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def TernaryCubic.IsLocalIntegral (f : TernaryCubic (LocalField v)) : Prop :=
  ∀ i,localValuation v (f.coordinates i)≤1

def TernaryCubic.localIntegralCoeffs (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) :
    Fin 10→LocalIntegers v := fun i=>⟨f.coordinates i,hf i⟩

theorem TernaryCubic.localIntegralCoeffs_map (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) :
    MvPolynomial.map (LocalIntegers v).subtype
      (ternaryCubicOfCoeffs (f.localIntegralCoeffs v hf))=f.val := by
  rw [ternaryCubicOfCoeffs_map]
  change (TernaryCubic.ofCoordinates f.coordinates).val=f.val
  rw [TernaryCubic.ofCoordinates_coordinates]

def TernaryCubic.discriminant (f : TernaryCubic (LocalField v)) : LocalField v :=
  ternaryCubicDiscriminant f.coordinates

theorem TernaryCubic.localIntegralDiscriminant_map (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) :
    (↑(ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)):LocalField v)=f.discriminant v := by
  change (LocalIntegers v).subtype (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))=_
  rw [ternaryCubicDiscriminant_map]
  rfl

theorem TernaryCubic.transform_localGL_integral (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : localGL v g) :
    (f.transform g).IsLocalIntegral v := by
  let φ := (LocalIntegers v).subtype
  let p := ternaryCubicOfCoeffs (f.localIntegralCoeffs v hf)
  let G := localGL_lift v g hg
  let d : LocalIntegers v := ⟨g.det⁻¹,by change localValuation v g.det⁻¹≤1; rw [map_inv₀,hg.2,inv_one]⟩
  let L (i : Fin 3) : MvPolynomial (Fin 3) (LocalIntegers v) := ∑ j,C (G i j)*X j
  let q := C d*bind₁ L p
  have hL (i : Fin 3) : MvPolynomial.map φ (L i)=matrixLinearForms g i := by
    simp [L,G,localGL_lift,matrixLinearForms,φ]
  have hq : MvPolynomial.map φ q=(f.transform g).val := by
    dsimp only [q]
    rw [map_mul,MvPolynomial.map_C,MvPolynomial.map_bind₁]
    simp_rw [hL]
    rw [show MvPolynomial.map φ p=f.val from f.localIntegralCoeffs_map v hf]
    rfl
  intro i
  unfold TernaryCubic.coordinates
  rw [← hq,MvPolynomial.coeff_map]
  exact (q.coeff (cubicCoefficientMonomial i)).property

theorem TernaryCubic.transform_localGL_integral_iff (f : TernaryCubic (LocalField v))
    (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : localGL v g) :
    (f.transform g).IsLocalIntegral v ↔ f.IsLocalIntegral v := by
  constructor
  · intro h
    have hh := (f.transform g).transform_localGL_integral v h g⁻¹ (localGL_inv v hg)
    rwa [TernaryCubic.transform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg)),
      TernaryCubic.transform_one] at hh
  · exact fun h=>f.transform_localGL_integral v h g hg

end SelmerRank
