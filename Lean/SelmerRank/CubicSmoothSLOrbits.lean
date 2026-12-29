import SelmerRank.CubicSmoothIntegralOrbits

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F]

theorem cubicActionMatrix_det_one_transform (a : Fin 10→F) (g : Matrix (Fin 3) (Fin 3) F)
    (hg : g.det=1) :
    cubicActionMatrix g *ᵥ a=((TernaryCubic.ofCoordinates a).transform g).coordinates := by
  funext i
  rw [cubicActionMatrix_mulVec]
  change (cubicLinearSubstitution g (ternaryCubicOfCoeffs a)).coeff (cubicCoefficientMonomial i)=
    (C g.det⁻¹*matrixSubstitution g (ternaryCubicOfCoeffs a)).coeff (cubicCoefficientMonomial i)
  rw [hg,inv_one,map_one,one_mul]
  rfl

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def cubicIntegralSLOrbit (a b : Fin 10→LocalIntegers v) : Prop :=
  ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v),
    localGL v g ∧ g.det=1 ∧ cubicActionMatrix g *ᵥ ((LocalIntegers v).subtype ∘ a)=
      (LocalIntegers v).subtype ∘ b

theorem cubicChartStep_integralSLOrbit {a b : Fin 10→LocalIntegers v}
    (he : cubicChartStep a b) : cubicIntegralSLOrbit v a b := by
  obtain ⟨t,rfl⟩ := he
  let φ := (LocalIntegers v).subtype
  let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
  have hg : g.det=1 := slChart_det _ _
  refine ⟨g.map φ,localGL_of_integral v g (hg ▸ isUnit_one),?_,?_⟩
  · change (φ.mapMatrix g).det=1
    rw [←φ.map_det,hg,map_one]
  · funext i
    rw [←cubicActionMatrix_map,←φ.map_mulVec]
    exact congrArg φ (congrFun (cubicSLChart_action_matrix a t).symm i)

theorem cubicIntegralSLOrbit_refl (a : Fin 10→LocalIntegers v) : cubicIntegralSLOrbit v a a := by
  refine ⟨1,localGL_one v,det_one,?_⟩
  rw [cubicActionMatrix_one,one_mulVec]

theorem cubicIntegralSLOrbit_symm {a b : Fin 10→LocalIntegers v}
    (he : cubicIntegralSLOrbit v a b) : cubicIntegralSLOrbit v b a := by
  obtain ⟨g,hg,hgd,he⟩ := he
  have hug : IsUnit g.det := hgd ▸ isUnit_one
  have hgi : g*g⁻¹=1 := Matrix.mul_nonsing_inv _ hug
  refine ⟨g⁻¹,localGL_inv v hg,?_,?_⟩
  · have hd := congrArg Matrix.det hgi
    rw [det_mul,hgd,one_mul,det_one] at hd
    exact hd
  · rw [←he,mulVec_mulVec,cubicActionMatrix_mul,hgi,cubicActionMatrix_one,one_mulVec]

theorem cubicIntegralSLOrbit_trans {a b c : Fin 10→LocalIntegers v}
    (he : cubicIntegralSLOrbit v a b) (he' : cubicIntegralSLOrbit v b c) : cubicIntegralSLOrbit v a c := by
  obtain ⟨g,hg,hgd,he⟩ := he
  obtain ⟨g',hg',hgd',he'⟩ := he'
  refine ⟨g*g',localGL_mul v hg hg',by rw [det_mul,hgd,hgd',one_mul],?_⟩
  rw [←cubicActionMatrix_mul,←mulVec_mulVec,he,he']

theorem cubicChartEquiv_integralSLOrbit {a b : Fin 10→LocalIntegers v}
    (he : Relation.EqvGen cubicChartStep a b) : cubicIntegralSLOrbit v a b := by
  induction he with
  | rel a b hr => exact cubicChartStep_integralSLOrbit v hr
  | refl a => exact cubicIntegralSLOrbit_refl v a
  | symm a b _ ih => exact cubicIntegralSLOrbit_symm v ih
  | trans a b c _ _ ih₁ ih₂ => exact cubicIntegralSLOrbit_trans v ih₁ ih₂

/-- Uniform count of distinct actual smooth integral determinant-one
cubic orbits at sufficiently large finite primes. -/
theorem cubic_smoothSLOrbit_count (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (2:LocalResidue w)≠0→(3:LocalResidue w)≠0→(1296:LocalResidue w)≠0→(46656:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ {O : Type} [Fintype O] (a : O→Fin 10→LocalIntegers w) (A B : LocalIntegers w),
      (∀ o,ternaryCubicExplicitInvariantPair.evalA (a o)=A ∧
        ternaryCubicExplicitInvariantPair.evalB (a o)=B) →
      (∀ o,ternaryCubicDeltaStarData.eval (IsLocalRing.residue (LocalIntegers w) ∘ a o)=0 ∧
        ¬ternaryCubicDeltaStarData.singular (IsLocalRing.residue (LocalIntegers w) ∘ a o)) →
      (∀ o o',o≠o'→¬cubicIntegralSLOrbit w (a o) (a o')) →
      Fintype.card O≤C := by
  obtain ⟨C,N,h⟩ := cubic_smoothIntegralOrbit_count v₀ hInv
  refine ⟨C,N,?_⟩
  intro w h₂ h₃ hA hB hq O _ a A B hI hs hd
  exact h w h₂ h₃ hA hB hq a A B hI hs
    (fun o o' hne he=>hd o o' hne (cubicChartEquiv_integralSLOrbit w he))

end SelmerRank
