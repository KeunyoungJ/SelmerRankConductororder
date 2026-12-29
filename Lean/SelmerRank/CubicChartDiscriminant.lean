import SelmerRank.CubicWeierstrassTangent
import SelmerRank.TernaryCubicLocalCoset
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem cubicSLChart_eval_map (φ : R→+*S) (a : Fin 10→R) (t : Fin 8→R) (i : Fin 10) :
    φ (eval t (cubicSLChart a i))=
      eval (fun j=>φ (t j)) (cubicSLChart (fun j=>φ (a j)) i) := by
  rw [MvPolynomial.map_eval,cubicSLChart_coeff_map]
  rfl

theorem cubicSLChart_zero_eval {F : Type} [Field F] (a : Fin 10→F) (i : Fin 10) :
    eval 0 (cubicSLChart a i)=a i := by
  have h := cubicSLChart_action (RingHom.id F) a 0 i
  rw [MvPolynomial.map_id] at h
  change eval 0 (cubicSLChart a i)=
    ((TernaryCubic.ofCoordinates a).transform (slChart _ (fun _=>0))).coordinates i at h
  rw [slChart_zero,TernaryCubic.transform_one,TernaryCubic.coordinates_ofCoordinates] at h
  exact h

variable {K : Type} [Field K] [NumberField K]

theorem cubicSLChart_discriminant_local (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→LocalField v) (t : Fin 8→LocalField v) :
    ternaryCubicDiscriminant (fun i=>eval t (cubicSLChart a i))=ternaryCubicDiscriminant a := by
  let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
  have he : (fun i=>eval t (cubicSLChart a i))=((TernaryCubic.ofCoordinates a).transform g).coordinates := by
    funext i
    have h := cubicSLChart_action (RingHom.id (LocalField v)) a t i
    simpa only [MvPolynomial.map_id,RingHom.id_apply] using h
  have h := hInv (TernaryCubic.ofCoordinates a) g (by rw [slChart_det]; exact one_ne_zero)
  change ternaryCubicDiscriminant ((TernaryCubic.ofCoordinates a).transform g).coordinates=
    ternaryCubicDiscriminant (TernaryCubic.ofCoordinates a).coordinates at h
  rw [TernaryCubic.coordinates_ofCoordinates] at h
  rw [he,h]

/-- The previously used published local discriminant identity implies
the integral chart polynomial identity in every coefficient ring. -/
theorem cubicSLChart_discriminant_invariant (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (a : Fin 10→R) (t : Fin 8→R) :
    ternaryCubicDiscriminant (fun i=>eval t (cubicSLChart a i))=ternaryCubicDiscriminant a := by
  let U := MvPolynomial (Fin 8⊕Fin 10) ℤ
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let x : Fin 10→U := fun i=>X (Sum.inr i)
  let s : Fin 8→U := fun i=>X (Sum.inl i)
  let P : U := ternaryCubicDiscriminant (fun i=>eval s (cubicSLChart x i))-ternaryCubicDiscriminant x
  let φ := Int.castRingHom F
  have hP : map φ P=0 := by
    apply MvPolynomial.funext
    intro y
    rw [eval_map,map_zero]
    change eval₂Hom φ y P=0
    let ψ := eval₂Hom φ y
    change ψ P=0
    dsimp [P]
    rw [map_sub,ternaryCubicDiscriminant_map,ternaryCubicDiscriminant_map,sub_eq_zero]
    simp_rw [cubicSLChart_eval_map]
    exact cubicSLChart_discriminant_local v hInv _ _
  have hzero : P=0 := (MvPolynomial.map_injective φ Int.cast_injective) (hP.trans (map_zero _).symm)
  let ψ := eval₂Hom (Int.castRingHom R) (Sum.elim t a)
  have hψx : (fun i=>ψ (x i))=a := funext fun i=>eval₂Hom_X' _ _ _
  have hψs : (fun i=>ψ (s i))=t := funext fun i=>eval₂Hom_X' _ _ _
  have hh := congrArg ψ hzero
  change ψ P=ψ 0 at hh
  dsimp [P] at hh
  rw [map_zero,map_sub,ternaryCubicDiscriminant_map,ternaryCubicDiscriminant_map,sub_eq_zero] at hh
  simp_rw [cubicSLChart_eval_map,hψx,hψs] at hh
  exact hh

end SelmerRank
