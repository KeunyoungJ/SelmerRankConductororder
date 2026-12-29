import SelmerRank.HigherArchTorusChart
import SelmerRank.HigherArchTangent

/-! Actual input coordinates of the determinant and central torus
chart, with a strict derivative at the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherWeilDerivative HigherWeilJet

structure TorusFormula (d m n : ℕ) where
  index : Axis d ≃ Block m n
  A : {R : Type} → [CommRing R] → (Fin d → R) → Matrix (Fin m) (Fin m) R
  B : {R : Type} → [CommRing R] → (Fin d → R) → Matrix (Fin n) (Fin n) R
  den : {R : Type} → [CommRing R] → (Fin d → R) → R
  den_map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin d → R),
    f (den t) = den (f ∘ t)
  den_zero : ∀ {R : Type} [CommRing R], den (0 : Fin d → R) = 1
  A_map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin d → R),
    (A t).map f = A (f ∘ t)
  B_map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin d → R),
    (B t).map f = B (f ∘ t)

variable {d m n : ℕ} {F : Type} [NontriviallyNormedField F]
namespace TorusFormula
variable (P : TorusFormula d m n)

def chart (x : Axis d → F) : Axis d → F :=
  let t := x ∘ Sum.inl
  torusCoord P.index (x (.inr 0) * (P.den t)⁻¹) (x (.inr 1)) ((x (.inr 1))⁻¹ ^ 2)
    (P.A t) (P.B t)

theorem derivative : ∃ L : (Axis d → F) →L[F] (Axis d → F),
    HasStrictFDerivAt P.chart L (torusBase d) ∧ ∀ u : Axis d → F,
      let t := fun i => (inr (u (.inl i)) : TrivSqZeroExt F F)
      L u = fun i => (torusCoord P.index
        (dualOne (u (.inr 0)) * (1 - inr (P.den t).snd))
        (dualOne (u (.inr 1))) (dualOne (-2*u (.inr 1))) (P.A t) (P.B t) i).snd := by
  let z := torusBase (F:=F) d
  let t := fun i : Fin d => coordinate z (Sum.inl i)
  let a := coordinate z (.inr 0)
  let b := coordinate z (.inr 1)
  have he : value z (P.den t) = 1 := by
    rw [P.den_map,show value z ∘ t = 0 by rfl,P.den_zero]
  have hb : value z b = 1 := rfl
  let y := torusCoord P.index (a * reciprocal (P.den t) (he.trans_ne one_ne_zero)) b
    (reciprocal b (hb.trans_ne one_ne_zero) ^ 2) (P.A t) (P.B t)
  obtain ⟨L,hL,h⟩ := HigherWeilJet.derivative y
  refine ⟨L,?_,?_⟩
  · have hc : (fun x i => value x (y i)) = P.chart := by
      funext x
      change value x ∘ y = _
      unfold y
      rw [torusCoord_map,map_mul,map_pow,value_reciprocal,value_reciprocal,P.den_map,P.A_map,P.B_map]
      rfl
    exact hc ▸ hL
  · intro u
    funext i
    rw [h]
    change ((dual u ∘ y) i).snd = _
    unfold y
    rw [torusCoord_map,map_mul,map_pow,dual_reciprocal_one _ he,dual_reciprocal_one _ hb,
      P.den_map,P.A_map,P.B_map]
    have h₂ : (1 - inr (dual u b).snd)^2 = dualOne (-2*u (.inr 1)) := by
      rw [sq]
      apply TrivSqZeroExt.ext
      · simp [dualOne]
      · rw [TrivSqZeroExt.snd_mul]
        simp [dualOne,smul_eq_mul]
        change -u (.inr 1) + -u (.inr 1) = _
        ring
    rw [h₂]
    rfl

end TorusFormula

theorem tangent_cast {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (e : Axis d ≃ Block m n)
    (a b : R) (X : Matrix (Fin m) (Fin m) R) (Y : Matrix (Fin n) (Fin n) R)
    (hm : 0 < m) :
    f ∘ packBlock e (X + a • Matrix.single ⟨0,hm⟩ ⟨0,hm⟩ 1 + b • ((-2 : R) • 1)) (Y + b • 1) =
      packBlock e (X.map f + (f a) • Matrix.single ⟨0,hm⟩ ⟨0,hm⟩ 1 + (f b) • ((-2 : S) • 1))
        (Y.map f + (f b) • 1) := by
  funext i
  simp only [Function.comp_apply,packBlock]
  cases e i <;> simp [Matrix.single_apply,Matrix.one_apply,apply_ite f,map_ofNat]

theorem packed_surjective {R : Type} [CommRing R] (e : Axis d ≃ Block m n)
    (D : (Axis d → R) → Matrix (Fin m) (Fin m) R × Matrix (Fin n) (Fin n) R)
    (hD : Function.Surjective D) :
    Function.Surjective (fun x => packBlock e (D x).1 (D x).2) :=
  (packBlock_surjective e).comp hD


def torusFour : TorusFormula 18 2 4 where
  index := Fintype.equivOfCardEq (by simp [Axis,Block])
  A := @QuadricIntegralChart.A
  B := @QuadricIntegralChart.B
  den := @QuadricWeilOperator.den
  A_map := @QuadricIntegralChart.A_map
  B_map := @QuadricIntegralChart.B_map
  den_map := @QuadricWeilOperator.den_map
  den_zero := @QuadricWeilOperator.den_zero

def torusFive : TorusFormula 48 5 5 where
  index := Fintype.equivOfCardEq (by simp [Axis,Block])
  A := @PfaffianIntegralChart.A
  B := @PfaffianIntegralChart.B
  den := @PfaffianWeilOperator.den
  A_map := @PfaffianIntegralChart.A_map
  B_map := @PfaffianIntegralChart.B_map
  den_map := @PfaffianWeilOperator.den_map
  den_zero := @PfaffianWeilOperator.den_zero

open QuadricIntegralChart QuadricWeilOperator QuadricWeilTangent in
theorem torus_derivative_four : ∃ L : (Axis 18 → F) →L[F] (Axis 18 → F),
    HasStrictFDerivAt torusFour.chart L (torusBase 18) ∧
      ∀ u, L u = packBlock torusFour.index (torusTangentFour u).1 (torusTangentFour u).2 := by
  obtain ⟨L,hL,h⟩ := torusFour.derivative (F:=F)
  refine ⟨L,hL,fun u => ?_⟩
  let t := u ∘ Sum.inl
  have hm : (diagonal (fun i : Fin 2 => if i.val = 0 then dualOne (u (.inr 0)) else 1) *
      left (1 - inr (den (infinitesimal t)).snd) (infinitesimal t)) =
      diagonal (fun i : Fin 2 => if i.val = 0 then
        dualOne (u (.inr 0)) * (1 - inr (den (infinitesimal t)).snd) else 1) * A (infinitesimal t) := by
    rw [left,←Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
    apply congrArg (fun M => M * A (infinitesimal t))
    apply congrArg diagonal
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [h]
  change (fun i => (torusCoord torusFour.index
    (dualOne (u (.inr 0)) * (1 - inr (den (infinitesimal t)).snd))
    (dualOne (u (.inr 1))) (dualOne (-2*u (.inr 1))) (A (infinitesimal t)) (B (infinitesimal t)) i).snd) = _
  unfold torusCoord
  rw [←hm,left_dual,right_dual]
  have hdual := torusCoord_dual torusFour.index (u (.inr 0)) (u (.inr 1)) (slice (tangent t)).1 (slice (tangent t)).2 (by decide)
  refine hdual.trans ?_
  simp only [torusTangentFour,center,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]
  rfl

open PfaffianIntegralChart PfaffianWeilOperator PfaffianWeilTangent in
theorem torus_derivative_five : ∃ L : (Axis 48 → F) →L[F] (Axis 48 → F),
    HasStrictFDerivAt torusFive.chart L (torusBase 48) ∧
      ∀ u, L u = packBlock torusFive.index (torusTangentFive u).1 (torusTangentFive u).2 := by
  obtain ⟨L,hL,h⟩ := torusFive.derivative (F:=F)
  refine ⟨L,hL,fun u => ?_⟩
  let t := u ∘ Sum.inl
  have hm : (diagonal (fun i : Fin 5 => if i.val = 0 then dualOne (u (.inr 0)) else 1) *
      left (1 - inr (den (infinitesimal t)).snd) (infinitesimal t)) =
      diagonal (fun i : Fin 5 => if i.val = 0 then
        dualOne (u (.inr 0)) * (1 - inr (den (infinitesimal t)).snd) else 1) * A (infinitesimal t) := by
    rw [left,←Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
    apply congrArg (fun M => M * A (infinitesimal t))
    apply congrArg diagonal
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [h]
  change (fun i => (torusCoord torusFive.index
    (dualOne (u (.inr 0)) * (1 - inr (den (infinitesimal t)).snd))
    (dualOne (u (.inr 1))) (dualOne (-2*u (.inr 1))) (A (infinitesimal t)) (B (infinitesimal t)) i).snd) = _
  unfold torusCoord
  rw [←hm,left_dual,right_dual]
  have hdual := torusCoord_dual torusFive.index (u (.inr 0)) (u (.inr 1)) (slice (tangent t)).1 (slice (tangent t)).2 (by decide)
  refine hdual.trans ?_
  simp only [torusTangentFive,center,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]
  rfl



open QuadricIntegralChart QuadricWeilTangent in
theorem torus_jac_four [CharZero F] :
    ∃ L : (Axis 18 → F) →L[F] (Axis 18 → F),
      HasStrictFDerivAt torusFour.chart L (torusBase 18) ∧
      L.det = ((integerColumns (fun x => packBlock torusFour.index
        (torusTangentFour x).1 (torusTangentFour x).2)).det : F) ∧
      IsUnit (integerColumns (fun x => packBlock torusFour.index
        (torusTangentFour x).1 (torusTangentFour x).2)).det := by
  obtain ⟨L,hL,h⟩ := torus_derivative_four (F:=F)
  refine ⟨L,hL,unit_det _ (packed_surjective torusFour.index _ torus_tangent_four) L ?_⟩
  intro u
  rw [h]
  let f := Int.castRingHom F
  let t := u ∘ Sum.inl
  have hs : (slice (tangent t)).1.map f = (slice (tangent (f ∘ t))).1 ∧
      (slice (tangent t)).2.map f = (slice (tangent (f ∘ t))).2 := by
    have h₁ := (tangent_map f t).1
    have h₂ := (tangent_map f t).2
    have h₃ : f (mark (tangent t)) = mark (tangent (f ∘ t)) := congrArg (fun X => X 0 0) h₂
    constructor <;> ext i j <;>
      simp [slice_apply,pivot,Matrix.single_apply,←h₁,←h₂,←h₃]
  simp only [torusTangentFour,center,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]
  have he := tangent_cast f torusFour.index (u (.inr 0)) (u (.inr 1)) (slice (tangent t)).1
    (slice (tangent t)).2 (by decide)
  rw [hs.1,hs.2] at he
  exact he.symm

open PfaffianIntegralChart PfaffianWeilTangent in
theorem torus_jac_five [CharZero F] :
    ∃ L : (Axis 48 → F) →L[F] (Axis 48 → F),
      HasStrictFDerivAt torusFive.chart L (torusBase 48) ∧
      L.det = ((integerColumns (fun x => packBlock torusFive.index
        (torusTangentFive x).1 (torusTangentFive x).2)).det : F) ∧
      IsUnit (integerColumns (fun x => packBlock torusFive.index
        (torusTangentFive x).1 (torusTangentFive x).2)).det := by
  obtain ⟨L,hL,h⟩ := torus_derivative_five (F:=F)
  refine ⟨L,hL,unit_det _ (packed_surjective torusFive.index _ torus_tangent_five) L ?_⟩
  intro u
  rw [h]
  let f := Int.castRingHom F
  let t := u ∘ Sum.inl
  have hs : (slice (tangent t)).1.map f = (slice (tangent (f ∘ t))).1 ∧
      (slice (tangent t)).2.map f = (slice (tangent (f ∘ t))).2 := by
    have h₁ := (tangent_map f t).1
    have h₂ := (tangent_map f t).2
    have h₃ : f (mark (tangent t)) = mark (tangent (f ∘ t)) := congrArg (fun X => X 0 0) h₂
    constructor <;> ext i j <;>
      simp [slice_apply,pivot,Matrix.single_apply,←h₁,←h₂,←h₃]
  simp only [torusTangentFive,center,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero]
  have he := tangent_cast f torusFive.index (u (.inr 0)) (u (.inr 1)) (slice (tangent t)).1
    (slice (tangent t)).2 (by decide)
  rw [hs.1,hs.2] at he
  exact he.symm


end SelmerRank.HigherSiegel
