import SelmerRank.QuadraticH1Splitting
import SelmerRank.QuadraticGaloisCharacter

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ)

def galoisEndAction : GaloisAut K →* AddMonoid.End (GeometricPoints W) where
  toFun := galoisPointMap W
  map_one' := AddMonoidHom.ext (galoisPointMap_one W)
  map_mul' σ τ := AddMonoidHom.ext (galoisPointMap_mul W σ τ)

theorem galoisEndAction_apply (σ : GaloisAut K) (P : GeometricPoints W) :
    galoisEndAction W σ P = galoisPointMap W σ P := rfl

theorem galoisEndAction_locallyConstant (P : GeometricPoints W) :
    IsLocallyConstant (fun σ => galoisEndAction W σ P) :=
  galoisPointMap_locallyConstant W P

def galoisContinuousCocycleEquiv : TorsionCocycle W m ≃+
    continuousTorsionCocycles (galoisEndAction W) m where
  toFun c := ⟨c.val,c.locallyConstant,c.torsion,c.cocycle⟩
  invFun c := ⟨c.val,c.property.1,c.property.2.1,c.property.2.2⟩
  left_inv c := by cases c; rfl
  right_inv c := by cases c; rfl
  map_add' _ _ := rfl

def galoisContinuousH1Hom : TorsionH1 W m →+
    continuousTorsionH1 (galoisEndAction W) m (galoisEndAction_locallyConstant W) where
  toFun := Quotient.lift (fun c => continuousTorsionClass _ _ _ (galoisContinuousCocycleEquiv W m c)) (by
    rintro a b ⟨P,hP,h⟩
    apply continuousTorsionClass_eq _ _ _ _ _ ⟨P,hP⟩
    intro g
    change a.val g = b.val g + galoisPointMap W g P-P
    rw [h g,coboundary]
    abel)
  map_zero' := rfl
  map_add' a b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        change continuousTorsionClass _ _ _ (galoisContinuousCocycleEquiv W m (a+b)) =
          continuousTorsionClass _ _ _ (galoisContinuousCocycleEquiv W m a) +
          continuousTorsionClass _ _ _ (galoisContinuousCocycleEquiv W m b)
        rw [map_add,map_add]

def galoisContinuousH1Inv :
    continuousTorsionH1 (galoisEndAction W) m (galoisEndAction_locallyConstant W) →+
    TorsionH1 W m :=
  QuotientAddGroup.lift _ ((torsionCocycleCon W m).mk'.comp (galoisContinuousCocycleEquiv W m).symm.toAddMonoidHom) (by
    rintro _ ⟨P,rfl⟩
    change cocycleClass ((galoisContinuousCocycleEquiv W m).symm
      (continuousTorsionCoboundary (galoisEndAction W) m (galoisEndAction_locallyConstant W) P)) = 0
    apply (cocycleClass_eq_zero _).mpr
    exact ⟨P,P.property,fun _ => rfl⟩)

def galoisContinuousH1Equiv : TorsionH1 W m ≃+
    continuousTorsionH1 (galoisEndAction W) m (galoisEndAction_locallyConstant W) where
  toFun := galoisContinuousH1Hom W m
  invFun := galoisContinuousH1Inv W m
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ c => rfl
  right_inv x := by
    obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective _ _ _ x
    rfl
  map_add' := map_add (galoisContinuousH1Hom W m)

end SelmerRank
