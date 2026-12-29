import SelmerRank.ActualSelmerCorank

set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct

namespace SelmerRank
variable (p : ℕ) [Fact p.Prime]
variable {G H L : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]

def characterDualMap (f : G →+ H) :
    PadicCharacterDual p H →ₗ[ℤ_[p]] PadicCharacterDual p G where
  toFun h := h.comp f
  map_add' h h' := by rfl
  map_smul' a h := by rfl

theorem characterDualMap_id :
    characterDualMap p (AddMonoidHom.id G) = LinearMap.id := by
  ext h x
  rfl

theorem characterDualMap_comp (f : G →+ H) (g : H →+ L) :
    characterDualMap p (g.comp f) = (characterDualMap p f).comp (characterDualMap p g) := by
  ext h x
  rfl

theorem characterDualMap_nsmul (n : ℕ) :
    characterDualMap p (nsmulAddMonoidHom (α:=G) n) =
      (n:ℤ_[p]) • (LinearMap.id : PadicCharacterDual p G →ₗ[ℤ_[p]] PadicCharacterDual p G) := by
  ext h x
  change h (n • x) = (n:ℤ_[p]) • h x
  rw [map_nsmul,Nat.cast_smul_eq_nsmul]

def rationalCharacterDualMap (f : G →+ H) :
    (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p H) →ₗ[ℚ_[p]]
    (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) :=
  (characterDualMap p f).baseChange ℚ_[p]

theorem rationalCharacterDualMap_comp (f : G →+ H) (g : H →+ L) :
    rationalCharacterDualMap p (g.comp f) =
      (rationalCharacterDualMap p f).comp (rationalCharacterDualMap p g) := by
  unfold rationalCharacterDualMap
  rw [characterDualMap_comp,LinearMap.baseChange_comp]

theorem rationalCharacterDualMap_nsmul (n : ℕ) :
    rationalCharacterDualMap p (nsmulAddMonoidHom (α:=G) n) =
      (n:ℚ_[p]) • (LinearMap.id : (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) →ₗ[ℚ_[p]]
        (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G)) := by
  unfold rationalCharacterDualMap
  rw [characterDualMap_nsmul,LinearMap.baseChange_smul,LinearMap.baseChange_id]
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

theorem padicCorank_eq_of_composites (f : G →+ H) (g : H →+ G) (n : ℕ) (hn : n ≠ 0)
    (h₁ : g.comp f = nsmulAddMonoidHom n) (h₂ : f.comp g = nsmulAddMonoidHom n) :
    padicCorank p G = padicCorank p H := by
  let F := rationalCharacterDualMap p f
  let T := rationalCharacterDualMap p g
  have hF : F.comp T = (n:ℚ_[p]) • LinearMap.id := by
    unfold F T
    rw [← rationalCharacterDualMap_comp,h₁,rationalCharacterDualMap_nsmul]
  have hT : T.comp F = (n:ℚ_[p]) • LinearMap.id := by
    unfold F T
    rw [← rationalCharacterDualMap_comp,h₂,rationalCharacterDualMap_nsmul]
  have hn' : (n:ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  let e : (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p H) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) :=
    {toFun := F,invFun := fun x => (n:ℚ_[p])⁻¹ • T x
     map_add' := map_add F,map_smul' := map_smul F
     left_inv := fun x => by
       change (n:ℚ_[p])⁻¹ • T (F x) = x
       rw [← LinearMap.comp_apply,hT,LinearMap.smul_apply,LinearMap.id_apply,smul_smul,inv_mul_cancel₀ hn',one_smul]
     right_inv := fun x => by
       change F ((n:ℚ_[p])⁻¹ • T x) = x
       rw [map_smul,← LinearMap.comp_apply,hF,LinearMap.smul_apply,LinearMap.id_apply,smul_smul,inv_mul_cancel₀ hn',one_smul]}
  exact e.finrank_eq.symm

theorem padicCorank_prod (hG : Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G))
    (hH : Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p H)) :
    padicCorank p (G×H) = padicCorank p G + padicCorank p H := by
  let _ := hG
  let _ := hH
  let e := ((characterDualProd (G:=G) (H:=H) p).baseChange ℤ_[p] ℚ_[p] _ _).trans
    (TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p] (PadicCharacterDual p G) (PadicCharacterDual p H))
  unfold padicCorank
  rw [e.finrank_eq,Module.finrank_prod]

end SelmerRank
