import SelmerRank.PrimaryTowerEmbedding
import Mathlib.Algebra.Category.Grp.Injective

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable (p : ℕ) [Fact p.Prime]

instance padicDivisible_divisible : DivisibleBy (PadicDivisible p) ℤ where
  div x n := if n = 0 then 0 else QuotientAddGroup.mk' _ (x.out/(n:ℚ_[p]))
  div_zero x := by simp
  div_cancel := by
    intro n x hn
    rw [ite_eq_right hn,← map_zsmul,zsmul_eq_mul,← mul_div_assoc,mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
    exact Quotient.out_eq x

variable {G D : Type} [AddCommGroup G] [AddCommGroup D]

/-- A retraction of an embedded additive group gives an explicit splitting. -/
def addEquivProdKer (f : D →+ G) (r : G →+ D) (hr : r.comp f = AddMonoidHom.id D) :
    G ≃+ D × r.ker where
  toFun x := (r x,⟨x-f (r x),by
    change r (x-f (r x)) = 0
    rw [map_sub,show r (f (r x)) = r x from DFunLike.congr_fun hr (r x),sub_self]⟩)
  invFun x := f x.1+x.2.val
  left_inv x := by
    change f (r x)+(x-f (r x)) = x
    abel
  right_inv x := by
    have hx : r x.2.val = 0 := x.2.property
    have hrf : r (f x.1) = x.1 := DFunLike.congr_fun hr x.1
    have he : r (f x.1+x.2.val) = x.1 := by rw [map_add,hrf,hx,add_zero]
    exact Prod.ext he (Subtype.ext (by change f x.1+x.2.val-f (r (f x.1+x.2.val)) = x.2.val; rw [he]; abel))
  map_add' x y := by
    apply Prod.ext
    · exact map_add r x y
    · apply Subtype.ext
      change x+y-f (r (x+y)) = (x-f (r x))+(y-f (r y))
      rw [map_add,map_add]
      abel

theorem split_divisible_embedding (f : D →+ G) (hf : Function.Injective f) [DivisibleBy D ℤ] :
    ∃ r : G →+ D, r.comp f = AddMonoidHom.id D :=
  (Module.Baer.of_divisible D).extension_property_addMonoidHom f hf (AddMonoidHom.id D)

theorem padicSplit_nonbounded (p : ℕ) [Fact p.Prime]
    [Finite (killedSubgroup G p)]
    (hprimary : ∀ x : G, ∃ a, p^a • x = 0)
    (hunbounded : ∀ a : ℕ, ∃ x : G, p^a • x ≠ 0) :
    ∃ r : G →+ PadicDivisible p, Nonempty (G ≃+ PadicDivisible p × r.ker) := by
  obtain ⟨T⟩ := primeTower_exists p hprimary hunbounded
  let f := primeTowerPadicHom T
  obtain ⟨r,hr⟩ := split_divisible_embedding f (primeTowerPadicHom_injective T)
  exact ⟨r,⟨addEquivProdKer f r hr⟩⟩

theorem killed_card_split (p : ℕ) [Fact p.Prime] (r : G →+ PadicDivisible p)
    (e : G ≃+ (PadicDivisible p × r.ker)) :
    Nat.card (killedSubgroup G p) = p * Nat.card (killedSubgroup r.ker p) := by
  rw [Nat.card_congr (killedEquiv e p),Nat.card_congr (killedProdEquiv _ _ _),Nat.card_prod]
  have h := padicTorsion_card p 1
  rw [pow_one] at h
  rw [h]

def addEquivZeroProduct (D G : Type) [AddCommGroup D] [AddCommGroup G] :
    G ≃+ (Fin 0 → D) × G where
  toFun x := (0,x)
  invFun x := x.2
  left_inv x := rfl
  right_inv x := Prod.ext (funext fun i => Fin.elim0 i) rfl
  map_add' x y := by simp

def addEquivSuccProduct (D A : Type) [AddCommGroup D] [AddCommGroup A] (d : ℕ) :
    D × ((Fin d → D) × A) ≃+ (Fin (d+1) → D) × A where
  toFun x := (Fin.cons x.1 x.2.1,x.2.2)
  invFun x := (x.1 0,Fin.tail x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · rfl

end SelmerRank
