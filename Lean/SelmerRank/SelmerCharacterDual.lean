import SelmerRank.PadicEndomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower

set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct

namespace SelmerRank
variable (p : ℕ) [Fact p.Prime]

abbrev PadicCharacterDual (G : Type) [AddCommGroup G] := G →+ PadicDivisible p

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def characterDualCongr (e : G ≃+ H) : PadicCharacterDual p G ≃ₗ[ℤ_[p]] PadicCharacterDual p H where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun f := f.comp e.toAddMonoidHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; rfl
  map_smul' a f := by ext x; rfl

def characterDualProd : PadicCharacterDual p (G×H) ≃ₗ[ℤ_[p]]
    PadicCharacterDual p G × PadicCharacterDual p H where
  toFun f := (f.comp (AddMonoidHom.inl G H),f.comp (AddMonoidHom.inr G H))
  invFun fg := {toFun := fun x => fg.1 x.1+fg.2 x.2
                map_zero' := by simp
                map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel}
  left_inv f := by
    ext x
    change f (x.1,0) + f (0,x.2) = f x
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  right_inv fg := by
    apply Prod.ext <;> ext x <;> simp
  map_add' f g := by rfl
  map_smul' a f := by rfl

def padicSingleHom (d : ℕ) (i : Fin d) : PadicDivisible p →+ (Fin d → PadicDivisible p) where
  toFun x := Pi.single i x
  map_zero' := Pi.single_zero _
  map_add' _ _ := Pi.single_add _ _ _

def characterDualPi (d : ℕ) : PadicCharacterDual p (Fin d → PadicDivisible p) ≃ₗ[ℤ_[p]]
    (Fin d → AddMonoid.End (PadicDivisible p)) where
  toFun f i := f.comp (padicSingleHom p d i)
  invFun F :=
    {toFun := fun x => ∑ i : Fin d, F i (x i)
     map_zero' := by simp
     map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]}
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    change (∑ i : Fin d, f (Pi.single i (x i))) = f x
    rw [← map_sum]
    congr 1
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  right_inv F := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change (∑ j : Fin d, F j ((Pi.single i x : Fin d → PadicDivisible p) j)) = F i x
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  map_add' f g := by rfl
  map_smul' a f := by rfl

def characterDualPadicPi (d : ℕ) : PadicCharacterDual p (Fin d → PadicDivisible p) ≃ₗ[ℤ_[p]]
    (Fin d → ℤ_[p]) :=
  (characterDualPi p d).trans (LinearEquiv.piCongrRight fun _ => (padicScalarEndEquiv p).symm)

/-- The dimension of the actual additive character dual after inverting p.
For a discrete p-primary group every such character is continuous. -/
noncomputable def padicCorank (G : Type) [AddCommGroup G] : ℕ :=
  Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G)

theorem finite_dual_scalar_kills [Finite G] (f : PadicCharacterDual p G) :
    (Nat.card G : ℤ_[p]) • f = 0 := by
  ext x
  change (Nat.card G : ℤ_[p]) • f x = 0
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul]
  simp

theorem finite_dual_tensor_zero [Finite G] :
    Subsingleton (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) := by
  have hn : (Nat.card G : ℚ_[p]) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=G)).ne'
  have hz (x : ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) : x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul a f =>
      have he : a = (Nat.card G : ℤ_[p]) • (a/(Nat.card G : ℚ_[p])) := by
        change a = (Nat.card G:ℚ_[p])*(a/(Nat.card G:ℚ_[p]))
        field_simp [hn]
      rw [he,TensorProduct.smul_tmul,finite_dual_scalar_kills,TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx,hy,add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem padicCorank_congr (e : G ≃+ H) : padicCorank p G = padicCorank p H :=
  ((characterDualCongr p e).baseChange ℤ_[p] ℚ_[p] _ _).finrank_eq

theorem padicCorank_padicProd_finite (d : ℕ) [Finite G] :
    padicCorank p ((Fin d → PadicDivisible p) × G) = d := by
  let e := (characterDualProd (G:=Fin d → PadicDivisible p) (H:=G) p).trans
    (LinearEquiv.prodCongr (characterDualPadicPi p d) (LinearEquiv.refl _ _))
  let e' := (e.baseChange ℤ_[p] ℚ_[p] _ _).trans (TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p]
    (Fin d → ℤ_[p]) (PadicCharacterDual p G))
  let : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) := finite_dual_tensor_zero p
  let e'' : ((ℚ_[p] ⊗[ℤ_[p]] (Fin d → ℤ_[p])) × (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G)) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] (Fin d → ℤ_[p])) :=
    {toFun := Prod.fst,invFun := fun x => (x,0),left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _),
     right_inv := fun _ => rfl,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  unfold padicCorank
  rw [(e'.trans e'').finrank_eq,Module.finrank_baseChange,Module.finrank_pi]
  simp

end SelmerRank
