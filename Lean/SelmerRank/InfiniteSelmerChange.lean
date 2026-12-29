import SelmerRank.InfiniteSelmer

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K)

def selmerChangeAddEquiv (m : ℕ) : SelmerClasses (C • W) m ≃+ SelmerClasses W m where
  toEquiv := selmerChangeEquiv W C m
  map_add' x y := by
    apply Subtype.ext
    change changeH1 W C m (x.val+y.val) = changeH1 W C m x.val+changeH1 W C m y.val
    generalize hx : x.val = a
    generalize hy : y.val = b
    clear hx hy x y
    induction a using Quotient.inductionOn with
    | _ c =>
      induction b using Quotient.inductionOn with
      | _ u =>
        change cocycleClass (mapTorsionCocycle (pointChangeOver W C (AlgebraicClosure K))
          (pointChange_galois W C) (c+u)) =
          cocycleClass (mapTorsionCocycle (pointChangeOver W C (AlgebraicClosure K))
            (pointChange_galois W C) c) +
            cocycleClass (mapTorsionCocycle (pointChangeOver W C (AlgebraicClosure K))
              (pointChange_galois W C) u)
        rw [← cocycleClass_add]
        congr 1
        exact TorsionCocycle.ext (fun g => map_add _ _ _)

theorem selmerChangeAddEquiv_raise (m n : ℕ) (h : m ∣ n)
    (x : SelmerClasses (C • W) m) :
    selmerChangeAddEquiv W C n (selmerRaise h x) =
      selmerRaise h (selmerChangeAddEquiv W C m x) := by
  apply Subtype.ext
  change changeH1 W C n (levelRaise h x.val) = levelRaise h (changeH1 W C m x.val)
  generalize hx : x.val = a
  clear hx x
  induction a using Quotient.inductionOn with
  | _ c => rfl

theorem selmerChangeAddEquiv_symm_raise (m n : ℕ) (h : m ∣ n) (x : SelmerClasses W m) :
    (selmerChangeAddEquiv W C n).symm (selmerRaise h x) =
      selmerRaise h ((selmerChangeAddEquiv W C m).symm x) := by
  apply (selmerChangeAddEquiv W C n).injective
  rw [AddEquiv.apply_symm_apply,selmerChangeAddEquiv_raise,AddEquiv.apply_symm_apply]

variable (p : ℕ)

def infiniteSelmerChangeMap : InfiniteSelmer (C • W) p →ₗ[ℤ] InfiniteSelmer W p :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap (C • W) p)
    (fun j => (infiniteSelmerOf W p j).comp (selmerChangeAddEquiv W C (p^j)).toAddMonoidHom.toIntLinearMap)
    (by
      intro j k hj x
      change infiniteSelmerOf W p k (selmerChangeAddEquiv W C (p^k) (selmerRaise (pow_dvd_pow p hj) x)) =
        infiniteSelmerOf W p j (selmerChangeAddEquiv W C (p^j) x)
      rw [selmerChangeAddEquiv_raise]
      exact DirectLimit.Module.of_f (hij:=hj))

def infiniteSelmerChangeInv : InfiniteSelmer W p →ₗ[ℤ] InfiniteSelmer (C • W) p :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap W p)
    (fun j => (infiniteSelmerOf (C • W) p j).comp
      (selmerChangeAddEquiv W C (p^j)).symm.toAddMonoidHom.toIntLinearMap)
    (by
      intro j k hj x
      change infiniteSelmerOf (C • W) p k ((selmerChangeAddEquiv W C (p^k)).symm (selmerRaise (pow_dvd_pow p hj) x)) =
        infiniteSelmerOf (C • W) p j ((selmerChangeAddEquiv W C (p^j)).symm x)
      rw [selmerChangeAddEquiv_symm_raise]
      exact DirectLimit.Module.of_f (hij:=hj))

theorem infiniteSelmerChangeMap_of (j : ℕ) (x : SelmerClasses (C • W) (p^j)) :
    infiniteSelmerChangeMap W C p (infiniteSelmerOf (C • W) p j x) =
      infiniteSelmerOf W p j (selmerChangeAddEquiv W C (p^j) x) := rfl

theorem infiniteSelmerChangeInv_of (j : ℕ) (x : SelmerClasses W (p^j)) :
    infiniteSelmerChangeInv W C p (infiniteSelmerOf W p j x) =
      infiniteSelmerOf (C • W) p j ((selmerChangeAddEquiv W C (p^j)).symm x) := rfl

/-- The actual infinite Selmer group is invariant under a change of
Weierstrass coordinates, including changes of short representative. -/
def infiniteSelmerChangeEquiv : InfiniteSelmer (C • W) p ≃+ InfiniteSelmer W p where
  toFun := infiniteSelmerChangeMap W C p
  invFun := infiniteSelmerChangeInv W C p
  left_inv x := by
    induction x using DirectLimit.induction with
    | _ j x =>
      change infiniteSelmerChangeInv W C p (infiniteSelmerChangeMap W C p (infiniteSelmerOf (C • W) p j x)) = _
      rw [infiniteSelmerChangeMap_of,infiniteSelmerChangeInv_of,AddEquiv.symm_apply_apply]
      rfl
  right_inv x := by
    induction x using DirectLimit.induction with
    | _ j x =>
      change infiniteSelmerChangeMap W C p (infiniteSelmerChangeInv W C p (infiniteSelmerOf W p j x)) = _
      rw [infiniteSelmerChangeInv_of,infiniteSelmerChangeMap_of,AddEquiv.apply_symm_apply]
      rfl
  map_add' := map_add _

end SelmerRank
