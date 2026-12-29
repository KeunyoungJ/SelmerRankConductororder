import SelmerRank.AdelicOrbitMass
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical BigOperators

namespace SelmerRank
variable {ι : Type} {G X : ι → Type} [∀ v, Group (G v)] [∀ v, MulAction (G v) (X v)]
variable (U : ∀ v, Subgroup (G v))

abbrev IntegralRestrictedProduct :=
  RestrictedProduct G (fun v => (U v : Set (G v))) cofinite

def restrictedProductIntegralSubgroup : Subgroup (IntegralRestrictedProduct U) where
  carrier := {a | ∀ v, a v ∈ U v}
  one_mem' v := (U v).one_mem
  mul_mem' ha hb v := (U v).mul_mem (ha v) (hb v)
  inv_mem' ha v := (U v).inv_mem (ha v)

local instance coordinateAction : MulAction (IntegralRestrictedProduct U) (∀ v, X v) where
  smul a x v := a v • x v
  one_smul x := funext fun v => one_smul (G v) (x v)
  mul_smul a b x := funext fun v => mul_smul (a v) (b v) (x v)

variable (f : ∀ v, X v) (P : ∀ v, X v → Prop)

abbrev RestrictedProductAdmissible :=
  AdmissibleCoset (restrictedProductIntegralSubgroup U) f id (fun x => ∀ v, P v (x v))

abbrev LocalProductAdmissible (v : ι) := AdmissibleCoset (U v) (f v) id (P v)

def admissibleCoordinate (v : ι) :
    RestrictedProductAdmissible U f P → LocalProductAdmissible U f P v :=
  Quotient.map (fun a => ⟨a.val v,a.property v⟩) (by
    intro a b h
    change QuotientGroup.rightRel (restrictedProductIntegralSubgroup U) a.val b.val at h
    change QuotientGroup.rightRel (U v) (a.val v) (b.val v)
    rw [QuotientGroup.rightRel_apply] at h ⊢
    exact h v)

theorem admissibleCoordinate_injective :
    Function.Injective (fun a : RestrictedProductAdmissible U f P => fun v => admissibleCoordinate U f P v a) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      change QuotientGroup.rightRel (restrictedProductIntegralSubgroup U) a.val b.val
      rw [QuotientGroup.rightRel_apply]
      intro v
      have e := congrFun h v
      unfold admissibleCoordinate at e
      simp only [Quotient.map_mk] at e
      have hv := Quotient.exact e
      change QuotientGroup.rightRel (U v) (a.val v) (b.val v) at hv
      rw [QuotientGroup.rightRel_apply] at hv
      exact hv

/-- With integral identity representatives outside a finite set of places,
the admissible restricted-product quotient is the finite product of local quotients. -/
def restrictedProductAdmissibleEquiv (S : Finset ι)
    (hgood : ∀ v ∉ S, P v (f v) ∧ Nat.card (LocalProductAdmissible U f P v) = 1) :
    RestrictedProductAdmissible U f P ≃ ∀ v : S, LocalProductAdmissible U f P v.val := by
  refine Equiv.ofBijective (fun q v => admissibleCoordinate U f P v.val q) ⟨?_,?_⟩
  · intro a b h
    apply admissibleCoordinate_injective U f P
    funext v
    by_cases hv : v ∈ S
    · exact congrFun h ⟨v,hv⟩
    · exact (Nat.card_eq_one_iff_unique.mp (hgood v hv).2).1.elim _ _
  · intro q
    let l (v : ι) : G v := if hv : v ∈ S then (q ⟨v,hv⟩).out.val else 1
    have hS : ∀ᶠ v in cofinite, v ∉ S :=
      eventually_cofinite.mpr (by convert S.finite_toSet using 1; ext v; simp)
    let L : IntegralRestrictedProduct U := RestrictedProduct.mk l (by
      filter_upwards [hS] with v hv
      simp [l,hv])
    have hL (v : ι) : P v (l v • f v) := by
      by_cases hv : v ∈ S
      · rw [show l v = (q ⟨v,hv⟩).out.val by simp [l,hv]]
        exact (q ⟨v,hv⟩).out.property
      · rw [show l v = 1 by simp [l,hv],one_smul]
        exact (hgood v hv).1
    refine ⟨admissibleCosetMk (restrictedProductIntegralSubgroup U) f id
      (fun x => ∀ v, P v (x v)) L hL,?_⟩
    funext v
    rw [← Quotient.out_eq (q v)]
    apply congrArg (Quotient.mk (admissibleCosetSetoid (U v.val) (f v.val) id (P v.val)))
    apply Subtype.ext
    change l v.val = (q v).out.val
    simp [l,v.property]

theorem restrictedProductAdmissible_card (S : Finset ι)
    (hgood : ∀ v ∉ S, P v (f v) ∧ Nat.card (LocalProductAdmissible U f P v) = 1)
    (hfin : ∀ v, Finite (LocalProductAdmissible U f P v)) :
    Finite (RestrictedProductAdmissible U f P) ∧
      Nat.card (RestrictedProductAdmissible U f P) = ∏ᶠ v : ι, Nat.card (LocalProductAdmissible U f P v) := by
  let (v : S) : Finite (LocalProductAdmissible U f P v.val) := hfin v.val
  let e := restrictedProductAdmissibleEquiv U f P S hgood
  let : Finite (RestrictedProductAdmissible U f P) := Finite.of_equiv _ e.symm
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_congr e,Nat.card_pi]
  change (∏ v ∈ S.attach,Nat.card (LocalProductAdmissible U f P v.val)) = _
  rw [Finset.prod_attach S (fun v => Nat.card (LocalProductAdmissible U f P v))]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  exact hv (hgood v h).2

end SelmerRank
