import SelmerRank.QuarticAdmissibleCoordinate
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

local instance admissibleProductEquivCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

/-- Admissible global finite adelic cosets are exactly the product of
the finitely many local factors at which the integral orbit may vary. -/
def quarticAdelicAdmissibleEquiv (f : BinaryQuartic K) (S : Finset (FinitePrime K))
    (hgood : ∀ v∉S,(quarticAdelicModel f v).IsLocalIntegral v ∧
      Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v))=1) :
    QuarticAdelicAdmissible f ≃ (∀ v : S,LocalQuarticAdmissible v.val (quarticAdelicModel f v.val)) := by
  let F : QuarticAdelicAdmissible f → (∀ v : S,LocalQuarticAdmissible v.val (quarticAdelicModel f v.val)) :=
    fun q v=>quarticAdelicAdmissibleCoordinate f v.val q
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro q q' he
    apply quarticAdelicAdmissibleCoordinate_injective f
    funext v
    by_cases hv : v∈S
    · exact congrFun he ⟨v,hv⟩
    · exact (Nat.card_eq_one_iff_unique.mp (hgood v hv).2).1.elim _ _
  · intro q
    let l (v : FinitePrime K) : LocalQuarticPGL v :=
      if hv : v∈S then (q ⟨v,hv⟩).out.val else 1
    have hS : ∀ᶠ v in cofinite,v∉S :=
      eventually_cofinite.mpr (by convert S.finite_toSet using 1; ext v; simp)
    let L : QuarticFiniteAdeles K := RestrictedProduct.mk l (by
      filter_upwards [hS] with v hv
      simp [l,hv])
    have hL : quarticAdelicIntegral (L • quarticAdelicModel f) := by
      intro v
      change (l v • quarticAdelicModel f v).IsLocalIntegral v
      by_cases hv : v∈S
      · rw [show l v=(q ⟨v,hv⟩).out.val by simp [l,hv]]
        exact (q ⟨v,hv⟩).out.property
      · rw [show l v=1 by simp [l,hv],one_smul]
        exact (hgood v hv).1
    refine ⟨admissibleCosetMk quarticAdelicU f quarticAdelicModel quarticAdelicIntegral L hL,?_⟩
    funext v
    rw [←Quotient.out_eq (q v)]
    apply congrArg (Quotient.mk (admissibleCosetSetoid (localQuarticU v.val) (quarticAdelicModel f v.val)
      id (fun x=>x.IsLocalIntegral v.val)))
    apply Subtype.ext
    change l v.val=(q v).out.val
    simp [l,v.property]

theorem quarticAdelicAdmissible_card (f : BinaryQuartic K) (S : Finset (FinitePrime K))
    (hgood : ∀ v∉S,(quarticAdelicModel f v).IsLocalIntegral v ∧
      Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v))=1)
    (hfin : ∀ v,Finite (LocalQuarticAdmissible v (quarticAdelicModel f v))) :
    Finite (QuarticAdelicAdmissible f) ∧
      Nat.card (QuarticAdelicAdmissible f)=∏ᶠ v : FinitePrime K,Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v)) := by
  let (v : S) : Finite (LocalQuarticAdmissible v.val (quarticAdelicModel f v.val)) := hfin v.val
  let e := quarticAdelicAdmissibleEquiv f S hgood
  let : Finite (QuarticAdelicAdmissible f) := Finite.of_equiv _ e.symm
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_congr e,Nat.card_pi]
  change (∏ v ∈ S.attach,Nat.card (LocalQuarticAdmissible v.val (quarticAdelicModel f v.val)))=_
  rw [Finset.prod_attach S (fun v=>Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v)))]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  exact hv (hgood v h).2

end SelmerRank
