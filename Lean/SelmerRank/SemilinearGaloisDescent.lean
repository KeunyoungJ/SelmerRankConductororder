import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Descent of a vector space with a finite semilinear Galois action.
The fixed-vector spanning argument uses independence of distinct
field embeddings (Artin's lemma). -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open scoped Classical BigOperators
open Module

namespace SelmerRank
variable {K L V : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module L V]

/-- The action is semilinear over its specified automorphism. -/
structure SemilinearGaloisAction where
  act : (L ≃ₐ[K] L) → V → V
  one : ∀ v, act 1 v=v
  mul : ∀ σ τ v, act (σ*τ) v=act σ (act τ v)
  add : ∀ σ x y, act σ (x+y)=act σ x+act σ y
  smul : ∀ σ (a : L) v, act σ (a • v)=σ a • act σ v

namespace SemilinearGaloisAction
variable (A : SemilinearGaloisAction (K:=K) (L:=L) (V:=V))

def fixed : Set V := {v | ∀ σ, A.act σ v=v}

omit [FiniteDimensional K L] in
theorem act_zero (σ : L ≃ₐ[K] L) : A.act σ 0=0 := by
  simpa using A.smul σ (0:L) (0:V)

omit [FiniteDimensional K L] in
theorem act_sum {ι : Type} (σ : L ≃ₐ[K] L) (s : Finset ι) (v : ι → V) :
    A.act σ (∑ i∈s,v i)=∑ i∈s,A.act σ (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [A.act_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,A.add,ih]

theorem fixed_span : Submodule.span L A.fixed=⊤ := by
  let S := Submodule.span L A.fixed
  let q := S.mkQ
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have havg (x : V) (a : L) : (∑ σ : L ≃ₐ[K] L, A.act σ (a • x)) ∈ A.fixed := by
    intro τ
    rw [A.act_sum]
    simp_rw [← A.mul]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => A.act σ (a • x))
  have hzero (x : V) (a : L) : ∑ σ : L ≃ₐ[K] L, σ a • q (A.act σ x)=0 := by
    have h := Submodule.subset_span (R:=L) (havg x a)
    have he : q (∑ σ : L ≃ₐ[K] L,A.act σ (a • x))=0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr h
    simpa only [map_sum,A.smul,map_smul] using he
  have hq (x : V) : q x=0 := by
    apply (forall_dual_apply_eq_zero_iff L (q x)).mp
    intro f
    let h (σ : L ≃ₐ[K] L) : L →ₗ[K] L := σ.toAlgHom.toLinearMap
    have hi : LinearIndependent L h :=
      (linearIndependent_algHom_toLinearMap K L L).comp _ AlgEquiv.coe_toAlgHom_injective
    have hs : ∑ σ : L ≃ₐ[K] L, f (q (A.act σ x)) • h σ = 0 := by
      ext a
      have he := congrArg f (hzero x a)
      simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.sum_apply,LinearMap.smul_apply,
        h,AlgHom.toLinearMap_apply,AlgEquiv.coe_toAlgHom,LinearMap.zero_apply,map_zero,mul_comm] using he
    have hz := Fintype.linearIndependent_iff.mp hi _ hs (1 : L ≃ₐ[K] L)
    rw [A.one] at hz
    exact hz
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero S).mp (hq x)

end SemilinearGaloisAction
end SelmerRank
