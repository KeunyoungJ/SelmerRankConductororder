import SelmerRank.ProjectiveQuadraticZero
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.Defs

set_option autoImplicit false
noncomputable section
open Module
open scoped Classical

namespace SelmerRank

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem exists_linearEmbedding_of_le_finrank (n : ℕ) (h : n≤finrank F V) :
    ∃ e : (Fin n → F) →ₗ[F] V, Function.Injective e := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  let e := (Finsupp.linearCombination F v).comp (Finsupp.linearEquivFunOnFinite F F (Fin n)).symm.toLinearMap
  refine ⟨e,?_⟩
  have hv' : Function.Injective (Finsupp.linearCombination F v) := hv
  exact hv'.comp (Finsupp.linearEquivFunOnFinite F F (Fin n)).symm.injective

theorem projectiveImage_map_subset (e : V →ₗ[F] W) (he : Function.Injective e)
    (S : Set V) (T : Set W) (h : ∀ x∈S, e x∈T) :
    Projectivization.map e he '' projectiveImage (F:=F) S⊆projectiveImage T := by
  rintro p ⟨p',⟨v,hv,hs,rfl⟩,rfl⟩
  refine ⟨e v,fun hz=>hv (he (hz.trans e.map_zero.symm)),h v hs,?_⟩
  rw [Projectivization.map_mk]

theorem projectiveLine_infinite [Infinite F] :
    (Set.univ : Set (Projectivization F (Fin 2 → F))).Infinite := by
  let f := fun t : F=>Projectivization.mk F (![1,t]:Fin 2→F)
    (fun h=>one_ne_zero (congrFun h 0))
  have hf : Function.Injective f := by
    intro t s h
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have h₀ := congrFun ha 0
    have h₁ := congrFun ha 1
    change a*1=1 at h₀
    change a*s=t at h₁
    rw [mul_one] at h₀
    rw [h₀,one_mul] at h₁
    exact h₁.symm
  exact (Set.infinite_range_of_injective hf).mono (Set.subset_univ _)

theorem projectiveSubspace_infinite [Infinite F] (U : Submodule F V) (h : 2≤finrank F U) :
    (projectiveImage (F:=F) (U:Set V)).Infinite := by
  obtain ⟨e,he⟩ := exists_linearEmbedding_of_le_finrank 2 h
  let f := U.subtype.comp e
  have hf : Function.Injective f := U.subtype_injective.comp he
  have hS : projectiveImage (F:=F) (Set.univ : Set (Fin 2→F))=Set.univ := by
    ext p
    exact ⟨fun _=>Set.mem_univ _,fun _=>⟨p.rep,p.rep_nonzero,Set.mem_univ _,p.mk_rep⟩⟩
  refine (projectiveLine_infinite (F:=F)).image (Projectivization.map_injective f hf).injOn |>.mono ?_
  rw [← hS]
  exact projectiveImage_map_subset f hf _ _ (fun x _=>(e x).property)

theorem projectiveSubspace_quadratic_infinite [IsAlgClosed F] [Infinite F]
    (U : Submodule F V) (h : 3≤finrank F U) (Q : QuadraticForm F V) :
    (projectiveImage (F:=F) {x : V | x∈U ∧ Q x=0}).Infinite := by
  obtain ⟨e,he⟩ := exists_linearEmbedding_of_le_finrank 3 h
  let f := U.subtype.comp e
  have hf : Function.Injective f := U.subtype_injective.comp he
  exact ((projectivePlane_quadratic_infinite (Q.comp f)).image (Projectivization.map_injective f hf).injOn).mono
    (projectiveImage_map_subset f hf _ _ fun x hx=>⟨(e x).property,hx⟩)

end SelmerRank
