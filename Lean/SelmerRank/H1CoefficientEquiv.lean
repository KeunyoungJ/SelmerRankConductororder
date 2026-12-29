import SelmerRank.ContinuousTorsionH1

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {G M N : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
variable (ρ : G →* AddMonoid.End M) (ρ' : G →* AddMonoid.End N) (m : ℕ)
variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))
variable (hρ' : ∀ x : N, IsLocallyConstant (fun g => ρ' g x))
variable (e : M ≃+ N) (he : ∀ g x, e (ρ g x) = ρ' g (e x))

def continuousCocycleCoefficientMap :
    continuousTorsionCocycles ρ m →+ continuousTorsionCocycles ρ' m where
  toFun c := ⟨fun g => e (c.val g),by
    obtain ⟨hc,ht,hcoc⟩ := c.property
    refine ⟨hc.comp e,fun g => ?_,fun g h => ?_⟩
    · rw [← map_nsmul,ht,map_zero]
    · change e (c.val (g*h)) = e (c.val g) + ρ' g (e (c.val h))
      rw [hcoc,map_add,he]⟩
  map_zero' := by ext g; exact e.map_zero
  map_add' a b := by ext g; exact e.map_add _ _

omit [TopologicalSpace G] in
include he in
theorem coefficientEquiv_symm_match (g : G) (x : N) :
    e.symm (ρ' g x) = ρ g (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

def continuousH1CoefficientMap :
    continuousTorsionH1 ρ m hρ →+ continuousTorsionH1 ρ' m hρ' :=
  QuotientAddGroup.map _ _ (continuousCocycleCoefficientMap ρ ρ' m e he) (by
    rintro _ ⟨P,rfl⟩
    have hP : m • (P:M)=0 := P.property
    let Q : (nsmulAddMonoidHom (α:=N) m).ker :=
      ⟨e P,by change m • e P = 0; rw [← map_nsmul,hP,map_zero]⟩
    refine ⟨Q,?_⟩
    ext g
    change ρ' g (e P)-e P = e (ρ g P-P)
    rw [map_sub,he])

def continuousH1CoefficientEquiv :
    continuousTorsionH1 ρ m hρ ≃+ continuousTorsionH1 ρ' m hρ' where
  toFun := continuousH1CoefficientMap ρ ρ' m hρ hρ' e he
  invFun := continuousH1CoefficientMap ρ' ρ m hρ' hρ e.symm (coefficientEquiv_symm_match ρ ρ' e he)
  left_inv x := by
    obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ m hρ x
    change continuousTorsionClass ρ m hρ _ = continuousTorsionClass ρ m hρ c
    congr 1
    ext g
    exact e.symm_apply_apply _
  right_inv x := by
    obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ' m hρ' x
    change continuousTorsionClass ρ' m hρ' _ = continuousTorsionClass ρ' m hρ' c
    congr 1
    ext g
    exact e.apply_symm_apply _
  map_add' := (continuousH1CoefficientMap ρ ρ' m hρ hρ' e he).map_add

end SelmerRank
