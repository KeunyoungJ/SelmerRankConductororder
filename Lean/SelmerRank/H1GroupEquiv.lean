import SelmerRank.H1CoefficientEquiv

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {G H M : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup M]
variable (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
variable (ρ : G →* AddMonoid.End M) (ρ' : H →* AddMonoid.End M) (m : ℕ)
variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))
variable (hρ' : ∀ x : M, IsLocallyConstant (fun g => ρ' g x))
variable (hmatch : ∀ g x, ρ g x = ρ' (e g) x)

def continuousCocyclePullback :
    continuousTorsionCocycles ρ' m →+ continuousTorsionCocycles ρ m where
  toFun c := ⟨fun g => c.val (e g),by
    obtain ⟨hc,ht,hcoc⟩ := c.property
    refine ⟨hc.comp_continuous he,fun g => ht (e g),fun g h => ?_⟩
    change c.val (e (g*h)) = c.val (e g) + ρ g (c.val (e h))
    rw [map_mul,hcoc,hmatch]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def continuousH1Pullback :
    continuousTorsionH1 ρ' m hρ' →+ continuousTorsionH1 ρ m hρ :=
  QuotientAddGroup.map _ _ (continuousCocyclePullback e he ρ ρ' m hmatch) (by
    rintro _ ⟨P,rfl⟩
    refine ⟨P,?_⟩
    ext g
    change ρ g P-P = ρ' (e g) P-P
    rw [hmatch])

omit [TopologicalSpace G] [TopologicalSpace H] in
include hmatch in
theorem groupEquiv_symm_match (h : H) (x : M) :
    ρ' h x = ρ (e.symm h) x := by
  rw [hmatch,e.apply_symm_apply]

def continuousH1GroupEquiv :
    continuousTorsionH1 ρ' m hρ' ≃+ continuousTorsionH1 ρ m hρ where
  toFun := continuousH1Pullback e he ρ ρ' m hρ hρ' hmatch
  invFun := continuousH1Pullback e.symm he' ρ' ρ m hρ' hρ (groupEquiv_symm_match e ρ ρ' hmatch)
  left_inv x := by
    obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ' m hρ' x
    change continuousTorsionClass ρ' m hρ' _ = continuousTorsionClass ρ' m hρ' c
    congr 1
    ext g
    change c.val (e (e.symm g)) = c.val g
    rw [e.apply_symm_apply]
  right_inv x := by
    obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ m hρ x
    change continuousTorsionClass ρ m hρ _ = continuousTorsionClass ρ m hρ c
    congr 1
    ext g
    change c.val (e.symm (e g)) = c.val g
    rw [e.symm_apply_apply]
  map_add' := (continuousH1Pullback e he ρ ρ' m hρ hρ' hmatch).map_add

end SelmerRank
