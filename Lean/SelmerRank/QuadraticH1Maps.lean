import SelmerRank.ContinuousTorsionH1

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)
variable (hχ : IsLocallyConstant (bit χ))
variable (ρ : G →* AddMonoid.End M) (m : ℕ)
variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))
variable (ρH : χ.ker →* AddMonoid.End M)
variable (hH : ∀ x : M, IsLocallyConstant (fun g => ρH g x))
variable (hmatch : ∀ (g : χ.ker) (x : M), ρH g x = ρ g x)

def restrictCocycles : continuousTorsionCocycles ρ m →+ continuousTorsionCocycles ρH m where
  toFun c := ⟨fun g => c.val g,by
    obtain ⟨hc,ht,hcoc⟩ := c.property
    refine ⟨hc.comp_continuous continuous_subtype_val,fun g => ht g,fun g h => ?_⟩
    rw [hmatch]
    exact hcoc g h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def transferCocycles : continuousTorsionCocycles ρH m →+ continuousTorsionCocycles ρ m where
  toFun c := ⟨transfer χ τ hτ ρ c.val,by
    obtain ⟨hc,ht,hcoc⟩ := c.property
    refine ⟨transfer_locallyConstant χ τ hτ hχ ρ c.val hc,fun g => ?_,fun g h => ?_⟩
    · rw [← transfer_nsmul]
      change (∑ t : ZMod 2, ρ (rep τ (bit χ g+t)) (m • c.val (factor χ τ hτ g t))) = 0
      simp [ht]
    · apply transfer_cocycle
      intro a b
      rw [← hmatch]
      exact hcoc a b⟩
  map_zero' := by ext g; simp [transfer]
  map_add' a b := by
    ext g
    exact transfer_add χ τ hτ ρ a.val b.val g

def restrictH1 : continuousTorsionH1 ρ m hρ →+ continuousTorsionH1 ρH m hH :=
  QuotientAddGroup.map _ _ (restrictCocycles χ ρ m ρH hmatch) (by
    rintro _ ⟨P,rfl⟩
    refine ⟨P,?_⟩
    ext g
    change ρH g P-P = ρ g P-P
    rw [hmatch])

def transferH1 : continuousTorsionH1 ρH m hH →+ continuousTorsionH1 ρ m hρ :=
  QuotientAddGroup.map _ _ (transferCocycles χ τ hτ hχ ρ m ρH hmatch) (by
    rintro _ ⟨P,rfl⟩
    have hP : m • (P:M)=0 := P.property
    let Q : (nsmulAddMonoidHom (α:=M) m).ker := ⟨∑ t : ZMod 2, ρ (rep τ t) P,by
      change m • (∑ t : ZMod 2, ρ (rep τ t) (P:M)) = 0
      simp [Finset.smul_sum,← map_nsmul,hP]⟩
    refine ⟨Q,?_⟩
    ext g
    change ρ g Q-Q = transfer χ τ hτ ρ (fun h => ρH h P-P) g
    simp only [hmatch]
    exact (transfer_coboundary χ τ hτ ρ P g).symm)

omit [IsTopologicalGroup G] in
theorem restrictH1_class (c : continuousTorsionCocycles ρ m) :
    restrictH1 χ ρ m hρ ρH hH hmatch (continuousTorsionClass ρ m hρ c) =
      continuousTorsionClass ρH m hH (restrictCocycles χ ρ m ρH hmatch c) := rfl

theorem transferH1_class (c : continuousTorsionCocycles ρH m) :
    transferH1 χ τ hτ hχ ρ m hρ ρH hH hmatch (continuousTorsionClass ρH m hH c) =
      continuousTorsionClass ρ m hρ (transferCocycles χ τ hτ hχ ρ m ρH hmatch c) := rfl

theorem transferH1_restrictH1 (x : continuousTorsionH1 ρ m hρ) :
    transferH1 χ τ hτ hχ ρ m hρ ρH hH hmatch (restrictH1 χ ρ m hρ ρH hH hmatch x) = 2 • x := by
  obtain ⟨c,rfl⟩ := continuousTorsionClass_surjective ρ m hρ x
  rw [restrictH1_class,transferH1_class,← map_nsmul]
  have hc := c.property
  let P : (nsmulAddMonoidHom (α:=M) m).ker := ⟨∑ t : ZMod 2, c.val (rep τ t),by
    change m • (∑ t : ZMod 2, c.val (rep τ t)) = 0
    simp [Finset.smul_sum,hc.2.1]⟩
  apply continuousTorsionClass_eq ρ m hρ _ _ P
  intro g
  change transfer χ τ hτ ρ (fun h => c.val h) g = 2 • c.val g + ρ g P-P
  rw [transfer_restrict χ τ hτ ρ c.val hc.2.2]
  abel

omit [IsTopologicalGroup G] in
include hχ hρ in
theorem signTwist_locallyConstant (x : M) :
    IsLocallyConstant (fun g => signTwist χ ρ g x) :=
  (hχ.comp bitSign).comp₂ (hρ x) (· • ·)

def restrictedAction : χ.ker →* AddMonoid.End M := ρ.comp χ.ker.subtype

omit [IsTopologicalGroup G] in
include hρ in
theorem restrictedAction_locallyConstant (x : M) :
    IsLocallyConstant (fun g => restrictedAction χ ρ g x) :=
  (hρ x).comp_continuous continuous_subtype_val

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem restrictedAction_match (g : χ.ker) (x : M) :
    restrictedAction χ ρ g x = ρ g x := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem restrictedAction_twist_match (g : χ.ker) (x : M) :
    restrictedAction χ ρ g x = signTwist χ ρ g x :=
  (signTwist_on_ker χ ρ g x).symm

end QuadraticTransfer
end SelmerRank
