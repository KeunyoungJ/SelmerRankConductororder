import SelmerRank.HigherShaCohomology

/-! Change of coefficients and restriction on the crossed homomorphism
quotient. This is independent of a choice of model for the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {G H M N : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [AddCommGroup M] [AddCommGroup N]
    {ρ : G →* AddMonoid.End M} {τ : H →* AddMonoid.End N}
    (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))
    (hτ : ∀ x : N, IsLocallyConstant (fun g => τ g x))
    (r : H →* G) (hr : Continuous r) (f : M →+ N)
    (hf : ∀ g x, f (ρ (r g) x) = τ g (f x))

def crossedMap : crossed ρ →+ crossed τ where
  toFun z := ⟨fun g => f (z.val (r g)),(z.property.1.comp_continuous hr).comp _,fun g h => by
    dsimp only
    rw [map_mul,z.property.2,map_add,hf]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem crossed_map_boundary (P : M) :
    crossedMap r hr f hf (crossedBoundary ρ hρ P) = crossedBoundary τ hτ (f P) := by
  apply Subtype.ext
  funext g
  change f (ρ (r g) P - P) = τ g (f P) - f P
  rw [map_sub,hf]

def crossedH1Map : crossedH1 ρ hρ →+ crossedH1 τ hτ :=
  QuotientAddGroup.map _ _ (crossedMap r hr f hf) (by
    rintro _ ⟨P,rfl⟩
    exact ⟨_,(crossed_map_boundary hρ hτ r hr f hf P).symm⟩)

theorem crossed_h1_map (z : crossed ρ) :
    crossedH1Map hρ hτ r hr f hf (crossedClass ρ hρ z) =
      crossedClass τ hτ (crossedMap r hr f hf z) := rfl

theorem crossed_h1_map_injective {τ : G →* AddMonoid.End N} (ht : ∀ x : N, IsLocallyConstant (fun g => τ g x))
    (e : M ≃+ N) (he : ∀ g x, e (ρ g x) = τ g (e x)) :
    Function.Injective (crossedH1Map hρ ht (MonoidHom.id G) continuous_id e.toAddMonoidHom he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  induction a using Quotient.inductionOn with
  | _ z =>
    change crossedClass τ ht (crossedMap (MonoidHom.id G) continuous_id e.toAddMonoidHom he z) = 0 at ha
    obtain ⟨P,hP⟩ := (crossed_zero _ _ _).mp ha
    obtain ⟨Q,rfl⟩ := e.surjective P
    apply (crossed_zero ρ hρ z).mpr
    refine ⟨Q,fun g => e.injective ?_⟩
    rw [map_sub,he]
    exact hP g

section Square
variable {M' N' : Type} [AddCommGroup M'] [AddCommGroup N']
    {ρ' : G →* AddMonoid.End M'} {τ' : H →* AddMonoid.End N'}
    (hρ' : ∀ x : M', IsLocallyConstant (fun g => ρ' g x))
    (hτ' : ∀ x : N', IsLocallyConstant (fun g => τ' g x))
    (f' : M' →+ N') (hf' : ∀ g x, f' (ρ' (r g) x) = τ' g (f' x))
    (e : M →+ M') (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (d : N →+ N') (hd : ∀ g x, d (τ g x) = τ' g (d x))

theorem crossed_map_square (h : ∀ x, d (f x) = f' (e x)) (z : crossed ρ) :
    crossedMap (MonoidHom.id H) continuous_id d hd (crossedMap r hr f hf z) =
      crossedMap r hr f' hf' (crossedMap (MonoidHom.id G) continuous_id e he z) := by
  apply Subtype.ext
  funext σ
  exact h (z.val (r σ))

theorem crossed_h1_square (h : ∀ x, d (f x) = f' (e x)) (z : crossedH1 ρ hρ) :
    crossedH1Map hτ hτ' (MonoidHom.id H) continuous_id d hd
      (crossedH1Map hρ hτ r hr f hf z) =
      crossedH1Map hρ' hτ' r hr f' hf'
        (crossedH1Map hρ hρ' (MonoidHom.id G) continuous_id e he z) := by
  induction z using Quotient.inductionOn with
  | _ z =>
    exact congrArg (crossedClass τ' hτ')
      (crossed_map_square r hr f hf f' hf' e he d hd h z)

end Square


end SelmerRank.HigherRecord
