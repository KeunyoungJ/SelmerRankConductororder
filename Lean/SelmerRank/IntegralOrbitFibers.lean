import Mathlib.GroupTheory.Coset.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {G X ι : Type} [Group G] [MulAction G X]
variable {L : ι → Type} [∀ v, Group (L v)]

/-- Global integral orbits inside the rational orbit of a fixed model. -/
abbrev IntegralOrbitPoint (f₀ : X) (P : X → Prop) :=
  {f : X // f ∈ MulAction.orbit G f₀ ∧ P f}

def integralOrbitSetoid (Γ : Subgroup G) (f₀ : X) (P : X → Prop) :
    Setoid (IntegralOrbitPoint (G:=G) f₀ P) :=
  Setoid.comap Subtype.val (MulAction.orbitRel Γ X)

abbrev IntegralOrbitQuotient (Γ : Subgroup G) (f₀ : X) (P : X → Prop) :=
  Quotient (integralOrbitSetoid Γ f₀ P)

def integralOrbitRepresentative (Γ : Subgroup G) (f₀ : X) (P : X → Prop)
    (q : IntegralOrbitQuotient Γ f₀ P) : G :=
  q.out.property.1.choose

theorem integralOrbitRepresentative_spec (Γ : Subgroup G) (f₀ : X) (P : X → Prop)
    (q : IntegralOrbitQuotient Γ f₀ P) :
    integralOrbitRepresentative Γ f₀ P q • f₀ = q.out.val :=
  q.out.property.1.choose_spec

theorem integralOrbitRepresentative_eq (Γ : Subgroup G) (f₀ : X) (P : X → Prop)
    (q q' : IntegralOrbitQuotient Γ f₀ P)
    (h : integralOrbitRepresentative Γ f₀ P q' * (integralOrbitRepresentative Γ f₀ P q)⁻¹ ∈ Γ) :
    q = q' := by
  rw [← Quotient.out_eq q,← Quotient.out_eq q']
  apply Quotient.sound
  change q.out.val ∈ MulAction.orbit Γ q'.out.val
  apply MulAction.mem_orbit_symm.mp
  refine ⟨⟨_,h⟩,?_⟩
  change (integralOrbitRepresentative Γ f₀ P q' * (integralOrbitRepresentative Γ f₀ P q)⁻¹) • q.out.val = q'.out.val
  rw [← integralOrbitRepresentative_spec Γ f₀ P q,← integralOrbitRepresentative_spec Γ f₀ P q',
    ← mul_smul,mul_assoc,inv_mul_cancel,mul_one]

def integralOrbitCoset (φ : ∀ v, G →* L v) (U : ∀ v, Subgroup (L v))
    (Γ : Subgroup G) (f₀ : X) (P : X → Prop)
    (q : IntegralOrbitQuotient Γ f₀ P) (v : ι) : Quotient (QuotientGroup.rightRel (U v)) :=
  Quotient.mk _ (φ v (integralOrbitRepresentative Γ f₀ P q))

theorem integralOrbitCoset_injective (φ : ∀ v, G →* L v) (U : ∀ v, Subgroup (L v))
    (Γ : Subgroup G) (hΓ : ∀ g : G, (∀ v, φ v g ∈ U v) → g ∈ Γ)
    (f₀ : X) (P : X → Prop) :
    Function.Injective (integralOrbitCoset φ U Γ f₀ P) := by
  intro q q' he
  apply integralOrbitRepresentative_eq Γ f₀ P q q'
  apply hΓ
  intro v
  rw [map_mul,map_inv]
  exact QuotientGroup.rightRel_apply.mp (Quotient.exact (congrFun he v))

/-- Outside a finite support there is at most one admissible local right coset.
Restricting the tuple to the support retains injectivity. -/
theorem integralOrbit_count_le (φ : ∀ v, G →* L v) (U : ∀ v, Subgroup (L v))
    (Γ : Subgroup G) (hΓ : ∀ g : G, (∀ v, φ v g ∈ U v) → g ∈ Γ)
    (f₀ : X) (P : X → Prop) (S : Finset ι)
    (C : ∀ v, Set (Quotient (QuotientGroup.rightRel (U v))))
    (hC : ∀ q v, integralOrbitCoset φ U Γ f₀ P q v ∈ C v)
    (hfinite : ∀ v : S, Finite (C v.val))
    (houtside : ∀ v ∉ S, (C v).Subsingleton) :
    Finite (IntegralOrbitQuotient Γ f₀ P) ∧
      Nat.card (IntegralOrbitQuotient Γ f₀ P) ≤ ∏ v : S, Nat.card (C v.val) := by
  let f := fun q : IntegralOrbitQuotient Γ f₀ P => fun v : S =>
    (⟨integralOrbitCoset φ U Γ f₀ P q v.val,hC q v.val⟩ : C v.val)
  have hi : Function.Injective f := by
    intro q q' he
    apply integralOrbitCoset_injective φ U Γ hΓ f₀ P
    funext v
    by_cases hv : v ∈ S
    · exact congrArg Subtype.val (congrFun he ⟨v,hv⟩)
    · exact houtside v hv (hC q v) (hC q' v)
  let (v : S) := hfinite v
  let : Finite (IntegralOrbitQuotient Γ f₀ P) := Finite.of_injective f hi
  refine ⟨inferInstance,?_⟩
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective f hi

end SelmerRank
