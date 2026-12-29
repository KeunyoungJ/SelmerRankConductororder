import SelmerRank.PrimarySplit

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

theorem primary_group_decomposition (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Finite (killedSubgroup G p)],
      Nat.card (killedSubgroup G p) = n →
      (∀ x : G, ∃ a : ℕ, p^a • x = 0) →
      ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
        Nonempty (G ≃+ (Fin d → PadicDivisible p) × A) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn hprimary
    by_cases hbound : ∃ a : ℕ, ∀ x : G, p^a • x = 0
    · obtain ⟨a,ha⟩ := hbound
      let : Finite (killedSubgroup G (p^a)) := killed_primePower_finite p a
      have hf : Finite G := Finite.of_injective
        (fun x : G => (⟨x,ha x⟩ : killedSubgroup G (p^a))) (fun _ _ h => congrArg Subtype.val h)
      exact ⟨0,G,inferInstance,hf,⟨addEquivZeroProduct (PadicDivisible p) G⟩⟩
    · have hunbounded : ∀ a : ℕ, ∃ x : G, p^a • x ≠ 0 := by simpa only [not_exists,not_forall] using hbound
      obtain ⟨r,⟨e⟩⟩ := padicSplit_nonbounded p hprimary hunbounded
      let H := r.ker
      let : Finite (killedSubgroup H p) := Finite.of_injective
        (fun x : killedSubgroup H p => (⟨x.val.val,congrArg Subtype.val x.property⟩ : killedSubgroup G p))
        (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : killedSubgroup G p => z.val) h)))
      have hcard := killed_card_split p r e
      have hless : Nat.card (killedSubgroup H p) < n := by
        have hp : 1 < p := (Fact.out : p.Prime).one_lt
        have hpos : 0 < Nat.card (killedSubgroup H p) := Nat.card_pos
        change _ = p * Nat.card (killedSubgroup H p) at hcard
        rw [← hn,hcard]
        nlinarith
      have hH (x : H) : ∃ a : ℕ, p^a • x = 0 := by
        obtain ⟨a,ha⟩ := hprimary x.val
        exact ⟨a,Subtype.ext ha⟩
      obtain ⟨d,A,hA,hAf,⟨e'⟩⟩ := ih (Nat.card (killedSubgroup H p)) hless H rfl hH
      exact ⟨d+1,A,hA,hAf,⟨e.trans (((AddEquiv.refl (PadicDivisible p)).prodCongr e').trans
        (addEquivSuccProduct (PadicDivisible p) A d))⟩⟩

theorem primarySha_decomposition {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p ≤ 5) :
    ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
      Nonempty (primarySubgroup (PointSha (shortCurve E.out)) p ≃+ ((Fin d → PadicDivisible p) × A)) := by
  let G := primarySubgroup (PointSha (shortCurve E.out)) p
  let : Finite (killedSubgroup G p) := by
    simpa only [pow_one] using primarySha_finite_layer hC hred hI hG C hf E p hp 1
  exact primary_group_decomposition p (Nat.card (killedSubgroup G p)) G rfl
    (fun x => ⟨x.property.choose,Subtype.ext x.property.choose_spec⟩)

end SelmerRank
