import SelmerRank.HigherTransportHom

/-! A single geometric section for each retained pair supplies the
rational orbit injection and the stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}
    {G₀ G V₀ V : Type} [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V]

theorem transporter_smul (D : TranslationData W m G₀ G V₀ V)
    {c : TorsionCocycle W m} {x : V₀} {t : G} (ht : Transporter D c x t) (g : G₀) :
    Transporter D c (g • x) (D.j g * t) :=
  ⟨by rw [mul_smul,ht.1,D.equivariant],fun σ => by rw [map_mul,D.fixed,ht.2,mul_assoc]⟩

variable [CharZero K]
theorem retained_orbits_kept [NumberField K] (hC : LocalConductorInput K) (m : ℕ)
    (U : ℝ → IsoClass K → ℝ) (a : ClassGroup (𝓞 K))
    (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (D : ∀ p : ↥(kept hC m U a S b X Z), TranslationData (shortCurve p.val) m G₀ G V₀ V)
    (p : V₀ → Fin 2 → K) (hp : ∀ g : G₀, ∀ y, p (g • y) = p y)
    (x : Retained hC m U a S b X Z → V₀)
    (hx : ∀ i, p (x i) 0 = i.1.val.val.1 ∧ p (x i) 1 = i.1.val.val.2)
    (ht : ∀ i, ∃ t, Transporter (D i.1) (retainedCocycle m hC U a S b X Z i) (x i) t) :
    (∀ i j, x i ∈ MulAction.orbit G₀ (x j) → i = j) ∧
      ∀ i, Nat.card (stabilizer G₀ (x i)) = 1 := by
  constructor
  · rintro ⟨u,r⟩ ⟨v,s⟩ ⟨g,hg⟩
    have h₁ := hx ⟨u,r⟩
    have h₂ := hx ⟨v,s⟩
    change g • x ⟨v,s⟩ = x ⟨u,r⟩ at hg
    rw [←hg,hp] at h₁
    have he : u = v := Subtype.ext (Subtype.ext (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)))
    subst v
    have hc := transporter_class (D u) (ht ⟨u,s⟩).choose_spec (ht ⟨u,r⟩).choose_spec g hg
    rw [retained_class,retained_class] at hc
    have hh := (toPair m u.val).injective (Subtype.ext hc)
    exact congrArg (Sigma.mk u) (Subtype.ext hh.symm)
  · intro i
    exact transporter_stabilizer _ (ht i).choose_spec (retained_torsion m hC U a S b X Z i)


end SelmerRank.HigherSiegel
