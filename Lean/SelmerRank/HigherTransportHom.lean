import SelmerRank.HigherTransporter

/-! Rational changes of model correspond to division points of the
difference of the two Kummer representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} {m : ℕ}
    {G₀ G V₀ V : Type} [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V]
    (D : TranslationData W m G₀ G V₀ V)

theorem transport_hom (hb : Function.Injective D.base)
    (hfixed : ∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j)
    (P R : W.toAffine.Point) (A B : GeometricPoints W)
    (ha : m • A = rationalPointMap W P) (hb' : m • B = rationalPointMap W R)
    {x y : V₀} {t u : G}
    (ht : Transporter D (kummerCocycle W P A ha) x t)
    (hu : Transporter D (kummerCocycle W R B hb') y u) :
    Nonempty ({g : G₀ // g • x = y} ≃ {T : W.toAffine.Point // m • T = R-P}) := by
  let X := {g : G₀ // g • x = y}
  let Y := {T : W.toAffine.Point // m • T = R-P}
  let rel (g : X) (T : Y) :=
    ∃ L : GeometricTorsion W m, (D.ρ L).val = u⁻¹ * D.j g.val * t ∧
      L.val = rationalPointMap W T.val + A - B
  have hs (g : X) : ∃ T, rel g T := by
    obtain ⟨L,hL,e⟩ := transporter_difference D ht hu g.val g.property
    have hfix : ∀ σ : GaloisAut K, galoisPointMap W σ (L.val - A + B) = L.val - A + B := by
      intro σ
      have he := e σ
      change coboundary W A σ = coboundary W B σ + coboundary W L.val σ at he
      simp only [coboundary,map_add,map_sub] at he ⊢
      rw [show galoisPointMap W σ L.val = galoisPointMap W σ A - A - (galoisPointMap W σ B - B) + L.val by rw [he]; abel]
      abel
    obtain ⟨T,hT⟩ := (rationalPointMap_range_iff_fixed W _).mpr hfix
    have hT' : m • T = R-P := by
      apply rationalPointMap_injective W
      rw [map_nsmul,map_sub,hT,nsmul_add,nsmul_sub,L.property,ha,hb']
      abel
    exact ⟨⟨T,hT'⟩,L,hL,by rw [hT]; abel⟩
  have hp (T : Y) : ∃ g, rel g T := by
    let L := rationalPointMap W T.val + A - B
    have hL : m • L = 0 := by
      rw [show L = _ from rfl,nsmul_sub,nsmul_add,←map_nsmul,T.property,map_sub,ha,hb']
      abel
    have he : ∀ σ, (kummerCocycle W P A ha).val σ =
        (kummerCocycle W R B hb').val σ + coboundary W L σ := by
      intro σ
      change coboundary W A σ = coboundary W B σ + coboundary W L σ
      simp only [coboundary,L,map_add,map_sub,galoisPointMap_rational]
      abel
    obtain ⟨g,⟨hg,hr⟩,_⟩ := transporter_back D ht hu hb hfixed ⟨L,hL⟩ he
    exact ⟨⟨g,hg⟩,⟨L,hL⟩,hr,rfl⟩
  have he {g g' : X} {T T' : Y} (h : rel g T) (h' : rel g' T') : g = g' ↔ T = T' := by
    obtain ⟨L,hL,e⟩ := h
    obtain ⟨L',hL',e'⟩ := h'
    constructor
    · intro hg
      have hh : L = L' := D.ρ.injective (Subtype.ext (hL.trans (by rw [hg,←hL'])))
      rw [hh,e'] at e
      exact Subtype.ext ((rationalPointMap_injective W) (add_right_cancel (sub_left_inj.mp e)).symm)
    · intro hT
      have hh : L = L' := Subtype.ext (e.trans (by rw [hT,←e']))
      rw [hh,hL'] at hL
      exact Subtype.ext (D.inj (mul_left_cancel (mul_right_cancel hL.symm)))
  refine ⟨Equiv.ofBijective (fun g => (hs g).choose) ⟨fun g g' h => (he (hs g).choose_spec
    (hs g').choose_spec).mpr h,fun T => ?_⟩⟩
  obtain ⟨g,hg⟩ := hp T
  exact ⟨g,(he (hs g).choose_spec hg).mp rfl⟩


theorem retained_orbits [NumberField K] (hC : LocalConductorInput K) (m : ℕ)
    (U : ℝ → IsoClass K → ℝ) (a : ClassGroup (𝓞 K))
    (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (D : ∀ p : Pair K, TranslationData (shortCurve p) m G₀ G V₀ V)
    (p : V₀ → Fin 2 → K) (hp : ∀ g : G₀, ∀ y, p (g • y) = p y)
    (x : Retained hC m U a S b X Z → V₀)
    (hx : ∀ i, p (x i) 0 = i.1.val.val.1 ∧ p (x i) 1 = i.1.val.val.2)
    (ht : ∀ i, ∃ t, Transporter (D i.1.val) (retainedCocycle m hC U a S b X Z i) (x i) t) :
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
    have hc := transporter_class (D u.val) (ht ⟨u,s⟩).choose_spec (ht ⟨u,r⟩).choose_spec g hg
    rw [retained_class,retained_class] at hc
    have hh := (toPair m u.val).injective (Subtype.ext hc)
    exact congrArg (Sigma.mk u) (Subtype.ext hh.symm)
  · intro i
    exact transporter_stabilizer _ (ht i).choose_spec (retained_torsion m hC U a S b X Z i)


theorem transport_fixed (hb : Function.Injective D.base)
    (hfixed : ∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j)
    {c : TorsionCocycle W m} {x : V₀} {t : G}
    (ht : Transporter D c x t) :
    Nonempty (stabilizer G₀ x ≃ {P : W.toAffine.Point // m • P = 0}) := by
  let X := stabilizer G₀ x
  let Y := {P : W.toAffine.Point // m • P = 0}
  let rel (g : X) (P : Y) :=
    ∃ L : GeometricTorsion W m, (D.ρ L).val = t⁻¹ * D.j g.val * t ∧
      L.val = rationalPointMap W P.val
  have hs (g : X) : ∃ P, rel g P := by
    obtain ⟨L,hL,h⟩ := transporter_difference D ht ht g.val g.property
    obtain ⟨P,hP⟩ := (rationalPointMap_range_iff_fixed W L.val).mpr fun σ =>
      sub_eq_zero.mp (by rw [←coboundary]; exact (add_eq_left.mp (h σ).symm))
    have hP' : m • P = 0 := by
      apply rationalPointMap_injective W
      rw [map_nsmul,hP,L.property,map_zero]
    exact ⟨⟨P,hP'⟩,L,hL,hP.symm⟩
  have hp (P : Y) : ∃ g, rel g P := by
    let L : GeometricTorsion W m := ⟨rationalPointMap W P.val,by rw [←map_nsmul,P.property,map_zero]⟩
    obtain ⟨g,⟨hg,hr⟩,_⟩ := transporter_back D ht ht hb hfixed L (fun σ => by
      simp [coboundary,L,galoisPointMap_rational])
    exact ⟨⟨g,hg⟩,L,hr,rfl⟩
  have he {g g' : X} {P P' : Y} (h : rel g P) (h' : rel g' P') : g = g' ↔ P = P' := by
    obtain ⟨L,hL,e⟩ := h
    obtain ⟨L',hL',e'⟩ := h'
    constructor
    · intro hg
      have hh : L = L' := D.ρ.injective (Subtype.ext (hL.trans (by rw [hg,←hL'])))
      rw [hh,e'] at e
      exact Subtype.ext ((rationalPointMap_injective W) e.symm)
    · intro hP
      have hh : L = L' := Subtype.ext (e.trans (by rw [hP,←e']))
      rw [hh,hL'] at hL
      exact Subtype.ext (D.inj (mul_left_cancel (mul_right_cancel hL.symm)))
  refine ⟨Equiv.ofBijective (fun g => (hs g).choose) ⟨fun g g' h => (he (hs g).choose_spec
    (hs g').choose_spec).mpr h,fun P => ?_⟩⟩
  obtain ⟨g,hg⟩ := hp P
  exact ⟨g,(he (hs g).choose_spec hg).mp rfl⟩

end SelmerRank.HigherSiegel
