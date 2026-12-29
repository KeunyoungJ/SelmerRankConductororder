import SelmerRank.HigherLocalBound
import SelmerRank.HigherTransportRetained

/-! A Kummer representative for each soluble model supplies the local
orbit injection and its stabilizer, without assuming all division
classes have integral representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherLocalComparison
open HigherSiegel WeilPairAction HigherWeilNormalized HigherWeilOrbitAtlas HigherWeilIntegralWeight
open HigherWeilDisintegration HigherWeilLocalFactor
variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
    (C : Chart (LocalField v) N G m n k d)
    (p : (Fin d → LocalField v) → (Fin 2 → LocalField v))
    (S : Set (Fin d → LocalField v)) (r : ℕ)
    (z : Fin 2 → LocalField v)
local instance transportChar : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem local_bound_of_hom (B : Set (Fin 2 → LocalField v)) (hb : ∀ z ∈ B, regular z)
    (h : ∀ z (hz : z ∈ B), letI := quarticLocalShortCurve_elliptic v z (hb z hz)
      ∃ P : {x // x ∈ S ∧ p x = z} → (quarticLocalShortCurve v z).toAffine.Point,
        ∀ x y : {x // x ∈ S ∧ p x = z}, Nonempty ({g : G // C.act g x.val = y.val} ≃
          {T : (quarticLocalShortCurve v z).toAffine.Point // r • T = P y - P x})) :
    Bound v C p S r B := by
  intro z hz
  let := quarticLocalShortCurve_elliptic v z (hb z hz)
  obtain ⟨P,hP⟩ := h z hz
  refine ⟨hb z hz,?_,fun x hx h₁ => ?_⟩
  · let Y := HigherWeilGluing.fiber p (label v C) S z
    have he (y : Y) : ∃ x : {x // x ∈ S ∧ p x = z}, label v C x.val = y.val := by
      obtain ⟨x,hx,he⟩ := y.property
      exact ⟨⟨x,hx⟩,he⟩
    choose x hx using he
    refine ⟨⟨fun y => QuotientAddGroup.mk (P (x y)),fun y y' hq => ?_⟩⟩
    obtain ⟨t,ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
    let g := (hP (x y') (x y)).some.symm ⟨t,ht⟩
    exact Subtype.ext ((hx y).symm.trans (((label_eq v C _ _).mpr ⟨g.val,g.property⟩).trans (hx y')))
  · let a : {x // x ∈ S ∧ p x = z} := ⟨x,hx,h₁⟩
    obtain ⟨e⟩ := hP a a
    rw [sub_self] at e
    exact Nat.card_congr e

theorem local_hom_of_transport {H V : Type} [Group H] [MulAction H V]
    [MulAction G (Fin d → LocalField v)] (D : TranslationData (quarticLocalShortCurve v z) r G H (Fin d → LocalField v) V)
    (hact : ∀ g x, g • x = C.act g x)
    (hinj : Function.Injective D.base)
    (hfixed : ∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j)
    (h : ∀ x : {x // x ∈ S ∧ p x = z}, ∃ (P : (quarticLocalShortCurve v z).toAffine.Point) (A : GeometricPoints (quarticLocalShortCurve v z))
      (ha : r • A = rationalPointMap (quarticLocalShortCurve v z) P) (t : H),
      Transporter D (kummerCocycle (quarticLocalShortCurve v z) P A ha) x.val t) :
    ∃ P : {x // x ∈ S ∧ p x = z} → (quarticLocalShortCurve v z).toAffine.Point,
      ∀ x y : {x // x ∈ S ∧ p x = z}, Nonempty ({g : G // C.act g x.val = y.val} ≃
        {T : (quarticLocalShortCurve v z).toAffine.Point // r • T = P y - P x}) := by
  choose P A ha t ht using h
  refine ⟨P,fun x y => ?_⟩
  simp only [←hact]
  exact transport_hom D hinj hfixed (P x) (P y) (A x) (A y) (ha x) (ha y) (ht x) (ht y)

end SelmerRank.HigherLocalComparison
