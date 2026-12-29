import SelmerRank.HigherPfaffianKummer
import SelmerRank.HigherPfaffianReal
import SelmerRank.HigherQuadricArchClass

/-! Soluble orbits at an archimedean field are represented by the
standard degree-five section, with the rational torsion as stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open WeierstrassCurve MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherWeilNormalized HigherLocalModels QuarticPoint
attribute [local instance] PfaffianAdelicAction.action
variable (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    {F : Type} [NontriviallyNormedField F] [CharZero F] (z : Fin 2 → F) (hz : regular z)
local notation "W" => QuarticArchChart.shortCurve z
local notation "S" => {x : Fin 50 → F // invFive hD N₀ x = z ∧ solubleFive x}

include hInv hB hz in
theorem pfaffian_arch_class :
    ∃ P : S → (W).toAffine.Point, ∀ x y : S,
      Nonempty ({g : GroupFive F // g • x.val = y.val} ≃
        {R : (W).toAffine.Point // 5 • R = P y - P x}) := by
  let := QuarticArchChart.shortCurve_elliptic z hz
  have h (x : S) : ∃ (P : (W).toAffine.Point) (A : GeometricPoints W) (ha : 5 • A = rationalPointMap W P)
      (t : GroupFive (AlgebraicClosure F)),
      Transporter (actualTranslationFive W) (kummerCocycle W P A ha) x.val t :=
    pfaffian_kummer_invariants W hInv hD N₀ hB x.val x.property.2 (congrFun x.property.1 0) (congrFun x.property.1 1)
  choose P A ha t ht using h
  exact ⟨P,fun x y => transport_hom (actualTranslationFive W) translation_base_injective
    (translation_five_fixed _ (pfaffianTranslations W)) _ _ _ _ _ _ (ht x) (ht y)⟩

theorem pfaffian_section_soluble {E : Type} [Field E] [CharZero E] (p : Fin 2 → E) :
    solubleFive (sectionFive p) := by
  let V : WeierstrassCurve E := ⟨0,0,0,p 0,p 1⟩
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  refine ⟨pfaffianPoint V 0,pfaffian_point_nonzero _ _,?_⟩
  rw [sectionFive,pfaffian_point_formula]
  simp [pfaffianPoint]

include hInv hB hz in
theorem pfaffian_arch_section (x : S)
    (h : ∀ P : (W).toAffine.Point, ∃ Q : (W).toAffine.Point, 5 • Q = P) :
    (Nat.card (stabilizer (GroupFive F) (sectionFive z)) =
      Nat.card {Q : (W).toAffine.Point // 5 • Q = 0}) ∧ ∃ g : GroupFive F, g • sectionFive z = x.val := by
  let y : S := ⟨sectionFive z,invFive_section hD N₀ z,pfaffian_section_soluble z⟩
  obtain ⟨P,hP⟩ := pfaffian_arch_class hInv hD N₀ hB z hz
  obtain ⟨e⟩ := hP y y
  rw [sub_self] at e
  obtain ⟨Q,hQ⟩ := h (P x - P y)
  let g := (hP y x).some.symm ⟨Q,hQ⟩
  exact ⟨Nat.card_congr e,g.val,g.property⟩

include hInv hB in
theorem pfaffian_real_arch (p : Fin 2 → ℝ) (hp : regular p)
    (x : Fin 50 → ℝ) (hx : invFive hD N₀ x = p) (hs : solubleFive x) :
    (5 ≤ Nat.card (stabilizer (GroupFive ℝ) (sectionFive p))) ∧
      ∃ g : GroupFive ℝ, g • sectionFive p = x := by
  let := QuarticArchChart.shortCurve_elliptic p hp
  obtain ⟨he,hg⟩ := pfaffian_arch_section hInv hD N₀ hB p hp ⟨x,hx,hs⟩ (real_five_surjective _)
  let : Finite (stabilizer (GroupFive ℝ) (sectionFive p)) := (PfaffianAdelicAction.stabilizer_section _ _).1
  let : Finite {Q : (QuarticArchChart.shortCurve p).toAffine.Point // 5 • Q = 0} :=
    Nat.finite_of_card_ne_zero (he ▸ Nat.card_pos.ne')
  exact ⟨he ▸ real_five_card _,hg⟩

include hInv hB in
theorem pfaffian_complex_arch (p : Fin 2 → ℂ) (hp : regular p)
    (x : Fin 50 → ℂ) (hx : invFive hD N₀ x = p) (hs : solubleFive x) :
    (25 ≤ Nat.card (stabilizer (GroupFive ℂ) (sectionFive p))) ∧
      ∃ g : GroupFive ℂ, g • sectionFive p = x := by
  let := QuarticArchChart.shortCurve_elliptic p hp
  obtain ⟨he,hg⟩ := pfaffian_arch_section hInv hD N₀ hB p hp ⟨x,hx,hs⟩ (shortFiveMultiplication_surjective _)
  exact ⟨le_of_eq (he.trans (shortFiveTorsion_card _)).symm,hg⟩

end SelmerRank.HigherSiegel
