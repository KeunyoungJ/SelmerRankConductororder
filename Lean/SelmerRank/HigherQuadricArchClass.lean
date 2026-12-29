import SelmerRank.HigherQuadricKummer
import SelmerRank.HigherQuadricRealRoots
import SelmerRank.HigherQuadricRealDivision
import SelmerRank.QuarticArchWindowMass

/-! The orbit of a soluble model over an archimedean field is detected
by a division class. Its stabilizer is the rational four-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open WeierstrassCurve MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized HigherLocalModels QuarticPoint
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [NontriviallyNormedField F] [CharZero F]
    (z : Fin 2 → F) (hz : regular z)
local notation "W" => QuarticArchChart.shortCurve z
local notation "S" => {x : Fin 20 → F // invFour x = z ∧ solubleFour x}

include hz in
theorem quadric_arch_class :
    ∃ P : S → (W).toAffine.Point, ∀ x y : S,
      Nonempty ({g : GroupFour F // g • x.val = y.val} ≃
        {R : (W).toAffine.Point // 4 • R = P y - P x}) := by
  let := QuarticArchChart.shortCurve_elliptic z hz
  have h (x : S) : ∃ (P : (W).toAffine.Point) (A : GeometricPoints W) (ha : 4 • A = rationalPointMap W P)
      (t : GroupFour (AlgebraicClosure F)),
      Transporter (actualTranslationFour W) (kummerCocycle W P A ha) x.val t :=
    quadric_kummer_invariants W x.val x.property.2 (congrFun x.property.1 0) (congrFun x.property.1 1)
  choose P A ha t ht using h
  exact ⟨P,fun x y => transport_hom (actualTranslationFour W) translation_base_injective
    (translation_four_fixed _ (quadricTranslations W)) _ _ _ _ _ _ (ht x) (ht y)⟩

include hz in
theorem quadric_arch_stabilizer (x : S) :
    Nat.card (stabilizer (GroupFour F) x.val) = Nat.card {R : (W).toAffine.Point // 4 • R = 0} := by
  obtain ⟨P,hP⟩ := quadric_arch_class z hz
  obtain ⟨e⟩ := hP x x
  rw [sub_self] at e
  exact Nat.card_congr e

omit [NontriviallyNormedField F] in
theorem quadric_section_soluble {E : Type} [Field E] [CharZero E] (p : Fin 2 → E) :
    solubleFour (sectionFour p) := by
  let V : WeierstrassCurve E := ⟨0,0,0,p 0,p 1⟩
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  refine ⟨quadricPoint V 0,quadric_point_nonzero _ _,?_⟩
  rw [sectionFour,quadric_point_formula]
  simp [quadricPoint]

include hz in
theorem quadric_complex_arch [IsAlgClosed F] (x : S) :
    (16 ≤ Nat.card (stabilizer (GroupFour F) (sectionFour z))) ∧
      ∃ g : GroupFour F, g • sectionFour z = x.val := by
  let y : S := ⟨sectionFour z,invFour_section z,quadric_section_soluble z⟩
  let := QuarticArchChart.shortCurve_elliptic z hz
  refine ⟨?_,?_⟩
  · change 16 ≤ Nat.card (stabilizer (GroupFour F) y.val)
    rw [quadric_arch_stabilizer z hz y]
    have h := shortGeometricMultiplication_products W 2 0 0
    exact le_of_eq (by simpa using h.2.2.symm)
  · obtain ⟨P,hP⟩ := quadric_arch_class z hz
    obtain ⟨R,hR⟩ := geometric_doubling_surjective W (P x - P y)
    obtain ⟨T,hT⟩ := geometric_doubling_surjective W R
    have he : 4 • T = P x - P y := by rw [show (4:ℕ)=2*2 by rfl,mul_nsmul]; exact (congrArg (fun a => 2 • a) hT).trans hR
    let g := (hP y x).some.symm ⟨T,he⟩
    exact ⟨g.val,g.property⟩

theorem quadric_real_torsion (p : Fin 2 → ℝ) (hp : regular p) :
    (if threeReal (p 0) (p 1) then 8 else 4) ≤
      Nat.card {R : (QuarticArchChart.shortCurve p).toAffine.Point // 4 • R = 0} := by
  let V := QuarticArchChart.shortCurve p
  let := QuarticArchChart.shortCurve_elliptic p hp
  let : Finite (killedSubgroup V.toAffine.Point 2) := twoTorsion_finite V
  let : Finite {R : V.toAffine.Point // 4 • R = 0} := killed_primePower_finite 2 2
  obtain ⟨i⟩ := real_four_injection V
  have he := Nat.card_le_card_of_injective i i.injective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at he
  by_cases h : threeReal (p 0) (p 1)
  · rw [ite_eq_left h]
    rw [torsion_card_real_pos V ((threeReal_iff V).mp h)] at he
    exact he
  · rw [ite_eq_right h]
    have hn := isUnit_iff_ne_zero.mp (show IsUnit V.Δ from WeierstrassCurve.IsElliptic.isUnit)
    have hd : V.Δ < 0 := lt_of_le_of_ne (le_of_not_gt (fun q => h ((threeReal_iff V).mpr q))) hn
    rw [torsion_card_real_neg V hd] at he
    exact he

theorem quadric_real_negative (p : Fin 2 → ℝ) (hp : regular p) (hn : ¬threeReal (p 0) (p 1))
    (x : Fin 20 → ℝ) (hx : invFour x = p) (hs : solubleFour x) :
    (4 ≤ Nat.card (stabilizer (GroupFour ℝ) (sectionFour p))) ∧
    ∃ g : GroupFour ℝ, g • sectionFour p = x := by
  let V := QuarticArchChart.shortCurve p
  let := QuarticArchChart.shortCurve_elliptic p hp
  let y := (⟨sectionFour p,invFour_section p,quadric_section_soluble p⟩ :
    {y : Fin 20 → ℝ // invFour y = p ∧ solubleFour y})
  let u := (⟨x,hx,hs⟩ : {y : Fin 20 → ℝ // invFour y = p ∧ solubleFour y})
  refine ⟨?_,?_⟩
  · change 4 ≤ Nat.card (stabilizer (GroupFour ℝ) y.val)
    rw [quadric_arch_stabilizer p hp y]
    simpa [hn] using quadric_real_torsion p hp
  · obtain ⟨P,hP⟩ := quadric_arch_class p hp
    have hd : V.Δ < 0 := lt_of_le_of_ne (le_of_not_gt (fun q => hn ((threeReal_iff V).mpr q)))
      (isUnit_iff_ne_zero.mp (show IsUnit V.Δ from WeierstrassCurve.IsElliptic.isUnit))
    obtain ⟨R,hR⟩ := (real_four_class V (P u) (P y)).mp ((real_orbit_neg V hd _).trans
      (real_orbit_neg V hd _).symm)
    let g := (hP y u).some.symm ⟨R,hR⟩
    exact ⟨g.val,g.property⟩

theorem quadric_real_positive (p : Fin 2 → ℝ) (hp : regular p) (hn : threeReal (p 0) (p 1))
    (x : Fin 20 → ℝ) (hx : invFour x = p) (hs : solubleFour x) :
    ∃ b : Bool, (8 ≤ Nat.card (stabilizer (GroupFour ℝ) (rootBranch b p))) ∧
      ∃ g : GroupFour ℝ, g • rootBranch b p = x := by
  let V := QuarticArchChart.shortCurve p
  let := QuarticArchChart.shortCurve_elliptic p hp
  let y (b : Bool) := (⟨rootBranch b p,HigherRecord.root_invariant b p hn,root_branch_soluble b p⟩ :
    {y : Fin 20 → ℝ // invFour y = p ∧ solubleFour y})
  let u := (⟨x,hx,hs⟩ : {y : Fin 20 → ℝ // invFour y = p ∧ solubleFour y})
  obtain ⟨P,hP⟩ := quadric_arch_class p hp
  obtain ⟨t⟩ := realRoot_triple V ((threeReal_iff V).mp hn)
  let f := fun b => t.orbitEquiv.symm (pointOrbit V (P (y b)))
  have he : f true ≠ f false := by
    intro h
    have h' := t.orbitEquiv.symm.injective h
    obtain ⟨R,hR⟩ := (real_four_class V _ _).mp h'.symm
    let g := (hP (y true) (y false)).some.symm ⟨R,hR⟩
    exact root_branch_distinct p hn ⟨g.val,g.property⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (he h.symm).elim
    · exact (he h).elim
    · rfl
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hf (t.orbitEquiv.symm (pointOrbit V (P u)))
  obtain ⟨R,hR⟩ := (real_four_class V _ _).mp (t.orbitEquiv.symm.injective hb).symm
  let g := (hP (y b) u).some.symm ⟨R,hR⟩
  refine ⟨b,?_,g.val,g.property⟩
  change 8 ≤ Nat.card (stabilizer (GroupFour ℝ) (y b).val)
  rw [quadric_arch_stabilizer p hp (y b)]
  simpa [hn] using quadric_real_torsion p hp

end SelmerRank.HigherSiegel
