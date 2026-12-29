import SelmerRank.CubicDenominators
import SelmerRank.CubicPointNormal

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.TernaryCubic
variable {F : Type} [Field F] [CharZero F]

/-- The rational section orbit is exactly the orbit of the second forbidden
coefficient pattern on the smooth locus. -/
def SectionEquivalent (f : TernaryCubic F) : Prop :=
  ∃ (g : GL (Fin 3) F) (A B : F), f.transform g.val = ofCoordinates (ternaryCubicWeierstrass A B)

theorem sectionEquivalent_of_pattern (f : TernaryCubic F)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (h0 : f.coordinates 0 = 0) (h1 : f.coordinates 1 = 0) (h3 : f.coordinates 3 = 0) :
    SectionEquivalent f := by
  let a := f.coordinates
  let b := a 2
  have hb : b ≠ 0 := fun h => hd (ternaryCubicDiscriminant_zero_first _ h0 h1 h)
  have hh : a 6 ≠ 0 := fun h => hd (ternaryCubicDiscriminant_zero_line _ h0 h1 h3 h)
  let d := a 4 / 2
  let e := -(a 5)/(2*b)
  let g := !![1,d,e;0,-b,0;0,0,1]
  have hg : g.det = -b := by simp [g,Matrix.det_fin_three]
  have he : f.transform g =
      pointed 0 (b^2*a 6) (d^2-b*a 7) (2*d*e+a 8) (e^2-a 9/b) := by
    apply eq_of_evalAt
    intro x y z
    rw [evalAt_transform,hg,evalAt_eq,pointed_eval]
    change f.coordinates 2 ≠ 0 at hb
    simp [g,d,e,b,a,h0,h1,h3]
    field_simp
    ring
  obtain ⟨m,hm,A,B,h⟩ := flex_normalize _ (d^2-b*a 7) (2*d*e+a 8) (e^2-a 9/b)
    (mul_ne_zero (pow_ne_zero 2 hb) hh)
  have hgm : (g*m).det ≠ 0 := by
    rw [Matrix.det_mul,hg]
    exact mul_ne_zero (neg_ne_zero.mpr hb) hm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (g*m) hgm,A,B,?_⟩
  change f.transform (g*m) = _
  rwa [←transform_mul,he]


omit [CharZero F] in
theorem SectionEquivalent.transform {f : TernaryCubic F} (h : SectionEquivalent f)
    (g : GL (Fin 3) F) : SectionEquivalent (f.transform g.val) := by
  obtain ⟨m,A,B,hm⟩ := h
  refine ⟨g⁻¹*m,A,B,?_⟩
  rw [transform_mul,←Units.val_mul,mul_inv_cancel_left,hm]

omit [CharZero F] in
theorem sectionEquivalent_transform_iff (f : TernaryCubic F) (g : GL (Fin 3) F) :
    SectionEquivalent (f.transform g.val) ↔ SectionEquivalent f := by
  refine ⟨fun h => ?_,fun h => h.transform g⟩
  have h' := h.transform g⁻¹
  rwa [transform_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,transform_one] at h'

theorem pattern_of_sectionEquivalent (f : TernaryCubic F) (h : SectionEquivalent f) :
    ∃ g : GL (Fin 3) F, (f.transform g.val).coordinates 0 = 0 ∧
      (f.transform g.val).coordinates 1 = 0 ∧ (f.transform g.val).coordinates 3 = 0 := by
  obtain ⟨g,A,B,he⟩ := h
  let m := !![(0:F),1,0;1,0,0;0,0,1]
  have hm : m.det = -1 := by simp [m,Matrix.det_fin_three]
  have h' : (ofCoordinates (ternaryCubicWeierstrass A B)).transform m = pointed 0 1 0 A B := by
    apply eq_of_evalAt
    intro x y z
    rw [evalAt_transform,hm,evalAt_ofCoordinates,pointed_eval]
    simp [m,ternaryCubicWeierstrass]
    ring
  refine ⟨g*GeneralLinearGroup.mkOfDetNeZero m (hm.trans_ne (neg_ne_zero.mpr one_ne_zero)),?_⟩
  rw [Units.val_mul,←transform_mul,he]
  change ((ofCoordinates (ternaryCubicWeierstrass A B)).transform m).coordinates 0 = 0 ∧
    ((ofCoordinates (ternaryCubicWeierstrass A B)).transform m).coordinates 1 = 0 ∧
    ((ofCoordinates (ternaryCubicWeierstrass A B)).transform m).coordinates 3 = 0
  rw [h',pointed,coordinates_ofCoordinates]
  exact ⟨rfl,rfl,rfl⟩

variable {K : Type} [Field K] [NumberField K]

theorem cuspGood_of_nonsection (f : TernaryCubic K) (hdisc : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (h : ¬SectionEquivalent f) : f.CuspGood := by
  intro U hzero b hb hsub
  simp only [cuspData3,List.mem_cons,List.not_mem_nil,or_false] at hb
  have hz (i : ℕ) (hi : i ∈ b) : ternaryCubicModelCoeff f.coordinates i = 0 := hzero i (hsub hi)
  rcases hb with rfl | rfl
  · exact hdisc (ternaryCubicDiscriminant_zero_first _ (hz 0 (by decide))
      (hz 1 (by decide)) (hz 2 (by decide)))
  · exact h (sectionEquivalent_of_pattern _ hdisc (hz 0 (by decide))
      (hz 1 (by decide)) (hz 3 (by decide)))

theorem all_cuspGood_iff_nonsection (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    (∀ g : GL (Fin 3) K, (f.transform g.val).CuspGood) ↔ ¬SectionEquivalent f := by
  constructor
  · intro hh he
    obtain ⟨g,h0,h1,h3⟩ := pattern_of_sectionEquivalent _ he
    apply hh g {0,1,3} _ {0,1,3} (by decide) (Finset.Subset.refl _)
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h3
  · intro he g
    exact cuspGood_of_nonsection _ ((transform_disc v hInv f g.val g.det_ne_zero).trans_ne hd)
      (fun h => he ((sectionEquivalent_transform_iff _ g).mp h))

end SelmerRank.TernaryCubic
