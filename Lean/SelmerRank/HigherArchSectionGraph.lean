import SelmerRank.HigherArchSectionCut
import SelmerRank.HigherArchRing

/-! Graphs at one place for the standard sections and both choices of
the outer real root. The root can be read from one coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open QuarticPoint HigherWeilNormalized
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem section_real_four (A B : E → ℝ) (Y : E → Fin 20 → ℝ)
    (ha : RealExpScalar E A) (hb : RealExpScalar E B)
    (hy : ∀ i, RealExpScalar E (fun z => Y z i)) :
    RealExpRegion E (fun z => Y z = sectionFour ![A z,B z]) := by
  simp_rw [funext_iff]
  refine RealExpRegion.all _ fun i => RealExpRegion.eq (hy i) ?_
  fin_cases i <;> first | exact (RealExpScalar.const (-2)).mul hb | exact ha.neg | exact RealExpScalar.const _

theorem section_real_five (A B : E → ℝ) (Y : E → Fin 50 → ℝ)
    (ha : RealExpScalar E A) (hb : RealExpScalar E B)
    (hy : ∀ i, RealExpScalar E (fun z => Y z i)) :
    RealExpRegion E (fun z => Y z = sectionFive ![A z,B z]) := by
  simp_rw [funext_iff]
  refine RealExpRegion.all _ fun i => RealExpRegion.eq (hy i) ?_
  fin_cases i <;> first | exact hb.neg | exact ha.neg | exact RealExpScalar.const _

theorem section_complex_four (A B : E → ℂ) (Y : E → Fin 20 → ℂ)
    (ha : RealExpComplex E A) (hb : RealExpComplex E B)
    (hy : ∀ i, RealExpComplex E (fun z => Y z i)) :
    RealExpRegion E (fun z => Y z = sectionFour ![A z,B z]) := by
  simp_rw [funext_iff,Complex.ext_iff]
  refine RealExpRegion.all _ fun i => ?_
  have hs : RealExpComplex E (fun z => sectionFour ![A z,B z] i) := by
    have hna : RealExpComplex E (fun z => -A z) := by simpa only [zero_sub] using (RealExpComplex.const (E:=E) 0).sub ha
    fin_cases i <;> first | exact RealExpComplex.const _ | exact (RealExpComplex.const (-2)).mul hb | exact hna
  exact (RealExpRegion.eq (hy i).1 hs.1).and (RealExpRegion.eq (hy i).2 hs.2)

theorem section_complex_five (A B : E → ℂ) (Y : E → Fin 50 → ℂ)
    (ha : RealExpComplex E A) (hb : RealExpComplex E B)
    (hy : ∀ i, RealExpComplex E (fun z => Y z i)) :
    RealExpRegion E (fun z => Y z = sectionFive ![A z,B z]) := by
  simp_rw [funext_iff,Complex.ext_iff]
  refine RealExpRegion.all _ fun i => ?_
  have hs : RealExpComplex E (fun z => sectionFive ![A z,B z] i) := by
    have hna : RealExpComplex E (fun z => -A z) := by simpa only [zero_sub] using (RealExpComplex.const (E:=E) 0).sub ha
    have hnb : RealExpComplex E (fun z => -B z) := by simpa only [zero_sub] using (RealExpComplex.const (E:=E) 0).sub hb
    fin_cases i <;> first | exact RealExpComplex.const _ | exact hnb | exact hna
  exact (RealExpRegion.eq (hy i).1 hs.1).and (RealExpRegion.eq (hy i).2 hs.2)


theorem section_real_root (b : Bool) (A B : E → ℝ) (Y : E → Fin 20 → ℝ)
    (ha : RealExpScalar E A) (hb : RealExpScalar E B)
    (hy : ∀ i, RealExpScalar E (fun z => Y z i)) :
    RealExpRegion E (fun z => threeReal (A z) (B z) ∧ Y z = rootBranch b ![A z,B z]) := by
  let u := fun z => -(Y z 11) / 3
  have hu : RealExpScalar E u := (hy 11).neg.div (RealExpScalar.const 3)
  have h₁ : RealExpRegion E (fun z => threeReal (A z) (B z) ∧ u z = rootParam b ![A z,B z] 1) := by
    cases b
    · exact archLeast_graph_definable ha hb hu
    · have h := archLeast_graph_definable ha hb.neg hu.neg
      simpa [threeReal,rootParam,neg_eq_iff_eq_neg] using h
  have h₂ : RealExpRegion E (fun z => Y z = rootSection (A z) (u z)) := by
    simp_rw [funext_iff]
    refine RealExpRegion.all _ fun i => RealExpRegion.eq (hy i) ?_
    fin_cases i <;> first
      | exact (RealExpScalar.const (-2)).mul (((RealExpScalar.const 3).mul (hu.pow 2)).add ha)
      | exact (RealExpScalar.const (-3)).mul hu
      | exact RealExpScalar.const _
  convert h₁.and h₂ using 1
  funext z
  apply propext
  have a : rootParam b ![A z,B z] 0 = A z := by cases b <;> rfl
  constructor
  · rintro ⟨hz,h⟩
    have e := congrFun h 11
    change Y z 11 = -3 * rootParam b ![A z,B z] 1 at e
    have eu : u z = rootParam b ![A z,B z] 1 := by
      dsimp only [u]
      rw [e]
      ring
    exact ⟨⟨hz,eu⟩,h.trans (congrArg₂ rootSection a eu.symm)⟩
  · rintro ⟨⟨hz,eu⟩,h⟩
    exact ⟨hz,h.trans (congrArg₂ rootSection a.symm eu)⟩

end SelmerRank.HigherSiegel
