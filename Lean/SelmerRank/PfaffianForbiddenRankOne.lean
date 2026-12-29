import SelmerRank.PfaffianSingularCharts

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem pfaffian_pattern3_top_entries (A : AlternatingFive F) (h : PfaffianForbiddenPattern A 2)
    (t : PfaffianCoordinates F) (ht : t 4=0) :
    pfaffianEvaluation A t 0 1=0 ∧ pfaffianEvaluation A t 0 2=0 ∧ pfaffianEvaluation A t 1 2=0 := by
  refine ⟨?_,?_,?_⟩
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (h 0 (by decide))
    · exact Or.inr (h 10 (by decide))
    · exact Or.inr (h 20 (by decide))
    · exact Or.inr (h 30 (by decide))
    · exact Or.inl ht
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (h 1 (by decide))
    · exact Or.inr (h 11 (by decide))
    · exact Or.inr (h 21 (by decide))
    · exact Or.inr (h 31 (by decide))
    · exact Or.inl ht
  · apply pfaffianEntry_zero_of_support
    intro a
    fin_cases a
    · exact Or.inr (h 4 (by decide))
    · exact Or.inr (h 14 (by decide))
    · exact Or.inr (h 24 (by decide))
    · exact Or.inr (h 34 (by decide))
    · exact Or.inl ht

/-- Every projective ratio between the last two columns produces a
nonzero point in the hyperplane t5=0 of the third forbidden pattern.
Smoothness excludes their simultaneous vanishing. -/
theorem pfaffian_pattern3_has_ratio (A : AlternatingFive F) (h : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 2) (a : F) :
    ∃ t : PfaffianCoordinates F, t≠0 ∧ t 4=0 ∧ pfaffianCurvePoint A t ∧
      (∀ i : Fin 3, pfaffianEvaluation A t (i.castLE (by decide)) 3 =
        a*pfaffianEvaluation A t (i.castLE (by decide)) 4) ∧
      ∃ i : Fin 3, pfaffianEvaluation A t (i.castLE (by decide)) 4≠0 := by
  let L : Fin 4 → PfaffianCoordinates F →ₗ[F] F :=
    ![LinearMap.proj 4,pfaffianEntryLinear A 0 3-a•pfaffianEntryLinear A 0 4,
      pfaffianEntryLinear A 1 3-a•pfaffianEntryLinear A 1 4,
      pfaffianEntryLinear A 2 3-a•pfaffianEntryLinear A 2 4]
  obtain ⟨t,ht,ht'⟩ := pfaffianLinearKernel_has_nonzero 4 (by decide) L
  have h4 : t 4=0 := ht' 0
  obtain ⟨h01,h02,h12⟩ := pfaffian_pattern3_top_entries A hp t h4
  have hratio (i : Fin 3) : pfaffianEvaluation A t (i.castLE (by decide)) 3 =
      a*pfaffianEvaluation A t (i.castLE (by decide)) 4 := by
    have h := ht' i.succ
    fin_cases i <;> simp [L,pfaffianEntryLinear_apply,sub_eq_zero,smul_eq_mul] at h <;> exact h
  have h03 := hratio 0
  have h13 := hratio 1
  have h23 := hratio 2
  change pfaffianEvaluation A t 0 3=a*pfaffianEvaluation A t 0 4 at h03
  change pfaffianEvaluation A t 1 3=a*pfaffianEvaluation A t 1 4 at h13
  change pfaffianEvaluation A t 2 3=a*pfaffianEvaluation A t 2 4 at h23
  refine ⟨t,ht,h4,?_,hratio,?_⟩
  · simp [pfaffianCurvePoint,pfaffianFour,h01,h02,h12,h03,h13,h23]
    exact ⟨by ring,by ring,by ring⟩
  · by_contra hn
    push Not at hn
    have h04 := hn 0
    have h14 := hn 1
    have h24 := hn 2
    change pfaffianEvaluation A t 0 4=0 at h04
    change pfaffianEvaluation A t 1 4=0 at h14
    change pfaffianEvaluation A t 2 4=0 at h24
    rw [h04,mul_zero] at h03
    rw [h14,mul_zero] at h13
    rw [h24,mul_zero] at h23
    exact pfaffian_singular_last_entry A h t ht h01 h02 h03 h04 h12 h13 h14 h23 h24
      (LinearMap.proj 4) 0 (fun s hs _=>pfaffian_pattern3_top_entries A hp s hs)

theorem pfaffian_forbidden_3 [Infinite F] (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A) (hs : PfaffianTangentRegular A)
    (hp : PfaffianForbiddenPattern A 2) : False := by
  let t := fun a : F=>(pfaffian_pattern3_has_ratio A hs hp a).choose
  have spec (a : F) := (pfaffian_pattern3_has_ratio A hs hp a).choose_spec
  let f := fun a : F=>Projectivization.mk F (t a) (spec a).1
  have hi : Function.Injective f := by
    intro a b he
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp he
    obtain ⟨i,hi⟩ := (spec b).2.2.2.2
    let j : Fin 5 := i.castLE (by decide)
    have hentry (k : Fin 5) : pfaffianEvaluation A (t a) j k=(c:F)*pfaffianEvaluation A (t b) j k := by
      rw [← pfaffianEntryLinear_apply,← hc]
      change pfaffianEntryLinear A j k ((c:F)•t b)=_
      rw [map_smul,smul_eq_mul,pfaffianEntryLinear_apply]
    have ha := (spec a).2.2.2.1 i
    have hb := (spec b).2.2.2.1 i
    change pfaffianEvaluation A (t a) j 3=a*pfaffianEvaluation A (t a) j 4 at ha
    change pfaffianEvaluation A (t b) j 3=b*pfaffianEvaluation A (t b) j 4 at hb
    rw [hentry 3,hentry 4,hb] at ha
    apply mul_right_cancel₀ (mul_ne_zero c.ne_zero hi)
    linear_combination -ha
  have hfinite := h (LinearMap.proj 4) (pfaffianCoordProjection_ne_zero 4)
  apply (Set.infinite_range_of_injective hi)
  apply hfinite.subset
  rintro p ⟨a,rfl⟩
  exact ⟨t a,(spec a).1,⟨(spec a).2.2.1,(spec a).2.1⟩,rfl⟩

end SelmerRank
