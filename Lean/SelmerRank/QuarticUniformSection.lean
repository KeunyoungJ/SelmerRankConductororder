import SelmerRank.QuarticSectionRoot

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint

/-- The real and complex identity representatives at scale s. -/
def archTrivialSection {F : Type} [Field F] (A B s : F) : BinaryQuartic F :=
  (trivialQuartic (A/s^2) (B/s^3)).scaleCoeffs s

def archRealAllowed (A B : ℝ) (b : Bool) : Prop := b = true → threeReal A B

/-- The two real formulas, restricted to archRealAllowed in the orbit theorem. -/
def archRealSection (A B s : ℝ) (b : Bool) : BinaryQuartic ℝ :=
  if b then (pointQuartic (A/s^2) (archLeast A B/s) 0).scaleCoeffs s
  else archTrivialSection A B s

def archComplexSection (A B : ℂ) (s : ℝ) : BinaryQuartic ℂ := archTrivialSection A B s

theorem archLeast_scaled {A B s : ℝ} (h : threeReal A B) (hs : 0 < s) :
    IsLeast {x : ℝ | x^3 + (A/s^2)*x + B/s^3 = 0} (archLeast A B/s) := by
  rw [archLeast,dite_eq_left h]
  exact h.triple.some.scaledLeast s hs

theorem continuousAt_archRealSection (p : ℝ × ℝ × ℝ) (b : Bool)
    (hs : 0 < p.2.2) (hb : archRealAllowed p.1 p.2.1 b) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => (archRealSection z.1 z.2.1 z.2.2 b).coeffs) p := by
  have hn := hs.ne'
  apply continuousAt_pi.mpr
  intro i
  cases b
  · fin_cases i <;> simp [archRealSection,archTrivialSection,trivialQuartic,
      BinaryQuartic.scaleCoeffs,BinaryQuartic.coeffs] <;> fun_prop (disch := positivity)
  · have hr : ContinuousAt (fun z : ℝ × ℝ × ℝ => archLeast z.1 z.2.1) p :=
      (continuousAt_archLeast (p.1,p.2.1) (hb rfl)).comp
        (f := fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop)
    fin_cases i <;> simp [archRealSection,pointQuartic,BinaryQuartic.scaleCoeffs,
      BinaryQuartic.coeffs] <;> fun_prop (disch := positivity)

theorem measurable_archRealSection (b : Bool) :
    Measurable (fun z : ℝ × ℝ × ℝ => (archRealSection z.1 z.2.1 z.2.2 b).coeffs) := by
  have hr : Measurable (fun z : ℝ × ℝ × ℝ => archLeast z.1 z.2.1) :=
    measurable_archLeast.comp (f := fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop)
  apply Measurable.of_eval
  intro i
  cases b <;> fin_cases i <;> simp [archRealSection,archTrivialSection,trivialQuartic,
    pointQuartic,BinaryQuartic.scaleCoeffs,BinaryQuartic.coeffs] <;> fun_prop

theorem continuousAt_archComplexSection (p : ℂ × ℂ × ℝ) (hs : 0 < p.2.2) :
    ContinuousAt (fun z : ℂ × ℂ × ℝ => (archComplexSection z.1 z.2.1 z.2.2).coeffs) p := by
  have hn : (p.2.2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [archComplexSection,archTrivialSection,trivialQuartic,
    BinaryQuartic.scaleCoeffs,BinaryQuartic.coeffs] <;> fun_prop (disch := exact pow_ne_zero _ hn)

theorem measurable_archComplexSection :
    Measurable (fun z : ℂ × ℂ × ℝ => (archComplexSection z.1 z.2.1 z.2.2).coeffs) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [archComplexSection,archTrivialSection,trivialQuartic,
    BinaryQuartic.scaleCoeffs,BinaryQuartic.coeffs] <;> fun_prop

section Real
variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic] (s : ℝ) (hs : 0 < s)

def archRealFiber (b : {b : Bool // archRealAllowed W.a₄ W.a₆ b}) : SolubleFiber W :=
  if hp : 0 < W.Δ then (realRoot_triple W hp).some.scaledSection s hs b.val
  else scaledIdentity W s hs.ne'

theorem archRealFiber_val (b : {b : Bool // archRealAllowed W.a₄ W.a₆ b}) :
    (archRealFiber W s hs b).val.val = archRealSection W.a₄ W.a₆ s b.val := by
  rcases b with ⟨b,hb⟩
  unfold archRealFiber
  split
  · rename_i hp
    cases b
    · exact scaledIdentity_val W _ hs.ne'
    · let t := (realRoot_triple W hp).some
      change (t.scaledLow s hs).val.val = _
      rw [t.scaledLow_val,archRealSection,ite_eq_left rfl,t.archLeast_eq (hb rfl)]
  · rename_i hp
    cases b
    · exact scaledIdentity_val W _ hs.ne'
    · exact False.elim (hp ((threeReal_iff W).mp (hb rfl)))

theorem archRealFiber_bijective : Function.Bijective
    (fun b => Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble)
      (archRealFiber W s hs b)) := by
  by_cases hp : 0 < W.Δ
  · let t := (realRoot_triple W hp).some
    simp only [archRealFiber,dite_eq_left hp]
    refine ⟨fun _ _ he => Subtype.ext ((t.scaledSection_bijective s hs).1 he),?_⟩
    intro q
    obtain ⟨b,hb⟩ := (t.scaledSection_bijective s hs).2 q
    exact ⟨⟨b,fun _ => (threeReal_iff W).mpr hp⟩,hb⟩
  · have hn : W.Δ < 0 := lt_of_le_of_ne (le_of_not_gt hp)
      (isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W)))
    have h0 (b : {b : Bool // archRealAllowed W.a₄ W.a₆ b}) : b.val = false :=
      Bool.eq_false_iff.mpr (fun h => hp ((threeReal_iff W).mp (b.property h)))
    simp only [archRealFiber,dite_eq_right hp]
    exact ⟨fun a b _ => Subtype.ext ((h0 a).trans (h0 b).symm),
      fun q => ⟨⟨false,by simp [archRealAllowed]⟩,(scaledIdentity_real_neg W hn s hs.ne' q).symm⟩⟩

def archRealStabSize (A B : ℝ) : ℕ := if threeReal A B then 4 else 2

theorem archRealStabSize_eq (f : SolubleFiber W) :
    Nat.card (MulAction.stabilizer (PGL(Fin 2,ℝ))ᵐᵒᵖ f.val.val) = archRealStabSize W.a₄ W.a₆ := by
  rw [solubleStabilizer_card,archRealStabSize]
  split
  · exact torsion_card_real_pos W ((threeReal_iff W).mp ‹_›)
  · rename_i hn
    rw [threeReal_iff] at hn
    exact torsion_card_real_neg W (lt_of_le_of_ne (le_of_not_gt hn)
      (isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))))

end Real

section Complex
variable (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic] (s : ℝ) (hs : 0 < s)

include hs in
theorem archComplexSection_spec :
    ∃ f : SolubleFiber W, f.val.val = archComplexSection W.a₄ W.a₆ s ∧
      ∀ q : SolubleOrbit W, Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f = q := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact ⟨scaledIdentity W _ hn,scaledIdentity_val W _ hn,
    fun q => (scaledIdentity_complex W _ hn q).symm⟩

theorem archComplexStabSize_eq (f : SolubleFiber W) :
    Nat.card (MulAction.stabilizer (PGL(Fin 2,ℂ))ᵐᵒᵖ f.val.val) = 4 := by
  rw [solubleStabilizer_card,algebraicallyClosed_torsion_card]

end Complex
end SelmerRank.QuarticPoint
