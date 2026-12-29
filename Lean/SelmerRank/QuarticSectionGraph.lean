import SelmerRank.QuarticUniformSection
import SelmerRank.QuarticArchWindowGraph

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank.QuarticPoint

/-- Polynomial graph of the first section after clearing scale denominators. -/
def archTrivialGraph {F : Type} [Field F] (A B s : F) (f : BinaryQuartic F) : Prop :=
  f.a₀ = 0 ∧ f.a₁ = 4*s ∧ f.a₂ = 0 ∧ s*f.a₃ = 4*A ∧ s^2*f.a₄ = 4*B

theorem archTrivialGraph_iff {F : Type} [Field F] (A B s : F) (hs : s ≠ 0)
    (f : BinaryQuartic F) : archTrivialGraph A B s f ↔ f = archTrivialSection A B s := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩
    apply BinaryQuartic.eq_of_coeff_eq <;>
      simp [archTrivialSection,trivialQuartic,BinaryQuartic.scaleCoeffs,h0,h1,h2]
    · ring
    · field_simp
      linear_combination h3
    · field_simp
      linear_combination h4
  · rintro rfl
    simp [archTrivialGraph,archTrivialSection,trivialQuartic,BinaryQuartic.scaleCoeffs]
    constructor
    · ring
    · constructor <;> field_simp

/-- Eliminate the root variable by a₂ = -6x. -/
def archLowGraph (A B s : ℝ) (f : BinaryQuartic ℝ) : Prop :=
  f.a₀ = s ∧ f.a₁ = 0 ∧ f.a₃ = 0 ∧
    f.a₂^3 + 36*A*f.a₂ = 216*B ∧ 0 < f.a₂ ∧ 0 < f.a₂^2 + 12*A ∧
    12*s*f.a₄ + f.a₂^2 + 48*A = 0

theorem archLowGraph_iff {A B s : ℝ} (h : threeReal A B) (hs : 0 < s)
    (f : BinaryQuartic ℝ) : archLowGraph A B s f ↔ f = archRealSection A B s true := by
  have he : archRealSection A B s true =
      ⟨s,0,-6*archLeast A B,0,(-3*archLeast A B^2-4*A)/s⟩ := by
    apply BinaryQuartic.eq_of_coeff_eq <;>
      simp [archRealSection,pointQuartic,BinaryQuartic.scaleCoeffs] <;> field_simp
  rw [he]
  constructor
  · rintro ⟨h0,h1,h3,hf,hx,hd,h4⟩
    have hr : -f.a₂/6 = archLeast A B := by
      apply (archLeast_iff h).mpr
      exact ⟨by linear_combination -hf/216,by linarith,by linarith⟩
    rw [←hr]
    apply BinaryQuartic.eq_of_coeff_eq
    · exact h0
    · exact h1
    · dsimp
      ring
    · exact h3
    · dsimp
      field_simp
      linarith
  · rintro rfl
    obtain ⟨hf,hx,hd⟩ := archLeast_graph h
    refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> dsimp
    · linear_combination -216*hf
    · linarith
    · linarith
    · field_simp
      ring

def archRealGraph (A B s : ℝ) (b : Bool) (f : BinaryQuartic ℝ) : Prop :=
  0 < s ∧ 4*A^3 + 27*B^2 ≠ 0 ∧ archRealAllowed A B b ∧ f = archRealSection A B s b

def archComplexGraph (A B : ℂ) (s : ℝ) (f : BinaryQuartic ℂ) : Prop :=
  0 < s ∧ 4*A^3 + 27*B^2 ≠ 0 ∧ f = archComplexSection A B s

theorem archRealGraph_iff (A B s : ℝ) (b : Bool) (f : BinaryQuartic ℝ) :
    archRealGraph A B s b f ↔ 0 < s ∧ 4*A^3 + 27*B^2 ≠ 0 ∧
      (if b then threeReal A B ∧ archLowGraph A B s f else archTrivialGraph A B s f) := by
  unfold archRealGraph
  refine and_congr_right fun hs => and_congr_right fun _ => ?_
  cases b
  · simp [archRealAllowed,archRealSection,archTrivialGraph_iff A B s hs.ne']
  · simp only [archRealAllowed,true_implies,ite_true]
    exact and_congr_right fun h => (archLowGraph_iff h hs f).symm

theorem archComplexGraph_iff (A B : ℂ) (s : ℝ) (f : BinaryQuartic ℂ) :
    archComplexGraph A B s f ↔ 0 < s ∧ 4*A^3 + 27*B^2 ≠ 0 ∧ archTrivialGraph A B s f := by
  refine and_congr_right fun hs => and_congr_right fun _ => ?_
  exact (archTrivialGraph_iff A B _ (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne') f).symm

section Definability
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem threeReal_definable {A B : E → ℝ} (ha : RealExpScalar E A) (hb : RealExpScalar E B) :
    RealExpRegion E (fun z => threeReal (A z) (B z)) :=
  .lt (((RealExpScalar.const 4).mul (ha.pow 3)).add ((RealExpScalar.const 27).mul (hb.pow 2)))
    (RealExpScalar.const _)

theorem archLeast_graph_definable {A B x : E → ℝ} (ha : RealExpScalar E A)
    (hb : RealExpScalar E B) (hx : RealExpScalar E x) :
    RealExpRegion E (fun z => threeReal (A z) (B z) ∧ x z = archLeast (A z) (B z)) := by
  have he (z : E) : (threeReal (A z) (B z) ∧ x z = archLeast (A z) (B z)) ↔
      (threeReal (A z) (B z) ∧ archLowestGraph (A z) (B z) (x z)) :=
    and_congr_right fun h => archLeast_iff h
  simp_rw [he]
  exact (threeReal_definable ha hb).and
    ((RealExpRegion.eq (((hx.pow 3).add (ha.mul hx)).add hb) (RealExpScalar.const _)).and
      ((RealExpRegion.lt hx (RealExpScalar.const _)).and
        (RealExpRegion.lt (RealExpScalar.const _) (((RealExpScalar.const 3).mul (hx.pow 2)).add ha))))

theorem archRealGraph_definable (b : Bool) (A B s : E → ℝ) (f : E → Fin 5 → ℝ)
    (ha : RealExpScalar E A) (hb : RealExpScalar E B) (hs : RealExpScalar E s)
    (hf : ∀ i, RealExpScalar E (fun z => f z i)) :
    RealExpRegion E (fun z => archRealGraph (A z) (B z) (s z) b (BinaryQuartic.ofCoeffs (f z))) := by
  simp_rw [archRealGraph_iff]
  refine RealExpRegion.and (.lt (.const _) hs) (RealExpRegion.and
    (.not (.eq (((RealExpScalar.const 4).mul (ha.pow 3)).add
      ((RealExpScalar.const 27).mul (hb.pow 2))) (.const _))) ?_)
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    threeReal,archLowGraph,archTrivialGraph,BinaryQuartic.ofCoeffs]
  all_goals
    repeat' first
    | apply RealExpRegion.and
    | apply RealExpRegion.eq
    | apply RealExpRegion.lt
    | exact hf _
    | exact ha
    | exact hb
    | exact hs
    | apply RealExpScalar.add
    | apply RealExpScalar.mul
    | apply RealExpScalar.pow
    | exact RealExpScalar.const _

theorem complexPoly_ofReal {f : E → ℝ} (hf : RealExpScalar E f) :
    RealExpComplex E (fun z => f z) := ⟨hf,RealExpScalar.const 0⟩

theorem archComplexGraph_definable (A B : E → ℂ) (s : E → ℝ) (f : E → Fin 5 → ℂ)
    (ha : RealExpComplex E A) (hb : RealExpComplex E B) (hs : RealExpScalar E s)
    (hf : ∀ i, RealExpComplex E (fun z => f z i)) :
    RealExpRegion E (fun z => archComplexGraph (A z) (B z) (s z)
      (BinaryQuartic.ofCoeffs (f z))) := by
  simp_rw [archComplexGraph_iff]
  refine RealExpRegion.and (.lt (.const _) hs) (RealExpRegion.and
    (.not (RealExpComplex.eq (((RealExpComplex.const 4).mul (ha.pow 3)).add
      ((RealExpComplex.const 27).mul (hb.pow 2))) (RealExpComplex.const 0))) ?_)
  simp only [archTrivialGraph,BinaryQuartic.ofCoeffs]
  repeat' first
  | apply RealExpRegion.and
  | apply RealExpComplex.eq
  | exact hf _
  | exact ha
  | exact hb
  | exact complexPoly_ofReal hs
  | apply RealExpComplex.mul
  | apply RealExpComplex.pow
  | exact RealExpComplex.const _

end Definability
end SelmerRank.QuarticPoint
