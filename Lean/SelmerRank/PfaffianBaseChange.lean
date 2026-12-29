import SelmerRank.LastPfaffianNonvanishing
import SelmerRank.PfaffianForbiddenFirstTwelve

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F L : Type} [Field F] [Field L]

def AlternatingFive.map (A : AlternatingFive F) (φ : F →+* L) : AlternatingFive L :=
  ⟨fun a=>(A.val a).map φ,fun a=>by
    ext i j
    change φ (A.val a j i)= -φ (A.val a i j)
    have h := congrFun (congrFun (A.property a) i) j
    change A.val a j i= -A.val a i j at h
    rw [h,map_neg]⟩

theorem AlternatingFive.map_entry (A : AlternatingFive F) (φ : F →+* L) (a i j : Fin 5) :
    (A.map φ).val a i j=φ (A.val a i j) := rfl

theorem pfaffianModelCoeff_map (A : AlternatingFive F) (φ : F →+* L) (k : ℕ) :
    pfaffianModelCoeff (A.map φ) k=φ (pfaffianModelCoeff A k) := rfl

theorem PfaffianForbiddenPattern.map {A : AlternatingFive F} {k : Fin 13}
    (h : PfaffianForbiddenPattern A k) (φ : F →+* L) : PfaffianForbiddenPattern (A.map φ) k := by
  intro n hn
  rw [pfaffianModelCoeff_map,h n hn,map_zero]

theorem LastPfaffianPattern.map {A : AlternatingFive F} (h : LastPfaffianPattern A) (φ : F →+* L) :
    LastPfaffianPattern (A.map φ) := by
  intro a i j hij
  rw [AlternatingFive.map_entry,h a i j hij,map_zero]

theorem pfaffianEvaluation_map (A : AlternatingFive F) (φ : F →+* L) (t : PfaffianCoordinates F)
    (i j : Fin 5) :
    pfaffianEvaluation (A.map φ) (fun a=>φ (t a)) i j=φ (pfaffianEvaluation A t i j) := by
  simp [pfaffianEvaluation,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,AlternatingFive.map_entry]

theorem pfaffianCurvePoint_map_iff (A : AlternatingFive F) (φ : F →+* L) (t : PfaffianCoordinates F) :
    pfaffianCurvePoint (A.map φ) (fun a=>φ (t a)) ↔ pfaffianCurvePoint A t := by
  simp only [pfaffianCurvePoint,pfaffianFour,pfaffianEvaluation_map,← map_mul,← map_sub,← map_add,map_eq_zero]

/-- The first twelve forbidden patterns are excluded over the original
field once the smooth geometric curve conditions hold over an algebraic
closure. -/
theorem pfaffian_forbidden_firstTwelve_baseChange [IsAlgClosed L] [Infinite L] (A : AlternatingFive F)
    (φ : F →+* L) (h : PfaffianFiniteHyperplaneIntersections (A.map φ))
    (hs : PfaffianTangentRegular (A.map φ)) (k : Fin 12) :
    ¬ PfaffianForbiddenPattern A (k.castLE (by decide)) := by
  intro hp
  exact pfaffian_forbidden_firstTwelve (A.map φ) h hs k (hp.map φ)

/-- The last forbidden pattern has exactly one geometric projective
point in the hyperplane section, the rational coordinate point. -/
theorem lastPfaffianPattern_geometric_section [IsAlgClosed L] [Infinite L] (A : AlternatingFive F)
    (φ : F →+* L) (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections (A.map φ))
    (hi : PfaffianInfiniteCurve (A.map φ)) :
    projectiveImage (F:=L) {t | pfaffianCurvePoint (A.map φ) t ∧ t 4=0} =
      {Projectivization.mk L (Pi.single (0:Fin 5) 1 : PfaffianCoordinates L) (pfaffianSingle_ne_zero 0)} := by
  ext p
  constructor
  · rintro ⟨t,ht,⟨hp,h4⟩,rfl⟩
    obtain ⟨h3,h2,h1⟩ := lastPfaffianPattern_hyperplane_of_geometry (A.map φ) (h.map φ) hf hi t hp h4
    apply Set.mem_singleton_iff.mpr
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨t 0,?_⟩
    funext i
    fin_cases i <;> simp [h1,h2,h3,h4]
  · intro hp
    rw [Set.mem_singleton_iff.mp hp]
    exact ⟨Pi.single 0 1,pfaffianSingle_ne_zero 0,⟨lastPfaffianPattern_point (A.map φ) (h.map φ),by simp⟩,rfl⟩

end SelmerRank
