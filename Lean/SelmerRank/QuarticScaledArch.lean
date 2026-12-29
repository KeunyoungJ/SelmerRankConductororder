import SelmerRank.QuarticArchKummerMass

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint

section General
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def movedPoint (P : W.toAffine.Point) (g : GL (Fin 2) F) : SolubleFiber W := by
  have hp := pointModel_mem W P
  have he := (pointModel W P).normalized_transform g.val g.det_ne_zero
  exact ⟨⟨(pointModel W P).transform g.val,he.1.trans hp.1,he.2.1.trans hp.2.1,
    he.2.2.mpr hp.2.2⟩,(quarticLocalSoluble_transform_iff _ g).mpr (pointModel_soluble W P)⟩

theorem movedPoint_orbit (P : W.toAffine.Point) (g : GL (Fin 2) F) :
    Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (movedPoint W P g)
      = pointOrbit W P := by
  symm
  exact Quotient.sound ⟨g,rfl⟩

def scaleGL (s : F) (hs : s ≠ 0) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![s,0;0,1] (by simp [Matrix.det_fin_two_of,hs])

/-- At scale s, the section of the identity has invariants W.a₄ and W.a₆. -/
def scaledIdentity (s : F) (hs : s ≠ 0) : SolubleFiber W :=
  movedPoint W 0 (scaleGL s hs)

theorem scaledIdentity_orbit (s : F) (hs : s ≠ 0) :
    Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (scaledIdentity W s hs)
      = pointOrbit W 0 := movedPoint_orbit W 0 _

theorem scaledIdentity_val (s : F) (hs : s ≠ 0) :
    (scaledIdentity W s hs).val.val =
      (trivialQuartic (W.a₄/s^2) (W.a₆/s^3)).scaleCoeffs s := by
  change (trivialQuartic W.a₄ W.a₆).transform !![s,0;0,1] = _
  rw [BinaryQuartic.transform_diagonal _ s hs]
  apply BinaryQuartic.eq_of_coeff_eq <;>
    simp [trivialQuartic,BinaryQuartic.scaleCoeffs] <;> field_simp

end General

section Real
variable {W : WeierstrassCurve ℝ} [W.IsShortNF] [W.IsElliptic] (t : RealRootTriple W)
  (s : ℝ) (hs : 0 < s)

namespace RealRootTriple

/-- When there are three real roots, use the smallest one for the second orbit. -/
def scaledLow : SolubleFiber W :=
  movedPoint W t.lowPoint (scaleGL (Real.sqrt s) (Real.sqrt_pos.mpr hs).ne')

theorem scaledLow_orbit :
    Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (t.scaledLow s hs)
      = pointOrbit W t.lowPoint := movedPoint_orbit W t.lowPoint _

theorem scaledLow_val :
    (t.scaledLow s hs).val.val =
      (pointQuartic (W.a₄/s^2) (t.a/s) 0).scaleCoeffs s := by
  change (pointQuartic W.a₄ t.a 0).transform !![Real.sqrt s,0;0,1] = _
  rw [BinaryQuartic.transform_diagonal _ _ (Real.sqrt_pos.mpr hs).ne',Real.sq_sqrt hs.le]
  apply BinaryQuartic.eq_of_coeff_eq <;>
    simp [pointQuartic,BinaryQuartic.scaleCoeffs] <;> field_simp

omit [W.IsShortNF] [W.IsElliptic] in
include hs in
theorem scaledLeast :
    IsLeast {x : ℝ | x^3 + (W.a₄/s^2)*x + W.a₆/s^3 = 0} (t.a/s) := by
  have he (x : ℝ) : x^3 + (W.a₄/s^2)*x + W.a₆/s^3 = shortRhs W (x*s)/s^3 := by
    unfold shortRhs
    field_simp
  constructor
  · change (t.a/s)^3 + (W.a₄/s^2)*(t.a/s) + W.a₆/s^3 = 0
    rw [he,div_mul_cancel₀ _ hs.ne',t.root_a,zero_div]
  · intro x hx
    change x^3 + (W.a₄/s^2)*x + W.a₆/s^3 = 0 at hx
    rw [he,div_eq_zero_iff,or_iff_left (pow_ne_zero 3 hs.ne')] at hx
    exact (div_le_iff₀ hs).mpr (t.least.2 hx)

def scaledSection (b : Bool) : SolubleFiber W :=
  if b then t.scaledLow s hs else scaledIdentity W s hs.ne'

theorem scaledSection_bijective : Function.Bijective (fun b : Bool =>
    Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (t.scaledSection s hs b)) := by
  have h : (fun b : Bool =>
      Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (t.scaledSection s hs b))
      = t.orbitEquiv := by
    funext b
    cases b
    · exact scaledIdentity_orbit W s hs.ne'
    · exact t.scaledLow_orbit s hs
  rw [h]
  exact t.orbitEquiv.bijective

end RealRootTriple

theorem scaledIdentity_real_neg (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]
    (hn : W.Δ < 0) (s : ℝ) (hs : s ≠ 0) (q : SolubleOrbit W) :
    q = Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (scaledIdentity W s hs) := by
  rw [scaledIdentity_orbit]
  exact real_orbit_neg W hn q

theorem scaledIdentity_complex (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic]
    (s : ℂ) (hs : s ≠ 0) (q : SolubleOrbit W) :
    q = Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (scaledIdentity W s hs) := by
  rw [scaledIdentity_orbit]
  exact algebraicallyClosed_orbit W q

end Real
end SelmerRank.QuarticPoint
