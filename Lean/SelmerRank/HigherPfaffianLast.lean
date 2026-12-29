import SelmerRank.HigherPfaffianKummer
import SelmerRank.HigherPfaffianSoluble
import SelmerRank.PfaffianBaseChange
import SelmerRank.CocycleFixedPoint

/-! The last coordinate pattern yields a fixed five-torsion point
on the original section. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherLocalModels
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem pfaffian_last_point (x : Fin 50 → F)
    (t : GroupFive F) (ht : t • SectionKernel.pfaffianSection W.a₄ W.a₆ = x)
    (h : LastPfaffianPattern (pfaffianCoordinateModel x)) :
    ∃ P : W.toAffine.Point, MovesFive t (pfaffianPoint W P) (Pi.single 0 1) := by
  let u : Fin 5 → F := Pi.single 0 1
  obtain ⟨v,hv⟩ := moves_five_exists t⁻¹ u
  have hp := moves_five_point hv _ (show HigherLocalModels.pointFive x u from
    lastPfaffianPattern_point (pfaffianCoordinateModel x) h)
  rw [←ht,inv_smul_smul] at hp
  obtain ⟨P,c,hc,hP⟩ := pfaffian_point_onto W v (moves_five_nonzero hv (pfaffianSingle_ne_zero 0)) hp
  obtain ⟨a,ha,r,hr,e⟩ := hv
  refine ⟨P,?_⟩
  rw [←inv_inv t]
  exact moves_five_inv ⟨a,ha,r*c,mul_ne_zero hr hc,by rw [e,hP,smul_smul]⟩

theorem pfaffian_last_torsion [IsAlgClosed F] (x : Fin 50 → F)
    (t : GroupFive F) (ht : t • SectionKernel.pfaffianSection W.a₄ W.a₆ = x)
    (h : LastPfaffianPattern (pfaffianCoordinateModel x))
    (hf : PfaffianFiniteHyperplaneIntersections (pfaffianCoordinateModel x))
    (hi : PfaffianInfiniteCurve (pfaffianCoordinateModel x))
    (P : W.toAffine.Point) (hP : MovesFive t (pfaffianPoint W P) (Pi.single 0 1)) :
    5 • P = 0 := by
  obtain ⟨a,ha,c,hc,e⟩ := hP
  apply pfaffian_line_torsion W P (a.val.2.val 4)
  intro Q
  change (a.val.2.val *ᵥ pfaffianPoint W Q) 4 = 0 ↔ Q = P
  constructor
  · intro h₄
    let u := a.val.2.val *ᵥ pfaffianPoint W Q
    have hm : MovesFive t (pfaffianPoint W Q) u := ⟨a,ha,1,one_ne_zero,(one_smul _ _).symm⟩
    have hp := moves_five_point hm _ (pfaffian_point_mem W Q)
    rw [ht] at hp
    obtain ⟨h₃,h₂,h₁⟩ := lastPfaffianPattern_hyperplane_of_geometry _ h hf hi u hp h₄
    have hn : u 0 ≠ 0 := by
      intro h₀
      apply moves_five_nonzero hm (pfaffian_point_nonzero W Q)
      funext i
      fin_cases i <;> assumption
    have hm' : MovesFive t (pfaffianPoint W Q) (Pi.single 0 1) := by
      refine ⟨a,ha,u 0,hn,?_⟩
      change u = _
      funext i
      fin_cases i <;> simp [h₁,h₂,h₃,show u 4=0 from h₄]
    obtain ⟨z,hz,he⟩ := pfaffian_moved_eq (moves_five_inv hm') (moves_five_inv ⟨a,ha,c,hc,e⟩)
    exact pfaffian_point_eq W Q P z hz he
  · rintro rfl
    rw [e]
    simp


variable (c : TorsionCocycle W 5)
local notation "L" => AlgebraicClosure F
local notation "V" => (W⁄L)
local notation "D" => actualTranslationFive W

theorem pfaffian_last_fixed (t : GroupFive L)
    (ht : ∀ σ, (D).γ σ t = t * ((D).ρ ⟨c.val σ,c.torsion σ⟩).val)
    (P : GeometricTorsion W 5) (hP : MovesFive t (pfaffianPoint V P.val) (Pi.single 0 1)) :
    cocycleClass c = 0 := by
  apply cocycleClass_zero_of_fixed c P
  intro σ
  let Q : GeometricTorsion W 5 := ⟨c.val σ,c.torsion σ⟩
  have hσ := moves_five_map σ.toRingHom hP
  have he : σ.toRingHom ∘ (Pi.single (0:Fin 5) (1:L)) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp
  rw [pfaffian_point_galois W,he,show liftGroup σ.toRingHom t = t * (pfaffianRho V Q).val from ht σ] at hσ
  have hm := moves_five_mul hσ (moves_five_inv (pfaffian_rho_motion V Q (galoisPointMap W σ P.val)))
  rw [mul_inv_cancel_right] at hm
  obtain ⟨z,hz,he'⟩ := pfaffian_moved_eq (moves_five_inv hm) (moves_five_inv hP)
  exact Subtype.ext (pfaffian_point_eq V _ _ z hz he')

theorem pfaffian_last_zero (x : Fin 50 → F) (t : GroupFive L) (ht : Transporter D c x t)
    (h : LastPfaffianPattern (pfaffianCoordinateModel x))
    (hf : PfaffianFiniteHyperplaneIntersections ((pfaffianCoordinateModel x).map (algebraMap F L)))
    (hi : PfaffianInfiniteCurve ((pfaffianCoordinateModel x).map (algebraMap F L))) :
    cocycleClass c = 0 := by
  let φ := algebraMap F L
  have he : pfaffianCoordinateModel (φ ∘ x) = (pfaffianCoordinateModel x).map φ := by
    apply Subtype.ext
    funext i
    exact pfaffianCoordinateMatrices_map x φ i
  rw [←he] at hf hi
  have hh : LastPfaffianPattern (pfaffianCoordinateModel (φ ∘ x)) := he ▸ h.map φ
  obtain ⟨P,hP⟩ := pfaffian_last_point V (φ ∘ x) t ht.1 hh
  have h₅ := pfaffian_last_torsion V (φ ∘ x) t ht.1 hh hf hi P hP
  exact pfaffian_last_fixed W c t ht.2 ⟨P,h₅⟩ hP

end SelmerRank.HigherSiegel
