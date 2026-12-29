import SelmerRank.HigherQuadricGalois
import SelmerRank.HigherPencilDiagonal
import SelmerRank.HigherArchWindowInvariant

/-! A rational point on a transformed section determines a division
point with the Kummer cocycle of the transporter. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized
open HigherLocalModels (solubleFour)
attribute [local instance] QuadricAdelicAction.action

variable {F E : Type} [Field F] [Field E] [CharZero F]
local notation "L" => AlgebraicClosure F

omit [CharZero F] in
theorem quadric_point_map (φ : F →+* E) (x : Fin 20 → F) (u : Fin 4 → F) :
    HigherLocalModels.pointFour (φ ∘ x) (φ ∘ u) ↔ HigherLocalModels.pointFour x u := by
  have he (i : Fin 2) : quadricTensor (φ ∘ x) i = (quadricTensor x i).map φ := by
    unfold quadricTensor
    rw [show φ ∘ x = (fun i => φ (x i)) from rfl,quadricCoordinates_map]
    split <;> rfl
  unfold HigherLocalModels.pointFour
  apply forall_congr'
  intro i
  rw [he]
  have hv : ((quadricTensor x i).map φ) *ᵥ (φ ∘ u) = φ ∘ (quadricTensor x i *ᵥ u) :=
    funext fun j => (φ.map_mulVec _ _ j).symm
  rw [hv,←φ.map_dotProduct,←map_zero φ]
  exact φ.injective.eq_iff

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "V" => (W⁄L)
local notation "D" => actualTranslationFour W

theorem quadric_transport_point (x : Fin 20 → F) (u : Fin 4 → F)
    (hu : u ≠ 0) (hp : HigherLocalModels.pointFour x u) (t : GroupFour L)
    (ht : t • (D).v = (D).base x) :
    ∃ R : GeometricPoints W, MovesFour t (quadricPoint V R) (algebraMap F L ∘ u) := by
  let φ := algebraMap F L
  obtain ⟨v,hv⟩ := moves_four_exists t⁻¹ (φ ∘ u)
  have he := moves_four_point hv _ ((quadric_point_map φ x u).mpr hp)
  change HigherLocalModels.pointFour (t⁻¹ • (D).base x) v at he
  rw [←ht,inv_smul_smul] at he
  have hn : φ ∘ u ≠ 0 := fun h => hu (funext fun i => φ.injective ((congrFun h i).trans (map_zero φ).symm))
  obtain ⟨R,c,hc,hR⟩ := quadric_point_onto V v (moves_four_nonzero hv hn) he
  obtain ⟨a,ha,r,hr,e⟩ := hv
  refine ⟨R,?_⟩
  rw [←inv_inv t]
  exact moves_four_inv ⟨a,ha,r*c,mul_ne_zero hr hc,by rw [e,hR,smul_smul]⟩

theorem quadric_point_twist (x : Fin 20 → F) (u : Fin 4 → F) (t : GroupFour L)
    (ht : t • (D).v = (D).base x) (R : GeometricPoints W)
    (hR : MovesFour t (quadricPoint V R) (algebraMap F L ∘ u)) (σ : GaloisAut F) :
    ∃ Q : GeometricTorsion W 4, Q.val = coboundary W (-R) σ ∧
      (D).γ σ t = t * ((D).ρ Q).val := by
  have e := QuadricAdelicAction.smul_map σ.toRingHom t (D).v
  rw [ht] at e
  change σ.toRingHom ∘ (algebraMap F L ∘ x) = (D).γ σ t • (σ.toRingHom ∘ SectionKernel.quadricSection (V).a₄ (V).a₆) at e
  rw [quadric_section_galois W] at e
  have hσ : (D).γ σ t • (D).v = (D).base x := e.symm.trans (funext fun i => σ.commutes (x i))
  let a : MulAction.stabilizer (GroupFour L) (D).v := ⟨t⁻¹ * (D).γ σ t,by
    change (t⁻¹ * (D).γ σ t) • (D).v = (D).v
    rw [mul_smul,hσ,←ht,inv_smul_smul]⟩
  let Q := (D).ρ.symm a
  have hQ : ((D).ρ Q).val = t⁻¹ * (D).γ σ t := congrArg Subtype.val ((D).ρ.apply_symm_apply a)
  have h := moves_four_map σ.toRingHom hR
  rw [quadric_point_galois W,show σ.toRingHom ∘ (algebraMap F L ∘ u) = algebraMap F L ∘ u from
    funext fun i => σ.commutes (u i)] at h
  have he := moves_four_mul (moves_four_inv hR) h
  change MovesFour (t⁻¹ * (D).γ σ t) (quadricPoint V (galoisPointMap W σ R)) (quadricPoint V R) at he
  rw [←hQ] at he
  have eq := quadric_motion_unique V (quadric_rho_motion V Q (galoisPointMap W σ R)) he
  refine ⟨Q,?_,by rw [hQ,mul_inv_cancel_left]⟩
  rw [coboundary,map_neg,neg_sub_neg]
  exact eq_sub_of_add_eq eq

theorem quadric_kummer (x : Fin 20 → F) (hx : solubleFour x) (t : GroupFour L)
    (ht : t • (D).v = (D).base x) :
    ∃ (P : W.toAffine.Point) (A : GeometricPoints W) (ha : 4 • A = rationalPointMap W P),
      Transporter D (kummerCocycle W P A ha) x t := by
  obtain ⟨u,hu,hp⟩ := hx
  obtain ⟨R,hR⟩ := quadric_transport_point W x u hu hp t ht
  have h := quadric_point_twist W x u t ht R hR
  obtain ⟨P,hP⟩ := (rationalPointMap_range_iff_fixed W (4 • (-R))).mpr (by
    intro σ
    obtain ⟨Q,hQ,_⟩ := h σ
    have e := Q.property
    rw [hQ,coboundary,nsmul_sub,←map_nsmul,sub_eq_zero] at e
    exact e)
  refine ⟨P,-R,hP.symm,ht,fun σ => ?_⟩
  obtain ⟨Q,hQ,hσ⟩ := h σ
  exact hσ.trans (congrArg (fun y => t * ((D).ρ y).val) (Subtype.ext hQ))

theorem quadric_kummer_invariants (x : Fin 20 → F) (hx : solubleFour x)
    (hz : invFour x 0 = W.a₄) (hy : invFour x 1 = W.a₆) :
    ∃ (P : W.toAffine.Point) (A : GeometricPoints W) (ha : 4 • A = rationalPointMap W P)
      (t : GroupFour L), Transporter D (kummerCocycle W P A ha) x t := by
  let φ := algebraMap F L
  have hd : regular (invFour x) := by
    rw [regular,hz,hy]
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have h : quadricDiscriminant (φ ∘ x) ≠ 0 := by
    change quadricDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←quadricDiscriminant_map]
    exact (map_ne_zero φ).mpr (discr_four x hd)
  obtain ⟨t,ht⟩ := pencil_geometric _ h
  rw [HigherRecord.invariant_four_map,sectionFour,Function.comp_apply,Function.comp_apply,hz,hy] at ht
  obtain ⟨P,A,ha,e⟩ := quadric_kummer W x hx t ht
  exact ⟨P,A,ha,t,e⟩

end SelmerRank.HigherSiegel
