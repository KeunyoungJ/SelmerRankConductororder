import SelmerRank.HigherPfaffianGalois
import SelmerRank.HigherPfaffianOrbit
import SelmerRank.HigherArchWindowInvariant

/-! A rational point on a transformed section determines a division
point with the Kummer cocycle of the transporter. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherWeilNormalized
open HigherLocalModels (solubleFive)
attribute [local instance] PfaffianAdelicAction.action

variable {F E : Type} [Field F] [Field E] [CharZero F]
local notation "L" => AlgebraicClosure F

variable (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "V" => (W⁄L)
local notation "D" => actualTranslationFive W

theorem pfaffian_transport_point (x : Fin 50 → F) (u : Fin 5 → F)
    (hu : u ≠ 0) (hp : HigherLocalModels.pointFive x u) (t : GroupFive L)
    (ht : t • (D).v = (D).base x) :
    ∃ R : GeometricPoints W, MovesFive t (pfaffianPoint V R) (algebraMap F L ∘ u) := by
  let φ := algebraMap F L
  obtain ⟨v,hv⟩ := moves_five_exists t⁻¹ (φ ∘ u)
  have he := moves_five_point hv _ ((pfaffian_point_map φ x u).mpr hp)
  change HigherLocalModels.pointFive (t⁻¹ • (D).base x) v at he
  rw [←ht,inv_smul_smul] at he
  have hn : φ ∘ u ≠ 0 := fun h => hu (funext fun i => φ.injective ((congrFun h i).trans (map_zero φ).symm))
  obtain ⟨R,c,hc,hR⟩ := pfaffian_point_onto V v (moves_five_nonzero hv hn) he
  obtain ⟨a,ha,r,hr,e⟩ := hv
  refine ⟨R,?_⟩
  rw [←inv_inv t]
  exact moves_five_inv ⟨a,ha,r*c,mul_ne_zero hr hc,by rw [e,hR,smul_smul]⟩

theorem pfaffian_point_twist (x : Fin 50 → F) (u : Fin 5 → F) (t : GroupFive L)
    (ht : t • (D).v = (D).base x) (R : GeometricPoints W)
    (hR : MovesFive t (pfaffianPoint V R) (algebraMap F L ∘ u)) (σ : GaloisAut F) :
    ∃ Q : GeometricTorsion W 5, Q.val = coboundary W (-R) σ ∧
      (D).γ σ t = t * ((D).ρ Q).val := by
  have e := PfaffianAdelicAction.smul_map σ.toRingHom t (D).v
  rw [ht] at e
  change σ.toRingHom ∘ (algebraMap F L ∘ x) = (D).γ σ t • (σ.toRingHom ∘ SectionKernel.pfaffianSection (V).a₄ (V).a₆) at e
  rw [pfaffian_section_galois W] at e
  have hσ : (D).γ σ t • (D).v = (D).base x := e.symm.trans (funext fun i => σ.commutes (x i))
  let a : MulAction.stabilizer (GroupFive L) (D).v := ⟨t⁻¹ * (D).γ σ t,by
    change (t⁻¹ * (D).γ σ t) • (D).v = (D).v
    rw [mul_smul,hσ,←ht,inv_smul_smul]⟩
  let Q := (D).ρ.symm a
  have hQ : ((D).ρ Q).val = t⁻¹ * (D).γ σ t := congrArg Subtype.val ((D).ρ.apply_symm_apply a)
  have h := moves_five_map σ.toRingHom hR
  rw [pfaffian_point_galois W,show σ.toRingHom ∘ (algebraMap F L ∘ u) = algebraMap F L ∘ u from
    funext fun i => σ.commutes (u i)] at h
  have he := moves_five_mul (moves_five_inv hR) h
  change MovesFive (t⁻¹ * (D).γ σ t) (pfaffianPoint V (galoisPointMap W σ R)) (pfaffianPoint V R) at he
  rw [←hQ] at he
  have eq := pfaffian_motion_unique V (pfaffian_rho_motion V Q (galoisPointMap W σ R)) he
  refine ⟨Q,?_,by rw [hQ,mul_inv_cancel_left]⟩
  rw [coboundary,map_neg,neg_sub_neg]
  exact eq_sub_of_add_eq eq

theorem pfaffian_kummer (x : Fin 50 → F) (hx : solubleFive x) (t : GroupFive L)
    (ht : t • (D).v = (D).base x) :
    ∃ (P : W.toAffine.Point) (A : GeometricPoints W) (ha : 5 • A = rationalPointMap W P),
      Transporter D (kummerCocycle W P A ha) x t := by
  obtain ⟨u,hu,hp⟩ := hx
  obtain ⟨R,hR⟩ := pfaffian_transport_point W x u hu hp t ht
  have h := pfaffian_point_twist W x u t ht R hR
  obtain ⟨P,hP⟩ := (rationalPointMap_range_iff_fixed W (5 • (-R))).mpr (by
    intro σ
    obtain ⟨Q,hQ,_⟩ := h σ
    have e := Q.property
    rw [hQ,coboundary,nsmul_sub,←map_nsmul,sub_eq_zero] at e
    exact e)
  refine ⟨P,-R,hP.symm,ht,fun σ => ?_⟩
  obtain ⟨Q,hQ,hσ⟩ := h σ
  exact hσ.trans (congrArg (fun y => t * ((D).ρ y).val) (Subtype.ext hQ))

omit [CharZero F] in
theorem invariant_five_map (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (φ : F →+* E) (x : Fin 50 → F) : invFive hD N₀ (φ ∘ x) = φ ∘ invFive hD N₀ x := by
  funext i
  fin_cases i
  · change (pfaffianActualInvariantPair hD N₀).evalA (φ ∘ x) / 1296 =
      φ ((pfaffianActualInvariantPair hD N₀).evalA x / 1296)
    rw [map_div₀,map_ofNat,(pfaffianActualInvariantPair hD N₀).evalA_map]
    rfl
  · change (pfaffianActualInvariantPair hD N₀).evalB (φ ∘ x) / 46656 =
      φ ((pfaffianActualInvariantPair hD N₀).evalB x / 46656)
    rw [map_div₀,map_ofNat,(pfaffianActualInvariantPair hD N₀).evalB_map]
    rfl

theorem pfaffian_kummer_invariants (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (x : Fin 50 → F) (hx : solubleFive x)
    (hz : invFive hD N₀ x 0 = W.a₄) (hy : invFive hD N₀ x 1 = W.a₆) :
    ∃ (P : W.toAffine.Point) (A : GeometricPoints W) (ha : 5 • A = rationalPointMap W P)
      (t : GroupFive L), Transporter D (kummerCocycle W P A ha) x t := by
  let φ := algebraMap F L
  have hd : regular (invFive hD N₀ x) := by
    rw [regular,hz,hy]
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have h : pfaffianDiscriminant (φ ∘ x) ≠ 0 := by
    change pfaffianDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←pfaffianDiscriminant_map]
    exact (map_ne_zero φ).mpr (discr_five hD N₀ x hd)
  obtain ⟨t,z,ht⟩ := pfaffian_geometric hB _ h
  have e : z = φ ∘ invFive hD N₀ x := by
    rw [←invariant_five_map,←ht,invFive_act hInv hD N₀,invFive_section]
  rw [e,sectionFive,Function.comp_apply,Function.comp_apply,hz,hy] at ht
  obtain ⟨P,A,ha,e⟩ := pfaffian_kummer W x hx t ht
  exact ⟨P,A,ha,t,e⟩

end SelmerRank.HigherSiegel
