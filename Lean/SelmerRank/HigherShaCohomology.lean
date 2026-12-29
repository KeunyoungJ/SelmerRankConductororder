import SelmerRank.GaloisCohomologyTransfer
import SelmerRank.SelmerExactness
import SelmerRank.FieldRestrictionH1

/-! The point-cohomology version of the H¹ quotient in the
ShaAV statement. This module uses only the zero-level cocycle
description and the two types of places. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

section Crossed
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
variable (ρ : G →* AddMonoid.End M)

def crossed (ρ : G →* AddMonoid.End M) : AddSubgroup (G → M) where
  carrier := {z | IsLocallyConstant z ∧ ∀ g h, z (g*h) = z g + ρ g (z h)}
  zero_mem' := ⟨IsLocallyConstant.const _,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h₁⟩ ⟨hb,h₂⟩
    refine ⟨ha.comp₂ hb (· + ·),fun g h => ?_⟩
    simp only [Pi.add_apply,h₁,h₂,map_add]
    abel
  neg_mem' := by
    rintro a ⟨ha,h₁⟩
    refine ⟨ha.comp Neg.neg,fun g h => ?_⟩
    simp [h₁,add_comm]

variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))

def crossedBoundary : M →+ crossed ρ where
  toFun P := ⟨fun g => ρ g P-P,(hρ P).comp (· - P),fun g h => by
    change ρ (g*h) P - P = _
    rw [map_mul]
    change ρ g (ρ h P) - P = _
    rw [map_sub]
    change ρ g (ρ h P) - P = (ρ g P - P) + (ρ g (ρ h P) - ρ g P)
    abel⟩
  map_zero' := by ext g; simp
  map_add' P Q := by
    ext g
    change ρ g (P+Q) - (P+Q) = (ρ g P-P)+(ρ g Q-Q)
    rw [map_add]
    abel

abbrev crossedH1 := crossed ρ ⧸ (crossedBoundary ρ hρ).range

def crossedClass : crossed ρ →+ crossedH1 ρ hρ := QuotientAddGroup.mk' _

theorem crossed_zero (z : crossed ρ) : crossedClass ρ hρ z = 0 ↔
    ∃ P : M, ∀ g, ρ g P - P = z.val g := by
  rw [show crossedClass ρ hρ z = 0 ↔ z ∈ (crossedBoundary ρ hρ).range from
    QuotientAddGroup.eq_zero_iff _]
  exact ⟨fun ⟨P,hP⟩ => ⟨P,fun g => congrFun (congrArg Subtype.val hP) g⟩,
    fun ⟨P,hP⟩ => ⟨P,Subtype.ext (funext hP)⟩⟩

end Crossed


section Point
variable {K : Type} [Field K] (W : WeierstrassCurve K)

def pointH1 := crossedH1 (galoisEndAction W) (galoisEndAction_locallyConstant W)

instance pointH1Group : AddCommGroup (pointH1 W) :=
  inferInstanceAs (AddCommGroup (crossedH1 (galoisEndAction W) (galoisEndAction_locallyConstant W)))

def pointCrossed : TorsionCocycle W 0 ≃+ crossed (galoisEndAction W) where
  toFun c := ⟨c.val,c.locallyConstant,c.cocycle⟩
  invFun z := ⟨z.val,z.property.1,fun _ => zero_nsmul _,z.property.2⟩
  left_inv c := by cases c; rfl
  right_inv z := by cases z; rfl
  map_add' _ _ := rfl

def pointClass : TorsionH1 W 0 →+ pointH1 W where
  toFun := Quotient.lift (fun c => crossedClass _ _ (pointCrossed W c)) (by
    rintro a b ⟨P,_,h⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨P,Subtype.ext (funext fun g => ?_)⟩
    change galoisPointMap W g P-P = a.val g-b.val g
    rw [h g,coboundary]
    abel)
  map_zero' := rfl
  map_add' a b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        change crossedClass _ _ (pointCrossed W (a+b)) =
          crossedClass _ _ (pointCrossed W a) + crossedClass _ _ (pointCrossed W b)
        rw [map_add,map_add]


theorem point_class_bijective : Function.Bijective (pointClass W) := by
  constructor
  · intro a b he
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        change crossedClass _ _ (pointCrossed W a) = crossedClass _ _ (pointCrossed W b) at he
        have hz : crossedClass _ (galoisEndAction_locallyConstant W) (pointCrossed W a - pointCrossed W b) = 0 := by
          rw [map_sub,he,sub_self]
        obtain ⟨P,hP⟩ := (crossed_zero _ _ _).mp hz
        apply Quotient.sound
        refine ⟨P,zero_nsmul _,fun g => ?_⟩
        specialize hP g
        change galoisPointMap W g P-P = a.val g-b.val g at hP
        rw [coboundary,hP]
        abel
  · intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    refine ⟨Quotient.mk _ ((pointCrossed W).symm z),?_⟩
    change crossedClass _ _ (pointCrossed W ((pointCrossed W).symm z)) = _
    rw [AddEquiv.apply_symm_apply]
    rfl

def pointH1Equiv : TorsionH1 W 0 ≃+ pointH1 W :=
  AddEquiv.ofBijective (pointClass W) (point_class_bijective W)

end Point


section Restrict
variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

def pointRestrictCrossed : crossed (galoisEndAction W) →+ crossed (galoisEndAction (W⁄L)) where
  toFun z := ⟨fun σ => restrictionPointMap W i (z.val (restriction i σ)),
    (z.property.1.comp_continuous (restriction_continuous i)).comp _,fun σ τ => by
      dsimp only
      rw [map_mul,z.property.2,map_add]
      exact congrArg (fun a => restrictionPointMap W i (z.val (restriction i σ)) + a)
        (restrictionPointMap_equivariant W i σ _)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem point_restrict_boundary (P : GeometricPoints W) :
    pointRestrictCrossed W i (crossedBoundary _ (galoisEndAction_locallyConstant W) P) =
      crossedBoundary _ (galoisEndAction_locallyConstant (W⁄L)) (restrictionPointMap W i P) := by
  apply Subtype.ext
  funext σ
  change restrictionPointMap W i (galoisPointMap W (restriction i σ) P-P) =
    galoisPointMap (W⁄L) σ (restrictionPointMap W i P) - restrictionPointMap W i P
  rw [map_sub,restrictionPointMap_equivariant]

def pointRestriction : pointH1 W →+ pointH1 (W⁄L) :=
  QuotientAddGroup.map _ _ (pointRestrictCrossed W i) (by
    rintro _ ⟨P,rfl⟩
    exact ⟨_,(point_restrict_boundary W i P).symm⟩)

theorem point_restriction (a : TorsionH1 W 0) :
    pointRestriction W i (pointH1Equiv W a) =
      pointH1Equiv (W⁄L) (fieldRestrictH1 W i 0 a) := by
  induction a using Quotient.inductionOn with
  | _ a => rfl

end Restrict


section Sha
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

def pointLocalization : pointH1 W →+
    ((∀ v : FinitePrime K, pointH1 (W⁄(v.adicCompletion K))) ×
      ∀ v : NumberField.InfinitePlace K, pointH1 (W⁄v.Completion)) :=
  (AddMonoidHom.pi (fun v : FinitePrime K => pointRestriction W (finitePlaceEmbedding v))).prod
    (AddMonoidHom.pi (fun v : NumberField.InfinitePlace K => pointRestriction W (infinitePlaceEmbedding v)))

theorem local_zero_iff {L : Type} [Field L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (a : TorsionH1 W 0) :
    localKummerImage W i a ↔ pointRestriction W i (pointH1Equiv W a) = 0 := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  rw [point_restriction,localImage_iff_fieldRestrict_zero]
  induction a using Quotient.inductionOn with
  | _ c =>
    change fieldRestrictH1 W i 0 (Quotient.mk _ c) = 0 ↔
      pointH1Equiv (W⁄L) (fieldRestrictH1 W i 0 (Quotient.mk _ c)) = 0
    exact (map_eq_zero_iff (pointH1Equiv (W⁄L)) (pointH1Equiv (W⁄L)).injective).symm

theorem point_localization_iff (a : TorsionH1 W 0) :
    (pointH1Equiv W a) ∈ (pointLocalization W).ker ↔
      (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) a) ∧
      ∀ v : NumberField.InfinitePlace K, localKummerImage W (infinitePlaceEmbedding v) a := by
  rw [AddMonoidHom.mem_ker]
  change (⟨fun v : FinitePrime K => pointRestriction W (finitePlaceEmbedding v) (pointH1Equiv W a),
    fun v : NumberField.InfinitePlace K => pointRestriction W (infinitePlaceEmbedding v) (pointH1Equiv W a)⟩ :
    ((∀ v : FinitePrime K, pointH1 (W⁄(v.adicCompletion K))) ×
      ∀ v : NumberField.InfinitePlace K, pointH1 (W⁄v.Completion))) = 0 ↔ _
  rw [Prod.ext_iff,funext_iff,funext_iff]
  exact and_congr (forall_congr' fun v => (local_zero_iff W _ a).symm)
    (forall_congr' fun v => (local_zero_iff W _ a).symm)

def pointShaEquiv : PointSha W ≃ (pointLocalization W).ker where
  toFun a := ⟨pointH1Equiv W a.val,(point_localization_iff W a.val).mpr a.property⟩
  invFun b := ⟨(pointH1Equiv W).symm b.val,(point_localization_iff W _).mp
    (by rw [AddEquiv.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext ((pointH1Equiv W).symm_apply_apply _)
  right_inv b := Subtype.ext ((pointH1Equiv W).apply_symm_apply _)

end Sha

end SelmerRank.HigherRecord
