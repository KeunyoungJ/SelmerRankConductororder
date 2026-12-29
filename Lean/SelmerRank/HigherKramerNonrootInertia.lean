import SelmerRank.HigherKramerThreeInertia
import SelmerRank.HigherSwanThreeRoot

/-! For a cubic without a rational root and zero Swan conductor,
the two-torsion field is unramified. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_nonroot_inertia (hv : residueCharacteristic v = 3) (x y : F)
    (hd : (localShort x y).Δ ≠ 0) (hn : ∀ z : F, z^3+x*z+y ≠ 0)
    (h : IsLocalSwan v (localShort x y) 0) :
    Nat.card (lowerSubgroup v (localDivisionField v (localShort x y)) 0) = 1 := by
  let W := localShort x y
  let D := localDivisionField v W
  let I := lowerSubgroup v D 0
  let : FiniteDimensional F D := local_division_field_finite v W hd
  let : Normal F D := swan_division_normal v W
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  let : IsGalois F D := ⟨⟩
  have hu : ∀ σ : I, σ = 1 := by
    intro σ
    by_contra he
    obtain ⟨P,hP⟩ := swan_three_fixed_global v W hv hd h σ he
    obtain ⟨Q,hq,hq₁⟩ := P
    have hp : ∀ g : D ≃ₐ[F] D, Affine.Point.map (W':=W.toAffine) g.toAlgHom Q = Q :=
      fun g => congrArg Subtype.val (hP g)
    rw [auxiliaryPrime,ite_eq_right (by omega)] at hq
    cases Q with
    | zero => exact hq₁ rfl
    | some a b ha =>
      have ha' : ∀ g : D ≃ₐ[F] D, g a = a := fun g => (Affine.Point.some.inj (hp g)).1
      obtain ⟨z,hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed («F»:=F) a).mpr ha'
      let : DecidableEq D := Classical.typeDecidableEq D
      have hq' : 2 • (Affine.Point.some a b ha : (W⁄D).toAffine.Point) = 0 := by
        convert hq using 1
        congr 9
        all_goals exact Subsingleton.elim _ _
      have ht := swan_two_root (W⁄D) a b ha hq'
      rw [←hz] at ht
      simp [W,localShort,swanShiftT,baseChange,b₂,b₄,b₆] at ht
      change 4*(algebraMap F D z)^3 + 2*(2*algebraMap F D x)*algebraMap F D z + 4*algebraMap F D y = 0 at ht
      apply hn z
      apply (algebraMap F D).injective
      rw [map_zero,map_add,map_add,map_pow,map_mul]
      linear_combination ht/4
  let : Unique I := ⟨⟨1⟩,hu⟩
  exact Nat.card_unique

end SelmerRank.HigherRecord

