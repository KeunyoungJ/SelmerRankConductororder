import SelmerRank.HigherSwanThreeBound
import SelmerRank.HigherKramerOddNoTorsion

/-! A positive higher group at three rules out rational two-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerThreeNoRootChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_three_no_root (hv : residueCharacteristic v = 3)
    (x y : F) (hW : (localShort x y).Δ ≠ 0)
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v (localShort x y) s)
    (t : F) : t^3+x*t+y ≠ 0 := by
  let W := localShort x y
  let D := localDivisionField v W
  obtain ⟨m,σ,hm,hn,hσ,_⟩ := swan_positive_jump v W hW s hs h
  have hc := local_three_no_fixed v W hW hv m hm ⟨_,hσ,fun e => hn (Subtype.ext e)⟩
  let : Subsingleton (localFixedTorsion v W m) := (Nat.card_eq_one_iff_unique.mp hc).1
  intro ht
  let u := algebraMap F D t
  have hz : (W⁄D).Δ ≠ 0 := by
    rw [baseChange,map_Δ]
    exact (map_ne_zero (algebraMap F D)).mpr hW
  have hu : (W⁄D).toAffine.Nonsingular u 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hz).mp
    rw [Affine.equation_iff]
    simp [W,localShort,baseChange,u,←map_mul,←map_pow,←map_add,ht]
  let P : (W⁄D).toAffine.Point := .some u 0 hu
  have hp : P ∈ localFixedTorsion v W m := by
    constructor
    · rw [auxiliaryPrime,ite_eq_right (by omega),two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY,W,localShort,baseChange])
    · intro g _
      dsimp only [P]
      rw [Affine.Point.map_some,Affine.Point.some.injEq]
      exact ⟨g.commutes _,map_zero _⟩
  have h₀ : 0 ∈ localFixedTorsion v W m := ⟨nsmul_zero _,fun g _ => map_zero _⟩
  exact Affine.Point.some_ne_zero _ (congrArg Subtype.val
    (Subsingleton.elim (⟨P,hp⟩ : localFixedTorsion v W m) ⟨0,h₀⟩))

end SelmerRank.HigherRecord

