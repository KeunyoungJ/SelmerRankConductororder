import SelmerRank.HigherSwanThreeBound
import SelmerRank.HigherSwanShift

/-! The order-three action on the roots of the two-torsion polynomial,
with a stabilizer when the inertia group has order six. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "U" => nonzeroLocalTorsion v W
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_three_inertia (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (σ : I) (hσ : σ^3 = 1) (hn : σ ≠ 1) : Nat.card I = 3 ∨ Nat.card I = 6 := by
  have hd : Nat.card I ∣ 6 := local_three_size v W hW hv 0
  have h₃ : 3 ∣ Nat.card I := by
    have h := orderOf_dvd_iff_pow_eq_one.mpr hσ
    have hc : orderOf σ = 3 :=
      (Nat.dvd_prime Nat.prime_three |>.mp h).resolve_left (fun e => hn (orderOf_eq_one_iff.mp e))
    exact hc ▸ orderOf_dvd_natCard σ
  have hle := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.card I := Nat.pos_of_ne_zero (by intro e; rw [e] at hd; norm_num at hd)
  omega

theorem swan_three_stabilizer (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (P : U) (h : Nat.card I = 6) : ∃ τ : I, τ ≠ 1 ∧ act τ P = P := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right (by omega)] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hn : ¬ Function.Injective (fun ρ : I => act ρ P) := by
    intro he
    have hd := Nat.card_le_card_of_injective _ he
    rw [h,hc] at hd
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨a,b,he,hab⟩ := hn
  refine ⟨a⁻¹*b,fun e => hab (inv_mul_eq_one.mp e),?_⟩
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,←he]
  exact (act a).symm_apply_apply P


theorem swan_three_moved (σ : I) (hn : σ ≠ 1) :
    ∃ P : U, act σ P ≠ P := by
  by_contra h
  push Not at h
  exact hn (Subtype.ext (local_torsion_perm_faithful v W σ.val (Equiv.ext h)))

theorem swan_three_changed (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (σ τ : I) (P : U) (hp : act σ P ≠ P) (ht : act τ P = P) (C : VariableChange F) :
    ∃ Q : ((C • W)⁄L).toAffine.Point, 2 • Q = 0 ∧
      Affine.Point.map (W':=(C • W).toAffine) σ.val.toAlgHom Q ≠ Q ∧
      Affine.Point.map (W':=(C • W).toAffine) τ.val.toAlgHom Q = Q := by
  have h : auxiliaryPrime v = 2 := ite_eq_right (by omega)
  have hp₀ := (congrArg (fun n : ℕ => n • P.val) h).symm.trans P.property.1
  let : DecidableEq L := swanDecidable v L
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
  obtain ⟨e,he⟩ := swan_change_points v L W C
  let Q := e.symm P.val
  have hq : e Q = P.val := e.apply_symm_apply _
  have hq' : 2 • Q = 0 ∧ Affine.Point.map (W':=(C • W).toAffine) σ.val.toAlgHom Q ≠ Q ∧
      Affine.Point.map (W':=(C • W).toAffine) τ.val.toAlgHom Q = Q := by
    refine ⟨?_,?_,?_⟩
    · apply e.injective
      rw [map_nsmul,map_zero,hq]
      have hp' : 2 • (P.val : (W⁄L).toAffine.Point) = 0 := by
        convert hp₀ using 1
        congr 9
        all_goals exact Subsingleton.elim _ _
      exact hp'
    · intro h
      apply hp
      apply Subtype.ext
      have ht' : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (e Q) = e Q := by rw [he,h]
      rw [hq] at ht'
      exact ht'
    · apply e.injective
      rw [←he,hq]
      convert congrArg Subtype.val ht using 1
      all_goals congr 9
      all_goals exact Subsingleton.elim _ _
  refine ⟨Q,?_,?_,?_⟩
  · convert hq'.1 using 1
    congr 9
    all_goals exact Subsingleton.elim _ _
  · intro h
    apply hq'.2.1
    convert h using 1
    all_goals congr 9
    all_goals exact Subsingleton.elim _ _
  · convert hq'.2.2 using 1
    all_goals congr 9
    all_goals exact Subsingleton.elim _ _

end SelmerRank.HigherRecord
