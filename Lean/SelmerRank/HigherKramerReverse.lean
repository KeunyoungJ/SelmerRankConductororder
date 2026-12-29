import SelmerRank.HigherKramerUniformizer
import SelmerRank.HigherKramerTwistDimension
import SelmerRank.HigherKramerBad

/-! Apply the remaining bad-reduction formula to the ramified twist
itself, using equality of the two norm dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

theorem kramer_uniformizer_of_bad (H : KramerBadInput R) : UniformizerGoodSign R := by
  intro v p hv hg
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let d := globalUniformizer v
  let e := finiteUnitsMap v d
  let h : ∀ z : F, z^2 ≠ e.val := odd_order_local_nonsquare v d (by rw [show d = globalUniformizer v from rfl,globalUniformizer_order]; decide)
  let W := localEquation v p
  let V := localTwistEquation v d p
  have ho : ¬ (2:ℤ) ∣ ordPrime K v d := by rw [show d = globalUniformizer v from rfl,globalUniformizer_order]; decide
  have hd : W.Δ ≠ 0 := by
    intro h
    change localValuation v W.Δ = 1 at hg
    rw [h,map_zero] at hg
    exact zero_ne_one hg
  have ht : V.Δ = e.val^6 * W.Δ := by
    simp [V,W,localTwistEquation,localEquation,e,finiteUnitsMap,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hv' : V.Δ ≠ 0 := by rw [ht]; exact mul_ne_zero (pow_ne_zero _ e.ne_zero) hd
  have htw := H v V.a₄ V.a₆ e h hv'
    (Or.inr (by change localConductorExponent v hC (localTwistEquation v d p) ≠ 0
                rw [kramer_uniformizer_exponent v hC (residueCharacteristic_tame v hv) p hg]
                decide))
  have he : (⟨e,0,0,0⟩ : VariableChange F) • localShortTwist V.a₄ V.a₆ e = W := by
    ext1 <;> simp [V,W,localShortTwist,localShort,localEquation,localTwistEquation,e,finiteUnitsMap,variableChange_a₁,variableChange_a₂,
      variableChange_a₃,variableChange_a₄,variableChange_a₆] <;> field_simp
  have htw' : (localShortTwist V.a₄ V.a₆ e).Δ ≠ 0 := by
    intro hz
    apply hd
    rw [←he,variableChange_Δ,hz,mul_zero]
  have hc := R.change v _ (⟨e,0,0,0⟩ : VariableChange F) htw'
  rw [he] at hc
  have hx : Units.mk0 V.Δ hv' = e^6 * localDiscUnit v p := by
    rw [localDiscUnit,dite_eq_left hd]
    apply Units.ext
    rw [Units.val_mk0,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0]
    exact ht
  have hb := kramer_twist_dimension v d ho p hv hg hd hv'
  change (quadraticNormDimension e h V : ZMod 2) =
    R.bit v (localShortTwist V.a₄ V.a₆ e) + R.bit v V + normBit e (-1 * Units.mk0 V.Δ hv') at htw
  change quadraticNormDimension e h W = quadraticNormDimension e h V at hb
  rw [←hb,←hc,hx,mul_left_comm (-1),normBit_mul _ (local_norm_index_dvd v _),
    normBit_pow_even _ _ 3,zero_add,kramer_unit_root v R _ (localEquation_integral v p) hg,zero_add] at htw
  have hcard := goodRamifiedNorm_card (good_ramified_direct K) v d ho p hv hg
  have hδ := kramer_disc_parity v d ho p hv hg
  change Nat.card (quadraticNormQuotient e h W) = _ at hcard
  rw [kramer_finite_card v e h W hd] at hcard
  rw [←hcard,Nat.log_pow (by decide : 1 < 2),htw,normBit_mul _ (local_norm_index_dvd v _),
    ←add_assoc,add_eq_right] at hδ
  exact (add_eq_zero_iff_eq_neg.mp hδ).trans (neg_eq_iff_add_eq_zero.mpr (bit_add_self _))

end SelmerRank.HigherRecord

