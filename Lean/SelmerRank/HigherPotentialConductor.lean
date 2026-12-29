import SelmerRank.HigherPotentialMinimal
import SelmerRank.WildPrecisionArithmetic

/-! The tame part of the potentially multiplicative comparison follows
from the parity of the valuation of the splitting parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W V : WeierstrassCurve (LocalField v))

theorem local_potential_exponent (hC : LocalConductorInput K) (hv : 5 ≤ residueCharacteristic v)
    (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) :
    ∃ r : Fˣ, ∃ n : ℤ, (n = 0 ∨ n = 1) ∧
      w ((r:F)^2 * (-W.c₆/W.c₄)) = WithZero.exp (-n) ∧
      (localConductorExponent v hC W : ℤ) = 1+n := by
  obtain ⟨C,hmin⟩ := W.exists_isMinimal A
  let := hmin
  have hd : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW
  obtain ⟨h₁,h₂⟩ := local_potential_change v W C
  obtain ⟨n,h₄,h₆,hr,he⟩ := local_potential_orders v _ hd (h₁.symm ▸ h)
  have hn := local_potential_minimal v _ hv hd hmin n h₄ h₆
  refine ⟨C.u⁻¹,n,hn,h₂ ▸ hr,?_⟩
  have h₀ : w (C • W).Δ < 1 := by
    apply he.trans_le
    rw [←WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  have hg := (localConductorExponent_spec v hC W hW).1.2 C hmin
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W:=C • W) A with g|m|a
  · exact (h₀.ne ((localValuation_eq_one_iff v _).mpr g.goodReduction)).elim
  · have hit := (localValuation_eq_one_iff v _).mpr m.multiplicativeReduction
    rw [h₄,←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at hit
    rw [hg.2.1 m]
    omega
  · have hit : w (C • W).c₄ ≠ 1 := fun ht => a.additiveReduction.ne ((localValuation_eq_one_iff v _).mp ht)
    rw [h₄,←WithZero.exp_zero] at hit
    have hn' : n = 1 := hn.resolve_left (fun h' => hit (by rw [h',mul_zero]))
    obtain ⟨s,hs,he'⟩ := hg.2.2 a
    rw [he',hs.unique v (hC.tameSwanZero v hv W hW),hn']
    norm_num

theorem local_potential_tame (hC : LocalConductorInput K) (hv : 5 ≤ residueCharacteristic v)
    (hW : W.Δ ≠ 0) (hV : V.Δ ≠ 0)
    (h : 1 < w (W.c₄^3/W.Δ)) (h' : 1 < w (V.c₄^3/V.Δ))
    (he : ∃ u : F, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) :
    localConductorExponent v hC W = localConductorExponent v hC V := by
  obtain ⟨a,n,hn,ha,hf⟩ := local_potential_exponent v W hC hv hW h
  obtain ⟨b,m,hm,hb,hg⟩ := local_potential_exponent v V hC hv hV h'
  obtain ⟨u,hu,hq⟩ := he
  have ht : w ((b:F)^2 * (-V.c₆/V.c₄)) =
      w (((b:F)*u/a)^2) * w ((a:F)^2 * (-W.c₆/W.c₄)) := by
    rw [hq,←map_mul]
    congr 1
    field_simp
  have ht' : (b:F)*u/a ≠ 0 := div_ne_zero (mul_ne_zero b.ne_zero hu) a.ne_zero
  rw [ha,hb,map_pow,←WithZero.exp_log ((w).ne_zero_iff.mpr ht'),
    ←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at ht
  omega

end SelmerRank.HigherRecord

