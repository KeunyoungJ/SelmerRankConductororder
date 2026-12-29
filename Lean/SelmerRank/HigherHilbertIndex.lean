import SelmerRank.HigherHilbertOdd

/-! The tame norm index and the unit test for ramification. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "w" => localValuation v
local notation "π" => finiteUnitsMap v (globalUniformizer v)

theorem hilbert_uniformizer_value (m : ℤ) :
    w (π^m).val = WithZero.exp (-m) := by
  rw [←map_zpow]
  exact localValuation_uniformizer v m

theorem hilbert_normalize (d : Fˣ) (n : ℤ) (h : w d.val = WithZero.exp (-n))
    (hn : (2:ℤ) ∣ n) :
    ∃ u : Fˣ, w u.val = 1 ∧ quadraticNorms u = quadraticNorms d := by
  obtain ⟨m,rfl⟩ := hn
  refine ⟨d*(π^(-m))^2,?_,quadraticNorms_square_mul _ _⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,h,hilbert_uniformizer_value,←WithZero.exp_nsmul,←WithZero.exp_add,
    nsmul_eq_mul,Nat.cast_ofNat,show -(2*m)+2* - -m = 0 by ring,WithZero.exp_zero]

theorem hilbert_even_unit (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Kˣ)
    (he : (2:ℤ) ∣ ordPrime K v d) (a : Fˣ) (ha : w a.val = 1) :
    a ∈ quadraticNorms (finiteUnitsMap v d) := by
  have hd : w (finiteUnitsMap v d).val = WithZero.exp (-ordPrime K v d) := by
    change w (algebraMap K F (d:K)) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit]
  obtain ⟨u,hu,h⟩ := hilbert_normalize v _ _ hd he
  rw [←h]
  exact hilbert_unit_norm v hv u a hu ha

theorem hilbert_tame_ramified (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Kˣ) :
    finiteRamified v d ↔ ¬ (2:ℤ) ∣ ordPrime K v d := by
  constructor
  · rintro ⟨a,ha,hn⟩ he
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one] at ha
    exact hn ((normBit_eq_zero _ _).mpr (hilbert_even_unit v hv d he a ha))
  · intro h
    obtain ⟨a,ha,hn⟩ := hilbert_nonsquare_unit v hv
    refine ⟨a,?_,fun e => hn (hilbert_odd_unit v d h a ha ((normBit_eq_zero _ _).mp e))⟩
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one]
    exact ha

theorem hilbert_even_index (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Kˣ)
    (he : (2:ℤ) ∣ ordPrime K v d) :
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2 := by
  rw [Subgroup.index_dvd_two_iff]
  refine ⟨π,fun a => ?_⟩
  have h (b : Fˣ) (hb : (2:ℤ) ∣ (w b.val).log) : b ∈ quadraticNorms (finiteUnitsMap v d) := by
    obtain ⟨m,hm⟩ := hb
    have hz : w (b*(π^m)^2).val = 1 := by
      rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,←WithZero.exp_log
        ((w).ne_zero_iff.mpr b.ne_zero),hm,hilbert_uniformizer_value,
        ←WithZero.exp_nsmul,←WithZero.exp_add,nsmul_eq_mul,Nat.cast_ofNat,show 2*m+2* -m = 0 by ring,WithZero.exp_zero]
    exact (quadraticNorms _).mul_mem_cancel_right (square_mem_quadraticNorms _ _) |>.mp
      (hilbert_even_unit v hv d he _ hz)
  by_cases ha : (2:ℤ) ∣ (w a.val).log
  · exact Or.inr (h a ha)
  left
  apply h
  rw [Units.val_mul,map_mul,show w (π).val = WithZero.exp (-1) from by
    simpa using hilbert_uniformizer_value v 1,
    ←WithZero.exp_log ((w).ne_zero_iff.mpr a.ne_zero),←WithZero.exp_add,WithZero.log_exp]
  omega

theorem hilbert_odd_index (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Kˣ)
    (he : ¬ (2:ℤ) ∣ ordPrime K v d) :
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2 := by
  let : Fintype k := Fintype.ofFinite _
  let D := finiteUnitsMap v d
  let N := quadraticNorms D
  obtain ⟨c,hc,hn⟩ := hilbert_nonsquare_unit v hv
  have hu (a : Fˣ) (ha : w a.val = 1) : a*c ∈ N ∨ a ∈ N := by
    let U : A := ⟨a.val,ha.le⟩
    let V : A := ⟨c.val,hc.le⟩
    have hU := (localResidue_nonzero_iff_valuation_one v U).mpr ha
    have hV := (localResidue_nonzero_iff_valuation_one v V).mpr hc
    rcases hilbert_residue_square_pair (φ U) (φ V) hU hV with h|h|h
    · exact Or.inr (hilbert_unit_square v hv a ha h D)
    · exact (hn h).elim
    · have hz : w (a*c).val = 1 := by rw [Units.val_mul,map_mul,ha,hc,mul_one]
      rw [←map_mul] at h
      exact Or.inl (hilbert_unit_square v hv _ hz h D)
  rw [Subgroup.index_dvd_two_iff]
  refine ⟨c,fun a => ?_⟩
  have hD : w (-D).val = WithZero.exp (-ordPrime K v d) := by
    rw [Units.val_neg,(w).map_neg]
    change w (algebraMap K F (d:K)) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit]
  let n := (w a.val).log
  let p : ℤ := n % 2
  have hp : (2:ℤ) ∣ n + p * -ordPrime K v d := by
    have hp' : p = n%2 := rfl
    have h : p = 0 ∨ p = 1 := by omega
    rcases h with h|h <;> rw [h] <;> omega
  obtain ⟨m,hm⟩ := hp
  let b := (-D)^p*(π^m)^2
  have hb : b ∈ N := N.mul_mem (N.zpow_mem (show -D ∈ N from ⟨0,1,by simp⟩) p)
    (square_mem_quadraticNorms _ _)
  have hz : w (a*b).val = 1 := by
    unfold b
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val,
      map_mul,map_mul,map_pow,map_zpow₀,hD,hilbert_uniformizer_value,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr a.ne_zero),←WithZero.exp_zsmul,
      ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_add,
      zsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,←add_assoc]
    change WithZero.exp (n + p * -ordPrime K v d + 2 * -m) = 1
    rw [hm,show 2*m + 2 * -m = 0 by ring,WithZero.exp_zero]
  rcases hu (a*b) hz with h|h
  · rw [mul_right_comm] at h
    exact Or.inl ((N.mul_mem_cancel_right hb).mp h)
  · exact Or.inr ((N.mul_mem_cancel_right hb).mp h)
end SelmerRank.HigherRecord

