import SelmerRank.HigherRecordCylinders
import SelmerRank.HigherRecordHaar

/-! The omitted-band coefficient is bounded by the norm of the
record ideal, with the fixed places excluded from its support. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

theorem band_weight (I : NonzeroIntegralIdeal K) (h : (D.recordEvent S I).Nonempty) :
    (3:ℝ)^(idealPrimeSupport I \ S).card ≤ (I.val.absNorm:ℝ) := by
  obtain ⟨x,hx⟩ := h
  rw [idealNorm_prod,←Finset.prod_const]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by norm_num) ?_)
    (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
      (fun v _ => pow_nonneg (primeNorm_pos v).le _) (fun v _ _ => one_le_pow₀ (primeNorm_one_le v)))
  intro v hv
  obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
  have he := hx v hv
  change x v ∈ D.recordRegion S v (idealPrimeMultiplicity I v) at he
  have hj : 2 ≤ idealPrimeMultiplicity I v := by
    by_contra hn
    rw [recordRegion,ite_eq_right (not_or.mpr ⟨hv',hn⟩)] at he
    exact he
  exact (show (3:ℝ) ≤ 2^2 by norm_num).trans ((pow_le_pow_left₀ (by norm_num)
    (primeNorm_two_le v) 2).trans (pow_le_pow_right₀ (primeNorm_one_le v) hj))

theorem band_saving (c d : ℕ) (δ κ : ℝ)
    (hd : 0 < δ) (hk : 0 < κ) (hsmall : δ*(2*c*d+3:ℕ) < κ/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ err : ∀ I, Residues S I c d → ℝ,
      (∀ I ∈ T, ∀ z, |err I z| ≤ B*Z^(5/6-κ)) →
      |∑ I ∈ T, if (D.recordEvent S I).Nonempty then
        (3:ℝ)^(idealPrimeSupport I \ S).card * ∑ᶠ z, err I z else 0| ≤
        C*B*Z^(5/6-κ/2+δ) := by
  obtain ⟨C,hc,h⟩ := recordLatticeError_saving (K:=K) d (2*c) (recordModulusConstant S c)
    (5/6) κ δ hd hk hsmall
  refine ⟨C,hc,?_⟩
  intro Z B hZ hB T hT err he
  have hZ' := zero_lt_one.trans_le hZ
  rw [Real.rpow_add hZ',mul_assoc C B,←mul_assoc B,show B * Z^(5/6-κ/2) * Z^δ =
    B*Z^δ * Z^(5/6-κ/2) by ring,←mul_assoc C]
  apply h Z (B*Z^δ) hZ (by positivity) (fun I _ => recordModulus S I c)
    (fun I _ => recordModulus_norm_le S I c) T hT
  intro I hI
  let _ := twistedResidueTuple_finite (places S I) (orders S I c) d
  let : Fintype (Residues S I c d) := Fintype.ofFinite _
  rw [←card,Nat.card_prod]
  split
  · rename_i hnon
    rw [abs_mul,abs_of_nonneg (by positivity),finsum_eq_sum_of_fintype]
    have hx : |∑ z, err I z| ≤ (Nat.card (Residues S I c d):ℝ)*B*Z^(5/6-κ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => he I hI z)).trans_eq
        (by simp [Nat.card_eq_fintype_card,mul_assoc]))
    refine (mul_le_mul ((band_weight D S I hnon).trans (hT I hI)) hx (abs_nonneg _) (by positivity)).trans ?_
    rw [Nat.cast_mul]
    have hprod : (1:ℝ) ≤ Nat.card (RecordSubset I) := by
      rw [recordSubset_card,Nat.cast_pow,Nat.cast_ofNat]
      exact one_le_pow₀ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
        (by positivity)) (by positivity))
    apply le_of_eq
    ring
  · rw [abs_zero]
    positivity

end SelmerRank.HigherRecord
