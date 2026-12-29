import SelmerRank.CubicArchResidueDiscrepancy
import SelmerRank.CubicBodyCoefficient

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField BigOperators

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

theorem cubicRecordCylinders_finite (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (c : ℕ) : Finite (CubicRecordCylinders S I c) := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let _ := twistedResidueTuple_finite (CubicRecordPlaces S I) (cubicRecordOrders S I c) 10
  unfold CubicRecordCylinders
  infer_instance

theorem cubicRecordCylinders_card (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (c : ℕ) : Nat.card (CubicRecordCylinders S I c) =
      Nat.card (RecordResidues I (fun _ => recordModulus S I c) 10) := by
  let T := CubicRecordPlaces S I
  let n := cubicRecordOrders S I c
  let J := recordModulus S I c
  have hfin : ∀ v ∉ T, recordPrecisionOrder S I c v = 0 := by
    intro v hv
    exact ite_eq_right hv
  have hn : (J.val.absNorm:ℝ) = ∏ v : T, primeNorm v.val^(n v) := by
    change ((idealOfOrders (recordPrecisionOrder S I c)).absNorm:ℝ) = _
    rw [idealOfOrders_eq_prod _ T hfin]
    have he := Finset.prod_attach T (fun v => primeNorm v^(recordPrecisionOrder S I c v))
    refine Eq.trans ?_ he.symm
    simp [map_prod,map_pow,primeNorm]
  have ht : Nat.card (TwistedResidueTuple T n 10) = J.val.absNorm^10 := by
    apply Nat.cast_injective (R:=ℝ)
    rw [twistedResidueTuple_card_real,Nat.cast_pow,hn,←Finset.prod_pow]
    simp_rw [pow_mul]
  change Nat.card (RecordSubset I × TwistedResidueTuple T n 10) =
    Nat.card (Σ _ : RecordSubset I, Fin 10 → (𝓞 K ⧸ J.val))
  rw [Nat.card_congr (Equiv.sigmaEquivProd _ _),Nat.card_prod,Nat.card_prod,ht,
    Nat.card_fun,show Nat.card (Fin 10) = 10 by simp,←Submodule.cardQuot_apply,←Ideal.absNorm_apply]

theorem cubicRecordCylinders_saving (S : Finset (FinitePrime K)) (c : ℕ) (δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*10+3:ℕ) < cubicLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ e : ∀ I, CubicRecordCylinders S I c → ℝ,
      (∀ I ∈ T, ∀ z, |e I z| ≤ B*Z^(5/6-cubicLatticeSaving K)) →
      |∑ I ∈ T, ∑ᶠ z, e I z| ≤ C*B*Z^(5/6-cubicLatticeSaving K/2) := by
  obtain ⟨C,hc,h⟩ := recordLatticeError_saving (K:=K) 10 (2*c) (recordModulusConstant S c)
    (5/6) (cubicLatticeSaving K) δ hd cubicLatticeSaving_pos hsmall
  refine ⟨C,hc,?_⟩
  intro Z B hZ hB T hT e he
  apply h Z B hZ hB (fun I _ => recordModulus S I c) (fun I _ => recordModulus_norm_le S I c)
    T hT (fun I => ∑ᶠ z, e I z)
  intro I hI
  let _ := cubicRecordCylinders_finite S I c
  let : Fintype (CubicRecordCylinders S I c) := Fintype.ofFinite _
  rw [←cubicRecordCylinders_card,finsum_eq_sum_of_fintype]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => he I hI z)).trans_eq
    (by simp [Nat.card_eq_fintype_card,mul_assoc]))

end SelmerRank.CubicPoint
