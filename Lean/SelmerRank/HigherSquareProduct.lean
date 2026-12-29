import SelmerRank.HigherLocalSquareIndex
import SelmerRank.IdealMultiplicityCounts
import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.IntegralPolynomialPrimeSupport

/-! Global and local squareclass sizes at a finite set containing all primes over six. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Subgroup
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem order_two_count (v : FinitePrime K) :
    FractionalIdeal.count K v ((Ideal.span {(2:𝓞 K)} : Ideal (𝓞 K)) : NFFractionalIdeal K) =
      localNatOrder v (2:LocalIntegers v) := by
  rw [FractionalIdeal.coeIdeal_span_singleton,map_ofNat]
  let x := Units.mk0 (2:K) (by norm_num)
  rw [show (2:K) = (x:K) from rfl,←ordPrime_eq_count v x]
  have h := hilbert_two_value v
  rw [← map_ofNat (algebraMap K (LocalField v)) 2,localValuation_algebraMap_exp v (by norm_num),
    residueThreshold,WithZero.exp_injective.eq_iff] at h
  change ordPrime K v x = _
  rw [coeffOrder,dite_eq_right (by norm_num : (2:K) ≠ 0),neg_inj] at h
  exact h

theorem order_two_product (S : Finset (FinitePrime K)) (hS : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal) :
    ∏ v ∈ S, v.asIdeal.absNorm ^ localNatOrder v (2:LocalIntegers v) = 2 ^ Module.finrank ℚ K := by
  let I : NonzeroIntegralIdeal K :=
    ⟨Ideal.span {(2:𝓞 K)},Ideal.span_singleton_eq_bot.not.mpr (by norm_num)⟩
  have he (v : FinitePrime K) : idealPrimeMultiplicity I v = localNatOrder v (2:LocalIntegers v) := by
    have h := idealPrimeMultiplicity_count I v
    rw [show I.val = Ideal.span {(2:𝓞 K)} from rfl,order_two_count] at h
    exact_mod_cast h.symm
  have hI : I.val = idealOfOrders (idealPrimeMultiplicity I) :=
    (Ideal.finprod_heightOneSpectrum_factorization I.property).symm
  rw [idealOfOrders_eq_prod _ S (fun v hv => (he v).trans (local_order_two_eq_zero v (hS v hv)))] at hI
  have h := congrArg Ideal.absNorm hI
  rw [show I.val = Ideal.span {((2:ℕ):𝓞 K)} from rfl,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,map_prod] at h
  rw [h]
  exact Finset.prod_congr rfl fun v _ => by rw [map_pow,he]


abbrev HilbertProduct (S : Finset (FinitePrime K)) :=
  (∀ v : S, SquareClasses (LocalField v.val)) ×
    ({w : InfinitePlace K // w.IsReal} → Multiplicative (ZMod 2))

theorem hilbert_product_card (S : Finset (FinitePrime K)) (hS : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal) :
    Nat.card (HilbertProduct S) = (2 ^ (Fintype.card (InfinitePlace K) + S.card))^2 := by
  rw [Nat.card_prod,Nat.card_pi,Nat.card_fun,Nat.card_eq_fintype_card (α:=Multiplicative (ZMod 2)),
    Fintype.card_multiplicative,ZMod.card,Nat.card_eq_fintype_card,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h : ∏ v : S, Nat.card (SquareClasses (LocalField v.val)) =
      4^S.card * 2^Module.finrank ℚ K := by
    simp_rw [local_square_card]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
      Finset.prod_coe_sort S (fun v => v.asIdeal.absNorm ^ localNatOrder v (2:LocalIntegers v)),
      order_two_product S hS]
  rw [h,← InfinitePlace.card_add_two_mul_card_eq_rank K,show 4 = 2^2 by norm_num,←pow_mul,
    ←pow_add,←pow_add,←pow_mul]
  change 2^(2 * S.card + (InfinitePlace.nrRealPlaces K + 2*InfinitePlace.nrComplexPlaces K) +
    InfinitePlace.nrRealPlaces K) = _
  congr 1
  omega

theorem hilbert_product_bound (S : Finset (FinitePrime K)) (hS : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal) :
    Nat.card (HilbertProduct S) ≤ Nat.card (SquareSelmer S)^2 := by
  rw [hilbert_product_card S hS]
  exact Nat.pow_le_pow_left (square_selmer_lower S) 2

end SelmerRank.HigherRecord
