import SelmerRank.HigherSquareProduct
import SelmerRank.HigherHilbertBilinear

/-! Local squareclass characters and the even valuation test. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem square_class_one {E : Type} [Field E] (x : Eˣ) :
    squareClass x = 1 ↔ ∃ y : Eˣ, y^2 = x :=
  QuotientGroup.eq_one_iff _

theorem local_square_even (x : Kˣ) (h : squareClass (finiteUnitsMap v x) = 1) :
    (2:ℤ) ∣ ordPrime K v x := by
  obtain ⟨y,hy⟩ := (square_class_one _).mp h
  have he : localOrder v (finiteUnitsMap v x) = Multiplicative.ofAdd (ordPrime K v x) := by
    change Multiplicative.ofAdd (-(localValuation v (algebraMap K F (x:K))).log) = _
    rw [localValuation_algebraMap_exp v x.ne_zero,coeffOrder_unit,WithZero.log_exp,neg_neg]
  rw [←hy,map_pow] at he
  refine ⟨(localOrder v y).toAdd,?_⟩
  rw [←show ((localOrder v y)^2).toAdd = ordPrime K v x from congrArg Multiplicative.toAdd he,
    Int.toAdd_pow]
  norm_num
  exact mul_comm _ _

theorem local_uniformizer_nonsquare :
    squareClass (finiteUnitsMap v (globalUniformizer v)) ≠ 1 := by
  intro h
  have he := local_square_even v _ h
  rw [globalUniformizer_order] at he
  norm_num at he

theorem hilbert_even_pair (hv : (6:𝓞 K) ∉ v.asIdeal) (d a : Kˣ)
    (hd : (2:ℤ) ∣ ordPrime K v d) (ha : (2:ℤ) ∣ ordPrime K v a) :
    finiteHilbertBit v d a = 0 := by
  rw [finiteHilbertBit,normBit_eq_zero]
  obtain ⟨m,hm⟩ := ha
  let π := finiteUnitsMap v (globalUniformizer v)
  have hz : localValuation v ((finiteUnitsMap v a)*(π^(-m))^2).val = 1 := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
    change localValuation v (algebraMap K F (a:K)) * localValuation v ((π^(-m)).val)^2 = _
    rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,hm,hilbert_uniformizer_value,
      ←WithZero.exp_nsmul,←WithZero.exp_add,nsmul_eq_mul,Nat.cast_ofNat,
      show -(2*m)+2* - -m = 0 by ring,WithZero.exp_zero]
  exact (quadraticNorms _).mul_mem_cancel_right (square_mem_quadraticNorms _ _) |>.mp
    (hilbert_even_unit v hv d hd _ hz)

theorem local_norm_index_dvd (d : Fˣ) : (quadraticNorms d).index ∣ 2 := by
  by_cases he : ∀ r : F, r^2 ≠ d.val
  · exact (hilbert_nonsplit_index v _ he).dvd
  obtain ⟨r,hr⟩ := not_forall.mp he
  exact hilbert_split_index _ r (not_not.mp hr)

def localBitCharacter (d : Fˣ) : SquareClasses F →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (squares F) (normBitHom d (local_norm_index_dvd v d)) (by
    rintro _ ⟨x,rfl⟩
    exact (normBit_eq_zero _ _).mpr (square_mem_quadraticNorms d x))

theorem local_bit_eval (d a : Fˣ) :
    localBitCharacter v d (squareClass a) = Multiplicative.ofAdd (normBit d a) := rfl


theorem local_bit_separation (d d' : Fˣ) (he : localBitCharacter v d = localBitCharacter v d') :
    squareClass d = squareClass d' := by
  by_contra hn
  have h : ∀ r : F, r^2 ≠ (d/d').val := by
    intro r hr
    have hr' : r ≠ 0 := fun hz => (d/d').ne_zero (by rw [←hr,hz]; simp)
    apply hn
    rw [←div_eq_one,←map_div (squareClass (K:=F)),square_class_one]
    exact ⟨Units.mk0 r hr',Units.ext hr⟩
  have h₁ : quadraticNorms (d/d') = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    rw [←normBit_eq_zero,hilbert_norm_symm,div_eq_mul_inv,normBit_mul _ (local_norm_index_dvd v a),
      hilbert_norm_symm a d,hilbert_norm_symm a (d'⁻¹)]
    have ht : normBit d a = normBit d' a := Multiplicative.ofAdd.injective
      (DFunLike.congr_fun he (squareClass a))
    rw [ht,hilbert_norm_symm d' a,hilbert_norm_symm d'⁻¹ a]
    exact (normBit_mul a (local_norm_index_dvd v a) d' d'⁻¹).symm.trans (by rw [mul_inv_cancel]; simp [normBit])
  have h₂ := hilbert_nonsplit_index v _ h
  rw [h₁,Subgroup.index_top] at h₂
  norm_num at h₂

end SelmerRank.HigherRecord
