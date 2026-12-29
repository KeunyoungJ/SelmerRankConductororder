import SelmerRank.EllipticNorm

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem odd_order_local_nonsquare (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    ∀ r : LocalField v, r^2 ≠ algebraMap K (LocalField v) (d:K) := by
  intro r hr
  have hd : algebraMap K (LocalField v) (d:K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr d.ne_zero
  have hr0 : r ≠ 0 := fun h => hd (by rw [← hr,h,zero_pow (by decide : 2 ≠ 0)])
  have he := congrArg (localValuation v) hr
  rw [map_pow,localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,
    ← WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hr0),← WithZero.exp_nsmul,
    WithZero.exp_injective.eq_iff,nsmul_eq_mul] at he
  exact hodd ⟨-(localValuation v r).log,by omega⟩

def localQuadraticPolynomial (v : FinitePrime K) (d : Kˣ) : (LocalField v)[X] :=
  X^2-C (algebraMap K (LocalField v) (d:K))

theorem localQuadraticPolynomial_irreducible (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) : Irreducible (localQuadraticPolynomial v d) :=
  (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr (odd_order_local_nonsquare v d hodd)

abbrev OddQuadraticField (v : FinitePrime K) (d : Kˣ) (_hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :=
  AdjoinRoot (localQuadraticPolynomial v d)

abbrev oddQuadratic_irreducible (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    Fact (Irreducible (localQuadraticPolynomial v d)) :=
  ⟨localQuadraticPolynomial_irreducible v d hodd⟩

instance oddQuadraticField_field (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    Field (OddQuadraticField v d hodd) :=
  @AdjoinRoot.instField (LocalField v) _ (localQuadraticPolynomial v d) (oddQuadratic_irreducible v d hodd)

instance oddQuadraticField_algebra (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    Algebra (LocalField v) (OddQuadraticField v d hodd) := by
  unfold OddQuadraticField
  infer_instance

theorem oddQuadraticField_finrank (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    Module.finrank (LocalField v) (OddQuadraticField v d hodd) = 2 := by
  have hb := (AdjoinRoot.powerBasis (localQuadraticPolynomial_irreducible v d hodd).ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim,localQuadraticPolynomial,natDegree_X_pow_sub_C] at hb
  exact hb

instance oddQuadraticField_finiteDimensional (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    FiniteDimensional (LocalField v) (OddQuadraticField v d hodd) :=
  Module.finite_of_finrank_pos (by rw [oddQuadraticField_finrank]; decide)

instance oddQuadraticField_isGalois (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d) :
    IsGalois (LocalField v) (OddQuadraticField v d hodd) := by
  let : CharZero (LocalField v) := ⟨fun m n h => by
    apply Nat.cast_injective (R := K)
    apply (algebraMap K (LocalField v)).injective
    simpa only [map_natCast] using h⟩
  let := oddQuadratic_irreducible v d hodd
  have hζ : (primitiveRoots 2 (LocalField v)).Nonempty :=
    ⟨-1,(mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  let : IsSplittingField (LocalField v) (OddQuadraticField v d hodd) (X^2-C (algebraMap K (LocalField v) (d:K))) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ (localQuadraticPolynomial_irreducible v d hodd)
  exact isGalois_of_isSplittingField_X_pow_sub_C hζ (localQuadraticPolynomial_irreducible v d hodd) (OddQuadraticField v d hodd)

end SelmerRank
