import SelmerRank.QuadraticSignedTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank

open QuadraticTransfer
variable {K : Type} [Field K] [CharZero K] (d : Kˣ)

def geometricSquareRoot : AlgebraicClosure K :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (d:K)) zero_lt_two).choose

omit [CharZero K] in
theorem geometricSquareRoot_sq :
    geometricSquareRoot d ^2 = algebraMap K (AlgebraicClosure K) (d:K) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (d:K)) zero_lt_two).choose_spec

omit [CharZero K] in
theorem geometricSquareRoot_ne_zero : geometricSquareRoot d ≠ 0 := by
  intro h
  have he := geometricSquareRoot_sq d
  rw [h,zero_pow (by decide)] at he
  exact d.ne_zero ((algebraMap K (AlgebraicClosure K)).injective (by simpa using he.symm))

theorem geometricSquareRoot_ne_neg : geometricSquareRoot d ≠ -geometricSquareRoot d := by
  intro he
  have hz : (2:AlgebraicClosure K)*geometricSquareRoot d=0 := by linear_combination he
  exact (mul_ne_zero (by norm_num) (geometricSquareRoot_ne_zero d)) hz

omit [CharZero K] in
theorem geometricSquareRoot_galois (σ : GaloisAut K) :
    σ (geometricSquareRoot d) = geometricSquareRoot d ∨
      σ (geometricSquareRoot d) = -geometricSquareRoot d := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,geometricSquareRoot_sq,AlgEquiv.commutes]

def quadraticGaloisBit (σ : GaloisAut K) : ZMod 2 :=
  if σ (geometricSquareRoot d) = geometricSquareRoot d then 0 else 1

omit [CharZero K] in
theorem quadraticGaloisBit_eq_zero (σ : GaloisAut K) :
    quadraticGaloisBit d σ = 0 ↔ σ (geometricSquareRoot d) = geometricSquareRoot d := by
  unfold quadraticGaloisBit
  split <;> simp_all

theorem quadraticGaloisBit_of_neg (σ : GaloisAut K)
    (h : σ (geometricSquareRoot d) = -geometricSquareRoot d) :
    quadraticGaloisBit d σ = 1 := by
  rw [quadraticGaloisBit,ite_eq_right]
  intro he
  exact geometricSquareRoot_ne_neg d (he.symm.trans h)

theorem quadraticGaloisBit_mul (σ τ : GaloisAut K) :
    quadraticGaloisBit d (σ*τ) = quadraticGaloisBit d σ + quadraticGaloisBit d τ := by
  rcases geometricSquareRoot_galois d σ with hs|hs <;> rcases geometricSquareRoot_galois d τ with ht|ht
  · have he : (σ*τ) (geometricSquareRoot d) = geometricSquareRoot d := by
      change σ (τ (geometricSquareRoot d)) = _
      rw [ht,hs]
    rw [(quadraticGaloisBit_eq_zero d _).mpr he,(quadraticGaloisBit_eq_zero d _).mpr hs,
      (quadraticGaloisBit_eq_zero d _).mpr ht,zero_add]
  · have he : (σ*τ) (geometricSquareRoot d) = -geometricSquareRoot d := by
      change σ (τ (geometricSquareRoot d)) = _
      rw [ht,map_neg,hs]
    rw [quadraticGaloisBit_of_neg d _ he,(quadraticGaloisBit_eq_zero d _).mpr hs,
      quadraticGaloisBit_of_neg d _ ht,zero_add]
  · have he : (σ*τ) (geometricSquareRoot d) = -geometricSquareRoot d := by
      change σ (τ (geometricSquareRoot d)) = _
      rw [ht,hs]
    rw [quadraticGaloisBit_of_neg d _ he,quadraticGaloisBit_of_neg d _ hs,
      (quadraticGaloisBit_eq_zero d _).mpr ht,add_zero]
  · have he : (σ*τ) (geometricSquareRoot d) = geometricSquareRoot d := by
      change σ (τ (geometricSquareRoot d)) = _
      rw [ht,map_neg,hs,neg_neg]
    rw [(quadraticGaloisBit_eq_zero d _).mpr he,quadraticGaloisBit_of_neg d _ hs,
      quadraticGaloisBit_of_neg d _ ht]
    decide

def quadraticGaloisCharacter : GaloisAut K →* Multiplicative (ZMod 2) where
  toFun σ := Multiplicative.ofAdd (quadraticGaloisBit d σ)
  map_one' := by
    change quadraticGaloisBit d 1 = 0
    exact (quadraticGaloisBit_eq_zero d _).mpr rfl
  map_mul' := quadraticGaloisBit_mul d

theorem quadraticGaloisCharacter_ker (σ : GaloisAut K) :
    σ ∈ (quadraticGaloisCharacter d).ker ↔ σ (geometricSquareRoot d) = geometricSquareRoot d :=
  quadraticGaloisBit_eq_zero d σ

theorem quadraticGaloisCharacter_nontrivial (h : ∀ r : K, r^2 ≠ (d:K)) :
    ∃ σ : GaloisAut K, bit (quadraticGaloisCharacter d) σ = 1 := by
  by_contra! hh
  have hfix (σ : GaloisAut K) : σ (geometricSquareRoot d) = geometricSquareRoot d := by
    rcases geometricSquareRoot_galois d σ with hs|hs
    · exact hs
    · exact False.elim (hh σ (quadraticGaloisBit_of_neg d σ hs))
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (geometricSquareRoot d)).mpr hfix
  apply h r
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_pow,hr,geometricSquareRoot_sq]

theorem quadraticGaloisCharacter_locallyConstant :
    IsLocallyConstant (fun σ => bit (quadraticGaloisCharacter d) σ) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  let S : Set (GaloisAut K) := {g | g (geometricSquareRoot d) = geometricSquareRoot d}
  let U : Set (GaloisAut K) := (fun g => σ⁻¹*g) ⁻¹' S
  have hS : IsOpen S := stabilizer_isOpen_of_isIntegral (geometricSquareRoot d)
  refine ⟨U,hS.preimage (continuous_const.mul continuous_id),?_,?_⟩
  · change (σ⁻¹*σ) (geometricSquareRoot d) = geometricSquareRoot d
    rw [inv_mul_cancel]
    rfl
  · intro g hg
    have hfix : bit (quadraticGaloisCharacter d) (σ⁻¹*g) = 0 :=
      (quadraticGaloisBit_eq_zero d _).mpr hg
    rw [bit_mul,bit_inv] at hfix
    exact (neg_add_eq_zero.mp hfix).symm

end SelmerRank
