import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F]

/-- The norm image of the quadratic étale algebra with square root of d.
The equation also describes the norm image in the split case. -/
def quadraticNorms (d : Fˣ) : Subgroup Fˣ where
  carrier := {a | ∃ x y : F, x^2 - (d:F)*y^2 = (a:F)}
  one_mem' := ⟨1,0,by simp⟩
  mul_mem' := by
    rintro a b ⟨x,y,hx⟩ ⟨z,w,hz⟩
    refine ⟨x*z+(d:F)*y*w,x*w+y*z,?_⟩
    rw [Units.val_mul,← hx,← hz]
    ring
  inv_mem' := by
    rintro a ⟨x,y,h⟩
    refine ⟨x/(a:F),y/(a:F),?_⟩
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination h

theorem square_mem_quadraticNorms (d a : Fˣ) :
    a^2 ∈ quadraticNorms d := by
  exact ⟨a,0,by simp⟩

theorem quadraticNorms_square_mul (d u : Fˣ) :
    quadraticNorms (d*u^2) = quadraticNorms d := by
  ext a
  change (∃ x y : F, x^2 - ((d*u^2 : Fˣ):F)*y^2 = (a:F)) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x,(u:F)*y,?_⟩
    push_cast at h
    linear_combination h
  · rintro ⟨x,y,h⟩
    refine ⟨x,y/(u:F),?_⟩
    push_cast
    field_simp
    exact h

def normBit (d a : Fˣ) : ZMod 2 :=
  if a ∈ quadraticNorms d then 0 else 1

theorem normBit_eq_zero (d a : Fˣ) :
    normBit d a = 0 ↔ a ∈ quadraticNorms d := by
  simp [normBit]

theorem normBit_mul (d : Fˣ) (h : (quadraticNorms d).index ∣ 2)
    (a b : Fˣ) : normBit d (a*b) = normBit d a + normBit d b := by
  rcases (Nat.dvd_prime Nat.prime_two).mp h with hh|hh
  · have ht := Subgroup.index_eq_one.mp hh
    simp [normBit,ht]
  · rw [normBit,Subgroup.mul_mem_iff_of_index_two hh]
    by_cases ha : a ∈ quadraticNorms d <;> by_cases hb : b ∈ quadraticNorms d <;>
      simp [normBit,ha,hb]
    decide

def normBitHom (d : Fˣ) (h : (quadraticNorms d).index ∣ 2) :
    Fˣ →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (normBit d a)
  map_one' := by simp [normBit]
  map_mul' a b := congrArg Multiplicative.ofAdd (normBit_mul d h a b)

theorem normBit_zpow (d : Fˣ) (h : (quadraticNorms d).index ∣ 2)
    (a : Fˣ) (n : ℤ) : normBit d (a^n) = (n : ZMod 2)*normBit d a := by
  have he := congrArg Multiplicative.toAdd (map_zpow (normBitHom d h) a n)
  simpa [normBitHom,zsmul_eq_mul] using he

theorem normBit_pow_even (d a : Fˣ) (n : ℕ) :
    normBit d (a^(2*n)) = 0 := by
  rw [normBit_eq_zero,pow_mul]
  exact (quadraticNorms d).pow_mem (square_mem_quadraticNorms d a) n

theorem normBit_square_mul (d u a : Fˣ) :
    normBit (d*u^2) a = normBit d a := by
  rw [normBit,quadraticNorms_square_mul,normBit]

end SelmerRank
