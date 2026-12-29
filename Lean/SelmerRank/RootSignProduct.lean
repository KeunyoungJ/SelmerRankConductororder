import SelmerRank.RootNumbers
import SelmerRank.CorankArithmetic
import SelmerRank.HigherKramerLocal

/-! The sign of the product of the local root numbers, with the infinite
places counted once each. The local signs are supplied by the external
epsilon-factor formula. -/
set_option autoImplicit false
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

/-- Interpret a local bit as a real sign, with 1 denoting the negative sign. -/
def bitSign (b : ZMod 2) : ℝ := if b = 1 then -1 else 1

theorem bit_sign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have h₀ : (0 : ZMod 2) ≠ 1 := by decide
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;>
    simp [bitSign, h, h₀]

theorem bit_sign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ v ∈ s, f v) = ∏ v ∈ s, bitSign (f v) := by
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert v s hv ih => rw [Finset.sum_insert hv, Finset.prod_insert hv, bit_sign_add, ih]

theorem bit_sign_injective : Function.Injective bitSign := by
  intro a b hab
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h₀ : (0 : ZMod 2) ≠ 1 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl
  all_goals norm_num [bitSign, h₀] at hab
  all_goals rfl

theorem bit_sign_nat (m : ℕ) : bitSign m = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp [bitSign]
  | succ m ih => rw [Nat.cast_succ, bit_sign_add, ih, pow_succ]; simp [bitSign]

theorem bit_sign_norm {F : Type} [Field F] (d a : Fˣ) :
    bitSign (normBit d a) = if ∃ x y : F, x ^ 2 - d.val * y ^ 2 = a.val then 1 else -1 := by
  have h₀ : (0 : ZMod 2) ≠ 1 := by decide
  change bitSign (if ∃ x y : F, x ^ 2 - d.val * y ^ 2 = a.val then 0 else 1) = _
  split <;> simp [bitSign, h₀]

variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

/-- Dokchitser–Dokchitser, Theorem 1.5, for the short model and the
quadratic norm equation for the Hilbert symbol. Use the same local
epsilon signs in `R` here, in the stability hypothesis and in parity. -/
def KramerTunnellSignInput : Prop :=
    ∀ (v : FinitePrime K) (a b : LocalField v) (d : (LocalField v)ˣ),
      letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
      ∀ (h : ∀ z : LocalField v, z ^ 2 ≠ d.val) (_ : (localShort a b).Δ ≠ 0),
        bitSign (R.bit v (localShort a b)) * bitSign (R.bit v (localShortTwist a b d)) *
          (if ∃ x y : LocalField v, x ^ 2 - d.val * y ^ 2 = -(localShort a b).Δ then 1 else -1) =
        (-1 : ℝ) ^ quadraticNormDimension d h (localShort a b)

/-- Convert the product of signs to the additive identity on the actual
norm quotient used by the count. -/
theorem kramer_of_sign_identity
    (hKT : KramerTunnellSignInput R) : KramerTunnellFiniteInput R := by
  intro v a b d
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd
  apply bit_sign_injective
  rw [bit_sign_nat, bit_sign_add, bit_sign_add, bit_sign_norm, mul_comm (bitSign (R.bit v _))]
  simpa only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0, neg_mul, one_mul] using
    (hKT v a b d h hd).symm

/-- The global sign used by the rank and matching statements is the
product of the finite local signs and the archimedean factors. -/
theorem root_sign_product (E : IsoClass K) :
    rootSign (rootNegative R E) =
      (∏ᶠ v, bitSign (finiteRootBit R E v)) *
        ∏ _v : NumberField.InfinitePlace K, (-1 : ℝ) := by
  have hf := finiteRootBit_support R E
  let s := hf.toFinset
  have hs : Function.mulSupport (fun v => bitSign (finiteRootBit R E v)) ⊆ s := by
    intro v hv
    apply hf.mem_toFinset.mpr
    intro h
    apply hv
    simp [bitSign, h]
  have hi : bitSign (Nat.card (NumberField.InfinitePlace K)) =
      ∏ _v : NumberField.InfinitePlace K, (-1 : ℝ) := by
    simpa [Nat.card_eq_fintype_card, bitSign] using
      bit_sign_sum (Finset.univ : Finset (NumberField.InfinitePlace K)) (fun _ => 1)
  rw [show rootSign (rootNegative R E) = bitSign (globalRootBit R E) by
    simp [rootSign, rootNegative, bitSign], globalRootBit, bit_sign_add, hi,
    finsum_eq_sum_of_support_subset _ (s := s) (fun _ => hf.mem_toFinset.mpr),
    finprod_eq_prod_of_mulSupport_subset _ hs, bit_sign_sum]

end SelmerRank.HigherRecord
