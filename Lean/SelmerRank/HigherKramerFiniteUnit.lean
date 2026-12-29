import SelmerRank.HigherKramerResidueCoordinate

/-! Base units become squares in the quadratic residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k l : Type} [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]

theorem kramer_finite_unit (hf : Module.finrank k l = 2)
    (hk : ringChar k ≠ 2) (hl : ringChar l ≠ 2)
    (b : k) (hb : b ≠ 0) : ∃ s : l, s^2 = algebraMap k l b := by
  let i := algebraMap k l
  have hs : IsSquare (i b) := by
    rw [FiniteField.isSquare_iff hl ((map_ne_zero i).mpr hb),
      Module.card_eq_pow_finrank (K:=k) (V:=l),hf]
    obtain ⟨n,hn⟩ : ∃ n, Fintype.card k = 2*n+1 :=
      ⟨Fintype.card k/2,by have h' := FiniteField.odd_card_of_char_ne_two hk; omega⟩
    have he : Fintype.card k ^ 2 / 2 = (Fintype.card k-1)*(n+1) := by
      rw [hn,show 2*n+1-1 = 2*n by omega]
      apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [he,pow_mul,←map_pow,FiniteField.pow_card_sub_one_eq_one _ hb,map_one,one_pow]
  obtain ⟨s,hs⟩ := hs
  exact ⟨s,(pow_two s).trans hs.symm⟩

end SelmerRank.HigherRecord

