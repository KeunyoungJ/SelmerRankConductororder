import SelmerRank.TwoTorsionCoordinates
import SelmerRank.PrimaryFiniteLayers

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)

theorem geometricMultiplication_twoPower [W.IsElliptic] (a : ℕ) :
    ∀ P : GeometricPoints W, ∃ Q, 2^a • Q=P := by
  induction a with
  | zero => intro P; exact ⟨P,by simp⟩
  | succ a ih =>
    intro P
    obtain ⟨R,hR⟩ := ih P
    obtain ⟨Q,hQ⟩ := geometricMultiplication_two W R
    exact ⟨Q,by rw [pow_succ',mul_nsmul,hQ,hR]⟩

theorem geometricTwoPower_finite (a : ℕ) : Finite (GeometricTorsion W (2^a)) := by
  let : Finite (killedSubgroup (GeometricPoints W) 2) := geometricTwoTorsion_finite W
  exact killed_primePower_finite 2 a

theorem geometricTwoPower_card_le (a : ℕ) :
    Nat.card (GeometricTorsion W (2^a)) ≤ (2^a)^2 := by
  let : Finite (killedSubgroup (GeometricPoints W) 2) := geometricTwoTorsion_finite W
  calc
    _ ≤ (Nat.card (GeometricTorsion W 2))^a := killed_primePower_card_le 2 a
    _ ≤ 4^a := Nat.pow_le_pow_left (geometricTwoTorsion_card_le W) _
    _ = _ := by rw [← pow_mul,pow_mul']; rfl

theorem divisionPoint_twoPower [W.IsElliptic] (a : ℕ) : DivisionPointInput W (2^a) :=
  fun P => geometricMultiplication_twoPower W a (rationalPointMap W P)

end SelmerRank
