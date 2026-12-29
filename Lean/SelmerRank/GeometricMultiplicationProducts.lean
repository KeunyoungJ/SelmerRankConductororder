import SelmerRank.ShortFiveSurjective
import SelmerRank.GeometricTwoPowerCard

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {G : Type} [AddCommGroup G]

def multiplicationKernelData (G : Type) [AddCommGroup G] (m : ℕ) : Prop :=
  (∀ Q : G, ∃ P, m•P=Q) ∧ Finite (killedSubgroup G m) ∧ Nat.card (killedSubgroup G m)=m^2

theorem multiplicationKernelData_one : multiplicationKernelData G 1 := by
  have : Subsingleton (killedSubgroup G 1) := ⟨fun x y=>Subtype.ext (by
    have hx : 1•x.val=0 := x.property
    have hy : 1•y.val=0 := y.property
    simpa using hx.trans hy.symm)⟩
  exact ⟨fun Q=>⟨Q,one_nsmul _⟩,inferInstance,by rw [Nat.card_unique,one_pow]⟩

def killedProductDown (m n : ℕ) : killedSubgroup G (m*n) →+ killedSubgroup G n :=
  ((nsmulAddMonoidHom (α:=G) m).comp (killedSubgroup G (m*n)).subtype).codRestrict _
    (fun x=>by
      change n•(m•x.val)=0
      rw [← mul_nsmul]
      exact x.property)

def killedProductKernelEquiv (m n : ℕ) :
    (killedProductDown (G:=G) m n).ker ≃ killedSubgroup G m where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,by
    change (m*n)•x.val=0
    rw [mul_nsmul,show m•x.val=0 from x.property,nsmul_zero]⟩,Subtype.ext x.property⟩
  left_inv x := rfl
  right_inv x := rfl

theorem multiplicationKernelData_mul {m n : ℕ}
    (hm : multiplicationKernelData G m) (hn : multiplicationKernelData G n) :
    multiplicationKernelData G (m*n) := by
  let f := killedProductDown (G:=G) m n
  let : Finite (killedSubgroup G m) := hm.2.1
  let : Finite (killedSubgroup G n) := hn.2.1
  have hker : Finite f.ker := Finite.of_equiv _ (killedProductKernelEquiv (G:=G) m n).symm
  have hfin : Finite (killedSubgroup G (m*n)) := (f.finite_iff_finite_ker_range).mpr ⟨hker,inferInstance⟩
  have hs : Function.Surjective f := by
    intro Q
    obtain ⟨P,hP⟩ := hm.1 Q.val
    refine ⟨⟨P,?_⟩,Subtype.ext hP⟩
    change (m*n)•P=0
    rw [mul_nsmul,hP]
    exact Q.property
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hs
  rw [Nat.card_congr (killedProductKernelEquiv (G:=G) m n),hm.2.2,hn.2.2,← mul_pow] at hcard
  refine ⟨?_,hfin,hcard.symm⟩
  intro Q
  obtain ⟨R,hR⟩ := hm.1 Q
  obtain ⟨P,hP⟩ := hn.1 R
  exact ⟨P,by rw [Nat.mul_comm,mul_nsmul,hP,hR]⟩

theorem multiplicationKernelData_pow {m : ℕ} (hm : multiplicationKernelData G m) (a : ℕ) :
    multiplicationKernelData G (m^a) := by
  induction a with
  | zero => rw [pow_zero]; exact multiplicationKernelData_one
  | succ a ih => rw [pow_succ]; exact multiplicationKernelData_mul ih hm

/-- The geometric multiplication data for the primes occurring in the
three candidates, proved on actual short Weierstrass point groups. -/
theorem shortGeometricMultiplication23five {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=5) :
    multiplicationKernelData W.toAffine.Point p := by
  rcases hp with rfl|rfl|rfl
  · have hc := twoTorsion_card W
    change Nat.card (killedSubgroup W.toAffine.Point 2)=4 at hc
    exact ⟨geometric_doubling_surjective W,Nat.finite_of_card_ne_zero (by rw [hc]; decide),hc⟩
  · have hc := shortThreeTorsion_card W
    change Nat.card (killedSubgroup W.toAffine.Point 3)=9 at hc
    exact ⟨shortTripling_surjective W,Nat.finite_of_card_ne_zero (by rw [hc]; decide),hc⟩
  · have hc := shortFiveTorsion_card W
    change Nat.card (killedSubgroup W.toAffine.Point 5)=25 at hc
    exact ⟨shortFiveMultiplication_surjective W,Nat.finite_of_card_ne_zero (by rw [hc]; decide),hc⟩

theorem shortGeometricMultiplication_products {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (a b c : ℕ) :
    multiplicationKernelData W.toAffine.Point (2^a*3^b*5^c) :=
  multiplicationKernelData_mul (multiplicationKernelData_mul
    (multiplicationKernelData_pow (shortGeometricMultiplication23five W 2 (by simp)) a)
    (multiplicationKernelData_pow (shortGeometricMultiplication23five W 3 (by simp)) b))
    (multiplicationKernelData_pow (shortGeometricMultiplication23five W 5 (by simp)) c)

end SelmerRank
