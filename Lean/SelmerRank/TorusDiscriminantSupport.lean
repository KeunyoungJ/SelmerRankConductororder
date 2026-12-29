import SelmerRank.IntegerWeightMatrix
import SelmerRank.PolynomialSupportEvaluation
import Mathlib.Algebra.CharZero.Infinite

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def torusWeightValue (w : ι→κ→ℤ) (l : κ→ℤ) (i : ι) : ℤ :=
  ∑ j,w i j*l j

/-- The finite-stabilizer consequence used in the denominator argument.
The polynomial and weights refer to the actual representation. -/
def TorusDiscriminantStability (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ) : Prop :=
  ∀ x : ι→ℚ,MvPolynomial.eval x (P.map (Int.castRingHom ℚ))≠0 →
    ∀ l : κ→ℤ,(∀ i,x i≠0→torusWeightValue w l i=0)→l=0

def TorusWeightZero (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ) : Prop :=
  ∀ m∈P.support,∀ l : κ→ℤ,∑ i∈m.support,(m i:ℤ)*torusWeightValue w l i=0

def monomialWeightMatrix (m : ι→₀ℕ) (w : ι→κ→ℤ) : Matrix (↥m.support) κ ℤ :=
  fun i j=>w i.val j

theorem monomialWeightMatrix_kernel (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hStable : TorusDiscriminantStability P w) (m : ι→₀ℕ) (hm : m∈P.support)
    (l : κ→ℤ) (h : monomialWeightMatrix m w*ᵥl=0) : l=0 := by
  let Q := P.map (Int.castRingHom ℚ)
  have hm' : m∈Q.support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
    exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨x,hx,hQ⟩ := mvPolynomial_exists_supported_eval Q m hm'
  apply hStable x hQ l
  intro i hi
  have hmem : i∈m.support := by by_contra hn; exact hi (hx i hn)
  have he := congrFun h ⟨i,hmem⟩
  exact he

theorem monomialWeightMatrix_exists_leftInverse (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hStable : TorusDiscriminantStability P w) (m : ι→₀ℕ) (hm : m∈P.support) :
    ∃ B : Matrix κ (↥m.support) ℚ,B*(monomialWeightMatrix m w).map (Int.castRingHom ℚ)=1 :=
  integerMatrix_exists_rat_leftInverse _ (monomialWeightMatrix_kernel P w hStable m hm)

omit [Fintype ι] in
/-- A zero-weight monomial cannot have a large positive weight when
every weight in its support is bounded below. -/
theorem monomialWeight_abs_bound (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hzero : TorusWeightZero P w) (m : ι→₀ℕ) (hm : m∈P.support)
    (l : κ→ℤ) (ν : ℕ) (hν : ∀ i∈m.support,-(ν:ℤ)≤torusWeightValue w l i) :
    ∀ i∈m.support,|torusWeightValue w l i|≤(P.totalDegree+1:ℤ)*ν := by
  let u := torusWeightValue w l
  have hs : ∑ i∈m.support,(m i:ℤ)*u i=0 := hzero m hm l
  have hsum : ∑ i∈m.support,(m i:ℤ)*(u i+ν)=(m.degree:ℤ)*ν := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,hs,zero_add,← Finset.sum_mul]
    congr 1
    exact_mod_cast rfl
  have hd : m.degree≤P.totalDegree := MvPolynomial.le_totalDegree hm
  intro i hi
  have hi₁ : (1:ℤ)≤m i := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hu : 0≤u i+ν := by linarith [hν i hi]
  have hle : (m i:ℤ)*(u i+ν)≤(m.degree:ℤ)*ν := by
    rw [← hsum]
    exact Finset.single_le_sum (f:=fun j=>(m j:ℤ)*(u j+ν))
      (fun j hj=>mul_nonneg (Nat.cast_nonneg _) (by have hh := hν j hj; change -(ν:ℤ)≤u j at hh; omega)) hi
  have hle' : u i+ν≤(m i:ℤ)*(u i+ν) := by nlinarith
  have hde : (m.degree:ℤ)≤P.totalDegree := by exact_mod_cast hd
  change |u i|≤((P.totalDegree:ℤ)+1)*ν
  rw [abs_le]
  constructor
  · nlinarith [hν i hi,Nat.cast_nonneg (α:=ℤ) P.totalDegree,Nat.cast_nonneg (α:=ℤ) ν]
  · nlinarith [mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg ν),Nat.cast_nonneg (α:=ℤ) ν]

end SelmerRank
