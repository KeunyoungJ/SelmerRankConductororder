import SelmerRank.QuarticSmoothChartUniqueness

set_option autoImplicit false
noncomputable section
open Polynomial NumberField
open scoped Classical NumberField

namespace SelmerRank

variable {R : Type} [CommRing R]

theorem BinaryQuartic.affinePolynomial_degree_le [Nontrivial R] (f : BinaryQuartic R) :
    f.affinePolynomial.natDegree≤4 := by
  unfold BinaryQuartic.affinePolynomial
  have h₀ : (C f.a₀*X^4 : R[X]).natDegree≤4 := by
    exact natDegree_mul_le.trans_eq (by rw [natDegree_C,natDegree_X_pow,zero_add])
  have h₁ : (C f.a₁*X^3 : R[X]).natDegree≤4 :=
    natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; decide)
  have h₂ : (C f.a₂*X^2 : R[X]).natDegree≤4 :=
    natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; decide)
  have h₃ : (C f.a₃*X : R[X]).natDegree≤4 :=
    natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide)
  have h₄ : (C f.a₄).natDegree≤4 := by rw [natDegree_C]; decide
  exact natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
    (natDegree_add_le_of_le h₀ h₁) h₂) h₃) h₄

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticDerivativeResidue (f : BinaryQuartic (LocalIntegers v)) : (LocalResidue v)[X] :=
  f.affinePolynomial.derivative.map (IsLocalRing.residue (LocalIntegers v))

def quarticSmoothChartRoots (f : BinaryQuartic (LocalIntegers v)) : Finset (LocalResidue v) :=
  (quarticDerivativeResidue v f).roots.toFinset

theorem quarticSmoothChartRoots_card (f : BinaryQuartic (LocalIntegers v)) :
    (quarticSmoothChartRoots v f).card≤3 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans
    ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right f.affinePolynomial_degree_le 1))))

theorem smoothAffineChart_mem_roots (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalIntegers v)) (a : LocalIntegers v) (k : ℕ)
    (hs : SmoothAffineChart v f a k) :
    IsLocalRing.residue (LocalIntegers v) a∈quarticSmoothChartRoots v f := by
  let φ := IsLocalRing.residue (LocalIntegers v)
  let P := quarticDerivativeResidue v f
  have hu := (localResidue_nonzero_iff_valuation_one v _).mpr
    (smoothAffineChart_derivative_unit v hv f a k hs)
  have hP : P≠0 := by
    intro he
    apply hu
    have hd : P.derivative=0 := by rw [he,derivative_zero]
    change (f.affinePolynomial.derivative.map φ).derivative=0 at hd
    rw [derivative_map] at hd
    change φ (f.affinePolynomial.derivative.derivative.eval a)≠0 at hu
    rw [← eval_map_apply,hd,eval_zero]
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hP).mpr
  rw [IsRoot.def]
  change (f.affinePolynomial.derivative.map φ).eval (φ a)=0
  rw [eval_map_apply,IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one]
  exact (smoothAffineChart_derivative_small v hv f a k hs).trans (residueThreshold_antitone hs.1)

theorem localResidue_eq_close (a b : LocalIntegers v)
    (he : IsLocalRing.residue (LocalIntegers v) a=IsLocalRing.residue (LocalIntegers v) b) :
    localValuation v ((b:LocalField v)-a)≤residueThreshold 1 := by
  have h : IsLocalRing.residue (LocalIntegers v) (b-a)=0 := by rw [map_sub,he,sub_self]
  rw [IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one] at h
  exact h

end SelmerRank
