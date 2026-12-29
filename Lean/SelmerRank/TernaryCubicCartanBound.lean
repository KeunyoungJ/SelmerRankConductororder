import SelmerRank.TernaryCubicLocalIntegral

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem residueThreshold_sum {ι : Type} (S : Finset ι) (f : ι→ℕ) :
    residueThreshold (∑ i∈S,f i)=∏ i∈S,residueThreshold (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [residueThreshold]
  | @insert a S ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,← residueThreshold_mul,ih]

theorem cubicCartan_det_valuation (k : Fin 3→ℕ) :
    localValuation v (localCartanDiagonal v k).det=residueThreshold (∑ j,k j) := by
  rw [localCartanDiagonal,Matrix.det_diagonal,map_prod,residueThreshold_sum]
  exact Finset.prod_congr rfl fun j _=>localUniformizerPow_value v (k j)

theorem cubicCartan_monomial_valuation (k : Fin 3→ℕ) (i : Fin 10) :
    localValuation v (∏ j∈(cubicCoefficientMonomial i).support,
      localUniformizerPow v (k j)^(cubicCoefficientMonomial i j))=
      residueThreshold (∑ j,k j*cubicCoefficientExponents i j) := by
  rw [map_prod,residueThreshold_sum]
  calc
    _ = ∏ j∈(cubicCoefficientMonomial i).support,residueThreshold (k j*cubicCoefficientMonomial i j) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [map_pow,localUniformizerPow_value,residueThreshold_pow,Nat.mul_comm]
    _ = _ := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj,residueThreshold]

theorem cubicCartan_coordinate_valuation (f : TernaryCubic (LocalField v)) (k : Fin 3→ℕ) (i : Fin 10) :
    localValuation v ((f.transform (localCartanDiagonal v k)).coordinates i)*
        residueThreshold (∑ j,k j)=
      localValuation v (f.coordinates i)*residueThreshold
        (∑ j,k j*cubicCoefficientExponents i j) := by
  let d := fun j=>localUniformizerPow v (k j)
  let M := ∏ j∈(cubicCoefficientMonomial i).support,d j^(cubicCoefficientMonomial i j)
  have h : (f.transform (localCartanDiagonal v k)).coordinates i=
      (localCartanDiagonal v k).det⁻¹*(M*f.coordinates i) := by
    change (C (localCartanDiagonal v k).det⁻¹*
      matrixSubstitution (Matrix.diagonal d) f.val).coeff (cubicCoefficientMonomial i)=_
    rw [MvPolynomial.coeff_C_mul,matrixSubstitution_diagonal_coeff]
    rfl
  rw [h,map_mul,map_inv₀,map_mul,cubicCartan_det_valuation,cubicCartan_monomial_valuation]
  let A := residueThreshold (∑ j,k j)
  let B := residueThreshold (∑ j,k j*cubicCoefficientExponents i j)
  let c := localValuation v (f.coordinates i)
  change A⁻¹*(B*c)*A=c*B
  calc
    _ = (A⁻¹*A)*(c*B) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ (show A≠0 from WithZero.exp_ne_zero),one_mul]

theorem cubicCartan_coordinate_deep (f : TernaryCubic (LocalField v)) (k : Fin 3→ℕ)
    (hg : (f.transform (localCartanDiagonal v k)).IsLocalIntegral v)
    (i : Fin 10) (t : ℕ) (ht : (∑ j,k j*cubicCoefficientExponents i j)+t≤∑ j,k j) :
    localValuation v (f.coordinates i)≤residueThreshold t := by
  have h := cubicCartan_coordinate_valuation v f k i
  have hh := mul_le_mul' (hg i) (le_rfl : residueThreshold (∑ j,k j)≤residueThreshold (∑ j,k j))
  rw [one_mul,h] at hh
  refine (mul_le_mul_iff_left₀ (zero_lt_iff.mpr (WithZero.exp_ne_zero :
    residueThreshold (∑ j,k j*cubicCoefficientExponents i j)≠0))).mp ?_
  change localValuation v (f.coordinates i)*residueThreshold (∑ j,k j*cubicCoefficientExponents i j)≤
    residueThreshold t*residueThreshold (∑ j,k j*cubicCoefficientExponents i j)
  rw [residueThreshold_mul,Nat.add_comm t]
  exact hh.trans (residueThreshold_antitone ht)

/-- Any central-normalized diagonal change that keeps the cubic
integral has largest Cartan exponent at most three times its full
discriminant order. Both degenerate patterns are verified modulo the
relevant prime power by the actual discriminant determinant. -/
theorem cubicCartan_denominator_bound (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hdisc : f.discriminant v≠0) (k : Fin 3→ℕ) (hm : Monotone k) (h0 : k 0=0)
    (hg : (f.transform (localCartanDiagonal v k)).IsLocalIntegral v) :
    let ν := localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))
    k 1≤ν ∧ k 2≤3*ν := by
  let a := f.localIntegralCoeffs v hf
  let ν := localNatOrder v (ternaryCubicDiscriminant a)
  have hd : ternaryCubicDiscriminant a≠0 := by
    intro hz
    apply hdisc
    rw [← f.localIntegralDiscriminant_map v hf,hz,ZeroMemClass.coe_zero]
  have hdeep (i : Fin 10) (t : ℕ)
      (ht : (∑ j,k j*cubicCoefficientExponents i j)+t≤∑ j,k j) :
      a i∈localResidueIdeal v t := by
    change localValuation v (f.coordinates i)≤residueThreshold t
    exact cubicCartan_coordinate_deep v f k hg i t ht
  have hν (t : ℕ) (h : ternaryCubicDiscriminant a∈localResidueIdeal v t) : t≤ν :=
    (localResidueIdeal_iff v t _).mp h |>.resolve_left hd
  have h12 : k 1≤k 2 := hm (by decide)
  have h1 : k 1≤ν := by
    apply hν (k 1)
    apply ternaryCubicDiscriminant_mem_first
    · apply hdeep 0
      simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]
    · apply hdeep 1
      simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]
      omega
    · apply hdeep 2
      simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]
      omega
  have h2 : k 2≤3*ν := by
    by_contra! hh
    have h := hν (ν+1) (ternaryCubicDiscriminant_mem_line a (localResidueIdeal v (ν+1))
      (hdeep 0 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]; omega))
      (hdeep 1 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]; omega))
      (hdeep 3 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]; omega))
      (hdeep 6 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0]; omega)))
    omega
  exact ⟨h1,h2⟩

end SelmerRank
