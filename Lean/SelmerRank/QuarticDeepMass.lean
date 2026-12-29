import SelmerRank.QuarticDiscriminantLine
import SelmerRank.LocalVectorLines
import SelmerRank.LocalPolynomialSmooth

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticDeepRegion (j : ℕ) : Set (Fin 5 → LocalIntegers v) :=
  {x | (BinaryQuartic.ofCoeffs x).discInvariant ∈ localResidueIdeal v j}

theorem quarticDeepRegion_measurable (j : ℕ) : MeasurableSet (quarticDeepRegion v j) := by
  have h : Continuous (fun x : Fin 5 → LocalIntegers v => (BinaryQuartic.ofCoeffs x).discInvariant) := by
    unfold BinaryQuartic.ofCoeffs BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
    dsimp
    fun_prop
  exact (localResidueIdeal_open v j).measurableSet.preimage h.measurable

theorem quarticDiscLine_valuation (b c d r : LocalIntegers v) :
    localValuation v (quarticDiscLine (b:LocalField v) c d r).leadingCoeff =
      residueThreshold (localNatOrder v 6912) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  rw [(quarticDiscLine_degree_leading (b:LocalField v) (c:LocalField v) (d:LocalField v) (r:LocalField v)).2]
  exact_mod_cast localNatOrder_val v (6912:LocalIntegers v)
    (localNatCast_ne_zero v (by decide : (6912:ℕ) ≠ 0))

/-- Uniform deep-valuation bound for the actual binary-quartic discriminant.
The shift by the valuation of 6912 accounts for all places above 2 and 3. -/
theorem quarticDeepRegion_mass (j k : ℕ) (hk : 0 < k)
    (hj : localNatOrder v 6912+1+6*(k-1) ≤ j) :
    (localVectorHaar v 5).real (quarticDeepRegion v j) ≤ 6/primeNorm v^k := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let a : Fin 4 → LocalIntegers v := ![0,0,0,1]
  apply localVectorHaar_line_bound v 4 a (quarticDeepRegion v j)
    (quarticDeepRegion_measurable v j) _ (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let P := quarticDiscLine (y 0 : LocalField v) (y 1) (y 2) (y 3)
  have he : {t : LocalIntegers v | Fin.cons (α:=fun _ => LocalIntegers v) t
      (fun i => t*a i+y i) ∈ quarticDeepRegion v j} =
      {t : LocalIntegers v | localValuation v (P.eval t) ≤ residueThreshold j} := by
    ext t
    change (BinaryQuartic.ofCoeffs _).discInvariant ∈ localResidueIdeal v j ↔ _
    rw [mem_localResidueIdeal]
    have h : (BinaryQuartic.ofCoeffs (Fin.cons (α:=fun _ => LocalIntegers v) t
        (fun i => t*a i+y i))) = ⟨t,y 0,y 1,y 2,t+y 3⟩ := by
      apply BinaryQuartic.eq_of_coeff_eq
      · rfl
      · change t*a 0+y 0=y 0; simp [a]
      · change t*a 1+y 1=y 1; simp [a]
      · change t*a 2+y 2=y 2; simp [a]
      · change t*a 3+y 3=t+y 3; simp [a]
    rw [h]
    change localValuation v ((LocalIntegers v).subtype
      (BinaryQuartic.mk t (y 0) (y 1) (y 2) (t+y 3)).discInvariant) ≤ residueThreshold j ↔ _
    rw [← BinaryQuartic.map_discInvariant]
    change localValuation v (BinaryQuartic.mk (t:LocalField v) (y 0) (y 1) (y 2)
      ((t:LocalField v)+y 3)).discInvariant ≤ residueThreshold j ↔ _
    rw [← quarticDiscLine_eval]
    rfl
  rw [he]
  exact polynomial_rootBalls_mass v P 6 j (localNatOrder v 6912) k hk
    (quarticDiscLine_degree_leading (y 0 : LocalField v) (y 1) (y 2) (y 3)).1 (quarticDiscLine_valuation v _ _ _ _) hj

theorem quarticDiscLine_tame_order (hv : (6:𝓞 K) ∉ v.asIdeal) :
    localNatOrder v 6912 = 0 := by
  have h₂ := tameResidue_two_ne_zero v hv
  have h₃ := tameResidue_three_ne_zero v hv
  have h6912 : (6912:LocalResidue v) ≠ 0 := by
    rw [show (6912:LocalResidue v)=2^8*3^3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  by_contra h
  have hm : (6912:LocalIntegers v) ∈ localResidueIdeal v 1 :=
    (localResidueIdeal_iff v 1 _).mpr (Or.inr (Nat.one_le_iff_ne_zero.mpr h))
  rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff] at hm
  exact h6912 (by exact_mod_cast hm)

theorem quarticDeepRegion_tame_mass (hv : (6:𝓞 K) ∉ v.asIdeal)
    (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 5).real (quarticDeepRegion v j) ≤
      6/primeNorm v^((j+5)/6) := by
  apply quarticDeepRegion_mass v j ((j+5)/6) (by omega)
  rw [quarticDiscLine_tame_order v hv]
  omega

end SelmerRank
