import SelmerRank.QuadricDiscriminantCoordinates
import SelmerRank.LocalVectorLines
import SelmerRank.LocalPolynomialSmooth
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical NumberField

namespace SelmerRank

def quadricDiscriminantPolynomial (R : Type) [CommRing R] : MvPolynomial (Fin 20) R :=
  quadricDiscriminant MvPolynomial.X

theorem quadricDiscriminantPolynomial_eval {R : Type} [CommRing R] (x : Fin 20 → R) :
    MvPolynomial.eval x (quadricDiscriminantPolynomial R)=quadricDiscriminant x := by
  rw [quadricDiscriminantPolynomial,quadricDiscriminant_map]
  congr 1
  funext i
  simp

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quadricDeepRegion (j : ℕ) : Set (Fin 20 → LocalIntegers v) :=
  {x | quadricDiscriminant x ∈ localResidueIdeal v j}

theorem quadricDeepRegion_measurable (j : ℕ) : MeasurableSet (quadricDeepRegion v j) := by
  have h : Continuous (fun x : Fin 20 → LocalIntegers v => quadricDiscriminant x) := by
    simp_rw [← quadricDiscriminantPolynomial_eval]
    exact MvPolynomial.continuous_eval _
  exact (localResidueIdeal_open v j).measurableSet.preimage h.measurable

theorem quadricDiscriminantLine_valuation (x : Fin 20 → LocalField v) :
    localValuation v (quadricDiscriminantLine x).leadingCoeff =
      residueThreshold (localNatOrder v 65229815808) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  rw [(quadricDiscriminantLine_degree_leading x).2]
  exact_mod_cast localNatOrder_val v (65229815808:LocalIntegers v)
    (localNatCast_ne_zero v (by decide : (65229815808:ℕ) ≠ 0))

/-- A uniform deep bound for the discriminant of the actual pair of
quaternary quadrics, including the shift at places over two and three. -/
theorem quadricDeepRegion_mass (j k : ℕ) (hk : 0 < k)
    (hj : localNatOrder v 65229815808+1+24*(k-1) ≤ j) :
    (localVectorHaar v 20).real (quadricDeepRegion v j) ≤ 24/primeNorm v^k := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let a : Fin 19 → LocalIntegers v := fun i => quadricDiscriminantDirection _ i.succ
  apply localVectorHaar_line_bound v 19 a (quadricDeepRegion v j)
    (quadricDeepRegion_measurable v j) _ (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let x : Fin 20 → LocalField v := Fin.cons 0 (fun i => (y i : LocalField v))
  let P := quadricDiscriminantLine x
  have he : {t : LocalIntegers v | Fin.cons (α:=fun _ => LocalIntegers v) t
      (fun i => t*a i+y i) ∈ quadricDeepRegion v j} =
      {t : LocalIntegers v | localValuation v (P.eval t) ≤ residueThreshold j} := by
    ext t
    change quadricDiscriminant _ ∈ localResidueIdeal v j ↔ _
    rw [mem_localResidueIdeal]
    change localValuation v ((LocalIntegers v).subtype (quadricDiscriminant _)) ≤ _ ↔ _
    rw [quadricDiscriminant_map]
    change _ ↔ localValuation v ((quadricDiscriminantLine x).eval t) ≤ _
    rw [quadricDiscriminantLine_eval]
    have hco : (fun i => (LocalIntegers v).subtype (Fin.cons (α:=fun _=>LocalIntegers v) t (fun i => t*a i+y i) i)) =
        (fun i => quadricDiscriminantDirection (LocalField v) i*(t:LocalField v)+x i) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [x,quadricDiscriminantDirection]
      | succ i =>
        change ((LocalIntegers v).subtype (t*a i+y i)) =
          quadricDiscriminantDirection (LocalField v) i.succ*(t:LocalField v)+(y i:LocalField v)
        rw [map_add,map_mul]
        congr 1
        rw [mul_comm]
        congr 1
        fin_cases i <;> simp [a,quadricDiscriminantDirection] <;> norm_cast
    rw [hco]
  rw [he]
  exact polynomial_rootBalls_mass v P 24 j (localNatOrder v 65229815808) k hk
    (quadricDiscriminantLine_degree_leading x).1 (quadricDiscriminantLine_valuation v x) hj

theorem quadricDiscriminantLine_tame_order (hv : (6:𝓞 K) ∉ v.asIdeal) :
    localNatOrder v 65229815808 = 0 := by
  have h₂ := tameResidue_two_ne_zero v hv
  have h₃ := tameResidue_three_ne_zero v hv
  have hd : (65229815808:LocalResidue v) ≠ 0 := by
    rw [show (65229815808:LocalResidue v)=2^28*3^5 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  by_contra h
  have hm : (65229815808:LocalIntegers v) ∈ localResidueIdeal v 1 :=
    (localResidueIdeal_iff v 1 _).mpr (Or.inr (Nat.one_le_iff_ne_zero.mpr h))
  rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff] at hm
  exact hd (by exact_mod_cast hm)

theorem quadricDeepRegion_tame_mass (hv : (6:𝓞 K) ∉ v.asIdeal)
    (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 20).real (quadricDeepRegion v j) ≤
      24/primeNorm v^((j+23)/24) := by
  apply quadricDeepRegion_mass v j ((j+23)/24) (by omega)
  rw [quadricDiscriminantLine_tame_order v hv]
  omega

end SelmerRank
