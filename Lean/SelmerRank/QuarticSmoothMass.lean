import SelmerRank.QuarticCoordinateSlice
import SelmerRank.LocalSmoothPolynomialMass
import SelmerRank.QuarticDeepMass

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Polynomial IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticSmoothCoordinateRegion (i : Fin 5) (j : ℕ) : Set (Fin 5 → LocalIntegers v) :=
  {x | (BinaryQuartic.ofCoeffs x).discInvariant ∈ localResidueIdeal v j ∧
    (BinaryQuartic.ofCoeffs x).gradientDisc i ∉ localResidueIdeal v 1}

def quarticSmoothRegion (j : ℕ) : Set (Fin 5 → LocalIntegers v) :=
  ⋃ i : Fin 5, quarticSmoothCoordinateRegion v i j

theorem quarticSmoothCoordinateRegion_measurable (i : Fin 5) (j : ℕ) :
    MeasurableSet (quarticSmoothCoordinateRegion v i j) := by
  have h : Continuous (fun x : Fin 5 → LocalIntegers v => (BinaryQuartic.ofCoeffs x).gradientDisc i) := by
    fin_cases i <;> norm_num [BinaryQuartic.ofCoeffs,BinaryQuartic.gradientDisc,
      BinaryQuartic.gradientI,BinaryQuartic.gradientJ,BinaryQuartic.I,BinaryQuartic.J] <;> fun_prop
  exact (quarticDeepRegion_measurable v j).inter
    ((localResidueIdeal_open v 1).isClosed_compl.measurableSet.preimage h.measurable)

theorem quarticSmoothCoordinateRegion_mass (i : Fin 5) (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 5).real (quarticSmoothCoordinateRegion v i j) ≤ 6/primeNorm v^j := by
  apply localVectorHaar_insertNth_bound v 4 i 0 (quarticSmoothCoordinateRegion v i j)
    (quarticSmoothCoordinateRegion_measurable v i j) _
    (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let x := i.insertNth (α:=fun _ => LocalIntegers v) 0 y
  let P := quarticPolynomialSlice i x
  have he (t : LocalIntegers v) : i.insertNth (α:=fun _ => LocalIntegers v) t y =
      Function.update x i t := by
    apply _root_.funext
    apply (i.forall_iff_succAbove (P:=fun k => i.insertNth (α:=fun _ => LocalIntegers v) t y k = Function.update x i t k)).mpr
    constructor
    · rw [Fin.insertNth_apply_same,Function.update_self]
    · intro k
      rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _)]
      change y k = i.insertNth (α:=fun _ => LocalIntegers v) 0 y (i.succAbove k)
      rw [Fin.insertNth_apply_succAbove]
  have hset : {t : LocalIntegers v | i.insertNth (α:=fun _ => LocalIntegers v) t
      (fun k => t*(0:Fin 4 → LocalIntegers v) k + y k) ∈ quarticSmoothCoordinateRegion v i j} =
      smoothPolynomialRegion v P j := by
    ext t
    have hh : (fun k => t*(0:Fin 4 → LocalIntegers v) k + y k)=y := by funext k; simp
    change i.insertNth (α:=fun _ => LocalIntegers v) t (fun k => t*(0:Fin 4 → LocalIntegers v) k+y k) ∈ quarticSmoothCoordinateRegion v i j ↔ _
    rw [hh,he]
    change (BinaryQuartic.ofCoeffs (Function.update x i t)).discInvariant ∈ localResidueIdeal v j ∧
      (BinaryQuartic.ofCoeffs (Function.update x i t)).gradientDisc i ∉ localResidueIdeal v 1 ↔ _
    rw [mem_localResidueIdeal,← quarticPolynomialSlice_eval,← quarticPolynomialSlice_derivative,
      localResidueIdeal_one,IsLocalRing.notMem_maximalIdeal,adicCompletionIntegers.isUnit_iff_valued_eq_one]
    rfl
  rw [hset]
  exact polynomial_smooth_total_mass v P j 6 hj (quarticPolynomialSlice_degree_le i x)

theorem quarticSmoothRegion_mass (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 5).real (quarticSmoothRegion v j) ≤ 30/primeNorm v^j := by
  unfold quarticSmoothRegion
  calc
    _ ≤ ∑ i : Fin 5, (localVectorHaar v 5).real (quarticSmoothCoordinateRegion v i j) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin 5, 6/primeNorm v^j := Finset.sum_le_sum fun i _ =>
      quarticSmoothCoordinateRegion_mass v i j hj
    _ = _ := by simp; ring

end SelmerRank
