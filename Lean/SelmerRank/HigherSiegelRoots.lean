import SelmerRank.HigherSiegelArch
import SelmerRank.QuadricWeilBeta
import SelmerRank.PfaffianWeilBeta

/-! The diagonal exponents in the two matrix groups and the ordering of
unipotent coordinates. At level five the congruence matrix comes first. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
noncomputable section
open Matrix NumberField MeasureTheory
open scoped Classical NumberField BigOperators Pointwise ENNReal
namespace SelmerRank.HigherSiegel
open HigherUnipotent

def rootsFour : RootChart 2 4 (Fin 7) where
  first := fun _ _ => 0
  second := fun i j => ⟨(i.val * (i.val-1) / 2 + j.val + 1) % 7,by omega⟩
  orderedFirst := by decide
  orderedSecond := by decide
  cover := by decide

def rootsFive : RootChart 5 5 (Fin 20) where
  first := fun i j => ⟨(i.val * (i.val-1) / 2 + j.val) % 20,by omega⟩
  second := fun i j => ⟨(i.val * (i.val-1) / 2 + j.val + 10) % 20,by omega⟩
  orderedFirst := by decide
  orderedSecond := by decide
  cover := by decide

def rowFour (u : Fin 4 → ℕ) : Fin 7 → ℕ :=
  ![u 0,u 1,u 1+u 2,u 2,u 1+u 2+u 3,u 2+u 3,u 3]

def rowFive (u : Fin 8 → ℕ) : Fin 20 → ℕ :=
  ![u 4,u 4+u 5,u 5,u 4+u 5+u 6,u 5+u 6,u 6,
    u 4+u 5+u 6+u 7,u 5+u 6+u 7,u 6+u 7,u 7,
    u 0,u 0+u 1,u 1,u 0+u 1+u 2,u 1+u 2,u 2,
    u 0+u 1+u 2+u 3,u 1+u 2+u 3,u 2+u 3,u 3]

def firstFour (u : Fin 4 → ℕ) : Fin 1 → ℕ := fun _ => u 0
def secondFour (u : Fin 4 → ℕ) : Fin 3 → ℕ := fun i => u i.succ
def firstFive (u : Fin 8 → ℕ) : Fin 4 → ℕ := fun i => u (Fin.natAdd 4 i)
def secondFive (u : Fin 8 → ℕ) : Fin 4 → ℕ := fun i => u (Fin.castAdd 4 i)

theorem firstFour_root (u : Fin 4 → ℕ) (i j : Fin 2) (h : j < i) :
    4 * rowFour u (rootsFour.first i j) =
      4 * (exponent (firstFour u) i - exponent (firstFour u) j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
  simp [exponent,firstFour,rootsFour,rowFour]

theorem secondFour_root (u : Fin 4 → ℕ) (i j : Fin 4) (h : j < i) :
    4 * rowFour u (rootsFour.second i j) =
      4 * (exponent (secondFour u) i - exponent (secondFour u) j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
  all_goals simp [exponent,secondFour,rootsFour,rowFour,Fin.sum_univ_succ]
  all_goals omega

theorem firstFive_root (u : Fin 8 → ℕ) (i j : Fin 5) (h : j < i) :
    5 * rowFive u (rootsFive.first i j) =
      5 * (exponent (firstFive u) i - exponent (firstFive u) j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
  all_goals simp [exponent,firstFive,rootsFive,rowFive,Fin.sum_univ_succ]
  all_goals omega

theorem secondFive_root (u : Fin 8 → ℕ) (i j : Fin 5) (h : j < i) :
    5 * rowFive u (rootsFive.second i j) =
      5 * (exponent (secondFive u) i - exponent (secondFive u) j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
  all_goals simp [exponent,secondFive,rootsFive,rowFive,Fin.sum_univ_succ]
  all_goals omega

theorem sumFour (u : Fin 4 → ℕ) :
    (∑ j, 4 * rowFour u j) = ∑ j ∈ Finset.range cuspData4.roots.length,
      ∑ i : Fin 4, ((cuspData4.roots.getD j []).getD i.val 0).toNat * u i := by
  simp [rowFour,Fin.sum_univ_succ,cuspData4,Finset.sum_range_succ]
  ring

theorem sumFive (u : Fin 8 → ℕ) :
    (∑ j, 5 * rowFive u j) = ∑ j ∈ Finset.range cuspData5.roots.length,
      ∑ i : Fin 8, ((cuspData5.roots.getD j []).getD i.val 0).toNat * u i := by
  simp [rowFive,Fin.sum_univ_succ,cuspData5,Finset.sum_range_succ]
  ring

variable {K : Type} [Field K] [NumberField K]

def fourProj : Projection K (fun v => QuadricWeilGroup.GroupFour v.Completion) 2 4 1 where
  proj _ := QuadricWeilGroup.project
  cproj _ := QuotientGroup.continuous_mk
  entry _ := QuadricWeilTopology.coeff
  centry _ := QuadricWeilTopology.coeff_continuous
  recover _ _ _ _ := rfl

def fiveProj : Projection K (fun v => PfaffianWeilGroup.GroupFive v.Completion) 5 5 2 where
  proj _ := PfaffianWeilGroup.project
  cproj _ := QuotientGroup.continuous_mk
  entry _ g i := PfaffianWeilDiscrete.coeff g (Sum.elim Sum.inr Sum.inl i)
  centry _ i := PfaffianWeilDiscrete.coeff_continuous _
  recover _ h hx hy := by
    funext i
    rcases i with ⟨i,j⟩|⟨i,j⟩
    · change h.val.2.val 0 0 * h.val.1.val 0 0 * h.val.1.val i j =
        h.val.1.val i j * h.val.2.val 0 0 * h.val.2.val 0 0
      rw [hx,hy,one_mul,one_mul,mul_one,mul_one]
    · change h.val.2.val i j * h.val.1.val 0 0 * h.val.1.val 0 0 =
        h.val.1.val 0 0 * h.val.2.val 0 0 * h.val.2.val i j
      rw [hx,hy,one_mul,one_mul,mul_one,mul_one]

def splitFour (u : Fin 4 → ℕ) : QuadricWeilBeta.Arch K :=
  split 4 (by decide) (by decide) fourProj (firstFour u) (secondFour u)

def splitFive (u : Fin 8 → ℕ) : PfaffianWeilBeta.Arch K :=
  split 5 (by decide) (by decide) fiveProj (firstFive u) (secondFive u)

end SelmerRank.HigherSiegel
