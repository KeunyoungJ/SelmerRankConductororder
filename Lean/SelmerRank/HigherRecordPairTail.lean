import SelmerRank.HigherRawTransfer
import SelmerRank.RawRecordSaving

/-! Count the omitted exact-order indices on the same dyadic shell.
The conductor bound controls the number of indices over one raw pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K))
    (S : Finset (FinitePrime K)) (b : ℝ)

def omitted (X Z : ℝ) :=
  (selected hC m U c X Z).filter fun p =>
    orderProduct (recordFixedOrder (chosenContent c) S) * (2*Z)^(b/2) < rawRecordNorm S p

theorem omitted_count (hA : OpenAITheoremAForFixedExtension K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z : ℝ, 1 ≤ Z →
      ((omitted hC m U c S b X Z).card:ℝ) ≤ C*(2*Z)^(5/6-b/104) := by
  obtain ⟨C,hC₀,h⟩ := rawRecordNorm_powerSaving hA hC (chosenContent c) S hS (b/2) (by positivity)
  refine ⟨C,hC₀,fun X Z hZ => ?_⟩
  have he := h (2*Z) (by linarith)
  rw [show 5/6-b/2/52 = 5/6-b/104 by ring] at he
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
  have hm := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,hp⟩

/-- Convert a shell count to a bound for the omitted exact-order indices. -/
theorem omitted_index_of_count
    (hcount : ∃ D : ℝ, 0 ≤ D ∧ ∀ X Z : ℝ, 1 ≤ Z →
      ((omitted hC m U c S b X Z).card : ℝ) ≤ D*(2*Z)^(5/6-b/104))
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1) :
    UpperError (fun X Z => ∑ p ∈ omitted hC m U c S b X Z, classExactOrderCount m (pairClass p)) := by
  let W := actualConductorData hC
  let M := (496:ℝ)^Module.finrank ℚ K
  let ε := b/208
  have hε : 0 < ε := by positivity
  have hs := actualUniformSelmer_bounds_of_local_inertia W (fun _ => false) C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)
  obtain ⟨B,hB,hw⟩ := hs.2 ε hε
  obtain ⟨D,hD,hd⟩ := hcount
  let t := 5/6-ε
  refine ⟨t,D*(B*M^ε)*2^t,2,by dsimp [t,ε]; linarith,by dsimp [t]; linarith,
    by positivity,le_rfl,fun X Z _ hZ => ?_⟩
  have hZ' : 0 < Z := by linarith
  have hM : 0 < M := by unfold M; positivity
  have he (p : Pair K) (hp : p ∈ omitted hC m U c S b X Z) :
      classExactOrderCount m (pairClass p) ≤ B*M^ε*(2*Z)^ε := by
    have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hh := (exactRawSample_mem hC _ X _ p).mp (Finset.mem_sdiff.mp ht).1
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) m) := hs.1 m hm hm' _
    have he : classExactOrderCount m (pairClass p) ≤ selmerSize (W.family (fun _ => false)) m (pairClass p) :=
      Nat.cast_le.mpr (exactOrderCount_le _ _)
    refine he.trans ((hw m hm hm' _).trans ?_)
    rw [mul_assoc,←Real.mul_rpow hM.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      ((conductor_le_height hC _).trans (mul_le_mul_of_nonneg_left hh.2.2.2.2.1.le hM.le)) hε.le) hB
  calc
    _ ≤ ∑ _p ∈ omitted hC m U c S b X Z, B*M^ε*(2*Z)^ε := Finset.sum_le_sum he
    _ ≤ D*(2*Z)^(5/6-b/104)*(B*M^ε*(2*Z)^ε) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hd X Z (by linarith)) (by positivity)
    _ = _ := by
      rw [show 5/6-b/104 = t-ε by dsimp [t,ε]; ring,Real.rpow_sub (by positivity : 0 < 2*Z),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hZ'.le]
      field_simp

theorem omitted_index (hA : OpenAITheoremAForFixedExtension K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1) :
    UpperError (fun X Z => ∑ p ∈ omitted hC m U c S b X Z, classExactOrderCount m (pairClass p)) := by
  exact omitted_index_of_count hC m U c S b
    (omitted_count hC m U c S b hA hS hb) hred hI C hf hm hm' hb hb'

end SelmerRank.HigherSiegel
