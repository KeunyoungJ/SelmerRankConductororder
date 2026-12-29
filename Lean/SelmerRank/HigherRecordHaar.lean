import SelmerRank.HigherRecordMajorant
import SelmerRank.DiscriminantSmallIdealSieve

/-! Enlarge the first omitted band to depth cylinders and estimate
its total Haar mass by the weighted record series. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

def bandCost (Y : ℝ) (x : AdelicVectors K (n+1)) :=
  ∑ I ∈ idealNormInterval (K:=K) Y (Y^2),
    (D.recordEvent S I).indicator (fun _ => (3:ℝ)^(idealPrimeSupport I \ S).card) x

def upper (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) :=
  D.truncatedWeight S Y f x + bandCost D S Y x

theorem band_nonneg (Y : ℝ) (x : AdelicVectors K (n+1)) : 0 ≤ bandCost D S Y x :=
  Finset.sum_nonneg fun I _ => Set.indicator_nonneg (fun _ _ => by positivity) _

theorem correction_le (Y : ℝ) (x : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite) :
    correction D S x Y ≤ bandCost D S Y x := by
  let B := band (D.activePrimes S x) (size D S x) Y
  let N := D.selectedIdeal S x
  let g := fun I : NonzeroIntegralIdeal K =>
    (D.recordEvent S I).indicator (fun _ => (3:ℝ)^(idealPrimeSupport I \ S).card) x
  have hsub (T) (ht : T ∈ B) := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hi : Set.InjOn N (B:Set (Finset (FinitePrime K))) := by
    intro T hT U hU he
    dsimp only [N] at he
    rw [←D.selectedSupport_diff S x hnz hfin T (hsub _ hT),
      ←D.selectedSupport_diff S x hnz hfin U (hsub _ hU),he]
  have hB : B.image N ⊆ idealNormInterval Y (Y^2) := by
    intro I hI
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hI
    exact (mem_idealNormInterval _ _ _).mpr (Finset.mem_filter.mp hT).2
  refine le_trans (b:=∑ I ∈ B.image N, g I) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) _))
  rw [Finset.sum_image hi]
  refine Finset.sum_le_sum fun T hT => ?_
  dsimp only [g,N]
  rw [Set.indicator_of_mem (D.selectedIdeal_event S x hnz hfin T (hsub _ hT)),
    D.selectedSupport_diff S x hnz hfin T (hsub _ hT)]

theorem upper_nonneg (Y : ℝ) (hY : 0 < Y)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (hf : ∀ T, 0 ≤ f x T ∧ f x T ≤ 1)
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite) :
    0 ≤ upper D S Y f x :=
  (majorant_nonneg D S x Y hY f hf).trans (add_le_add le_rfl (correction_le D S Y x hnz hfin))

theorem upper_small (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (h : size D S x (D.activePrimes S x) ≤ Y) :
    f x (D.activePrimes S x) ≤ upper D S Y f x := by
  have he := D.weightError_of_small S Y f x h
  rw [weightError,ENNReal.ofReal_eq_zero,abs_nonpos_iff,sub_eq_zero] at he
  exact he.trans_le (le_add_of_nonneg_right (band_nonneg D S Y x))

theorem support_bound (I : NonzeroIntegralIdeal K) :
    primeSetNorm (idealPrimeSupport I) ≤ (I.val.absNorm:ℝ) := by
  rw [idealNorm_prod]
  apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
  intro v hv
  exact le_self_pow₀ (primeNorm_one_le v) ((mem_idealPrimeSupport I v).mp hv)

theorem band_integral (hn : 0 < n) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y →
      (∫⁻ x, ENNReal.ofReal (bandCost D S Y x) ∂vectorLaw K (n+1)) ≤
        ENNReal.ofReal (C/Y^(1/(8*e):ℝ)) := by
  let a := (1:ℝ)/(16*e)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) a ha
  let M := ∑' I, D.weightedRecordMass S I
  have hM : 0 ≤ M := tsum_nonneg (D.weightedRecordMass_nonneg S)
  refine ⟨C*M,by positivity,fun Y hY => ?_⟩
  let b := (1:ℝ)/(8*e)
  have hy := Real.rpow_pos_of_pos hY b
  have hw : ∀ x : AdelicVectors K (n+1),
      ENNReal.ofReal (bandCost D S Y x) ≤
        ENNReal.ofReal (C*Y^b) * ∑' I, D.discarded S Y I x := by
    intro x
    rw [bandCost,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _),
      ←ENNReal.tsum_mul_left]
    apply le_trans _ (ENNReal.sum_le_tsum (s:=idealNormInterval Y (Y^2))
      (f:=fun I => ENNReal.ofReal (C*Y^b) * D.discarded S Y I x))
    refine Finset.sum_le_sum fun I hi => ?_
    obtain ⟨h₁,h₂⟩ := (mem_idealNormInterval _ _ _).mp hi
    rw [discarded,ite_eq_left h₁]
    by_cases hx : x ∈ D.recordEvent S I
    · have he' : D.recordCost S I x = (2:ℝ≥0∞)^(idealPrimeSupport I).card :=
        Set.indicator_of_mem hx (fun _ => (2:ℝ≥0∞)^(idealPrimeSupport I).card)
      rw [he',Set.indicator_of_mem hx]
      refine le_trans ?_ (le_mul_of_one_le_right zero_le (one_le_pow₀ (by norm_num)))
      apply ENNReal.ofReal_le_ofReal
      have hpow := Real.rpow_le_rpow (primeSetNorm_pos _).le ((support_bound I).trans h₂) ha.le
      rw [←Real.rpow_natCast_mul hY.le,show (2:ℕ)*a = b by dsimp [a,b]; ring] at hpow
      exact (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.sdiff_subset)).trans
        ((h _).trans (mul_le_mul_of_nonneg_left hpow hC.le))
    · rw [Set.indicator_of_notMem hx,ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono hw).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (D.integral_tail S hn he Y hY _ (Filter.Eventually.of_forall fun _ => le_rfl)) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  change C*Y^b * (M/Y^(1/(4*e):ℝ)) = C*M/Y^b
  rw [show (1:ℝ)/(4*e) = b+b by dsimp [b]; ring,Real.rpow_add hY]
  field_simp

theorem upper_integral (hn : 0 < n) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ, (∀ x J, |f x J| ≤ 1) →
      (∫⁻ x, ENNReal.ofReal |upper D S Y f x - f x (D.activePrimes S x)| ∂vectorLaw K (n+1)) ≤
        ENNReal.ofReal (C/Y^(1/(8*e):ℝ)) := by
  obtain ⟨B,hB,hb⟩ := band_integral D S hn he
  let M := ∑' I, D.weightedRecordMass S I
  have hM : 0 ≤ M := tsum_nonneg (D.weightedRecordMass_nonneg S)
  refine ⟨M+B,by positivity,fun Y hY f hf => ?_⟩
  have hy := zero_lt_one.trans_le hY
  have hm : Measurable (fun x => ENNReal.ofReal (bandCost D S Y x)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ fun I _ => measurable_const.indicator (D.recordEvent_measurable S I)
  have h (x : AdelicVectors K (n+1)) :
      ENNReal.ofReal |upper D S Y f x - f x (D.activePrimes S x)| ≤
        D.weightError S Y f x + ENNReal.ofReal (bandCost D S Y x) := by
    rw [upper,weightError,←ENNReal.ofReal_add (abs_nonneg _) (band_nonneg D S Y x)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_sub_right_comm,abs_sub_comm (f x (D.activePrimes S x))]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (band_nonneg D S Y x)])
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ hm]
  refine (add_le_add (D.signedIntegral_tail S hn he Y hy f hf) (hb Y hy)).trans ?_
  rw [add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact div_le_div_of_nonneg_left hM (Real.rpow_pos_of_pos hy _)
    (Real.rpow_le_rpow_of_exponent_le hY (by
      have he' : (0:ℝ) < e := by exact_mod_cast he
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith))

end SelmerRank.HigherRecord
