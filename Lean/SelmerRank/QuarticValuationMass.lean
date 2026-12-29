import SelmerRank.QuarticSmoothMass
import SelmerRank.RepresentationIdealSeries

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Away from 2 and 3 retain only the singular discriminant locus for
order one, and the full high discriminant locus for orders at least two.
All orders are retained at the finitely many exceptional primes. -/
def quarticBadRegion (v : FinitePrime K) (j : ℕ) : Set (Fin 5 → LocalIntegers v) :=
  if (6:𝓞 K) ∉ v.asIdeal ∧ j=1 then quarticSingularResidueRegion v else quarticDeepRegion v j

def quarticBadMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  (localVectorHaar v 5).real (quarticBadRegion v j)

theorem quarticBadRegion_subset_deep (v : FinitePrime K) (j : ℕ) :
    quarticBadRegion v j ⊆ quarticDeepRegion v j := by
  unfold quarticBadRegion
  split
  · rename_i h
    rw [h.2]
    exact fun x hx => ((quarticSingularResidueRegion_iff v x).mp hx).1
  · exact Subset.rfl

theorem quarticBadMass_nonneg (v : FinitePrime K) (j : ℕ) :
    0 ≤ quarticBadMass v j := measureReal_nonneg

theorem quarticDeepMass_global_bound (v : FinitePrime K) (j : ℕ) :
    (localVectorHaar v 5).real (quarticDeepRegion v j) ≤
      6*primeNorm v^((localNatOrder v 6912:ℝ)/6)*primeNorm v^(-(j:ℝ)/6) := by
  let t := localNatOrder v 6912
  have hq := primeNorm_pos v
  have he : 6*primeNorm v^((t:ℝ)/6)*primeNorm v^(-(j:ℝ)/6) =
      6*primeNorm v^(((t:ℝ)-j)/6) := by
    rw [mul_assoc,← Real.rpow_add hq]
    congr 2
    ring
  change _ ≤ 6*primeNorm v^((t:ℝ)/6)*primeNorm v^(-(j:ℝ)/6)
  rw [he]
  by_cases hj : j ≤ t
  · refine measureReal_le_one.trans ?_
    have h' : (j:ℝ) ≤ t := by exact_mod_cast hj
    have hh := Real.one_le_rpow (primeNorm_one_le v) (by linarith : 0 ≤ ((t:ℝ)-j)/6)
    linarith
  · let k := (j-t+5)/6
    have hk : 0 < k := by dsimp [k]; omega
    have hjk : t+1+6*(k-1) ≤ j := by dsimp [k]; omega
    have hjk' : j ≤ t+6*k := by dsimp [k]; omega
    have hjk'' : (j:ℝ) ≤ (t:ℝ)+6*(k:ℝ) := by exact_mod_cast hjk'
    calc
      _ ≤ 6/primeNorm v^k := quarticDeepRegion_mass v j k hk hjk
      _ = 6*primeNorm v^(-(k:ℝ)) := by rw [Real.rpow_neg hq.le,Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) (by linarith)) (by norm_num)

theorem quarticBadMass_weighted_summable (v : FinitePrime K) :
    Summable (representationWeightedMass 6 quarticBadMass v) := by
  apply representationWeightedMass_summable 6
    (6*primeNorm v^((localNatOrder v 6912:ℝ)/6)) (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg (primeNorm_pos v).le _))
    quarticBadMass v (quarticBadMass_nonneg v)
  intro j
  exact (measureReal_mono (quarticBadRegion_subset_deep v j) (measure_ne_top _ _)).trans
    (quarticDeepMass_global_bound v j)

theorem quarticDeepRegion_decompose (v : FinitePrime K) (j : ℕ) (hj : 0 < j) :
    quarticDeepRegion v j =
      (quarticDeepRegion v j ∩ quarticSingularResidueRegion v) ∪ quarticSmoothRegion v j := by
  ext x
  constructor
  · intro hx
    by_cases h : ∀ i : Fin 5, (BinaryQuartic.ofCoeffs x).gradientDisc i ∈ localResidueIdeal v 1
    · exact Or.inl ⟨hx,(quarticSingularResidueRegion_iff v x).mpr
        ⟨localResidueIdeal_mono v hj hx,h⟩⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  · rintro (⟨hx,_⟩|hx)
    · exact hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1

theorem quarticSingularDeepMass_weighted_bound (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    primeNorm v^((j:ℝ)/(4*6))*
      (localVectorHaar v 5).real (quarticDeepRegion v j ∩ quarticSingularResidueRegion v) ≤
      7*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*6):ℝ))^j := by
  apply weighted_singular_root_le (primeNorm_one_le v) (by norm_num) (by norm_num) j
  · refine (measureReal_mono (inter_subset_right : _ ⊆ quarticSingularResidueRegion v)
      (measure_ne_top _ _)).trans ((quarticSingularResidueRegion_mass v hv).trans_eq ?_)
    rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_ofNat]
    ring
  · have h := (measureReal_mono (inter_subset_left : quarticDeepRegion v j ∩ quarticSingularResidueRegion v ⊆ quarticDeepRegion v j)
      (measure_ne_top _ _)).trans (quarticDeepMass_global_bound v j)
    rw [quarticDiscLine_tame_order v hv] at h
    simp only [Nat.cast_zero,zero_div,Real.rpow_zero,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (primeNorm_pos v).le _))

theorem quarticSmoothMass_weighted_bound (v : FinitePrime K)
    (j : ℕ) (hj : 2 ≤ j) :
    primeNorm v^((j:ℝ)/(4*6))*(localVectorHaar v 5).real (quarticSmoothRegion v j) ≤
      30*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*6):ℝ))^j := by
  apply weighted_smooth_root_le (primeNorm_one_le v) (by norm_num) (by norm_num) j hj
  refine (quarticSmoothRegion_mass v j (by omega)).trans_eq ?_
  rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_natCast]
  ring

theorem quarticBadMass_tame_weighted_bound (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    representationWeightedMass 6 quarticBadMass v (j+1) ≤
      37*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*6):ℝ))^j := by
  have hq := primeNorm_pos v
  have hR : primeNorm v^(-1/(8*6):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (primeNorm_one_le v) (by norm_num)
  have hR₀ : 0 ≤ primeNorm v^(-1/(8*6):ℝ) := Real.rpow_nonneg hq.le _
  have hsing := quarticSingularDeepMass_weighted_bound v hv (j+1)
  have hdec : (primeNorm v^(-1/(8*6):ℝ))^(j+1) ≤ (primeNorm v^(-1/(8*6):ℝ))^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hR₀ _) hR
  unfold representationWeightedMass quarticBadMass quarticBadRegion
  by_cases hj : j=0
  · subst j
    simp only [zero_add,hv,pow_zero]
    have he : quarticDeepRegion v 1 ∩ quarticSingularResidueRegion v = quarticSingularResidueRegion v :=
      inter_eq_right.mpr fun x hx => ((quarticSingularResidueRegion_iff v x).mp hx).1
    simp only [zero_add,he,pow_one] at hsing
    refine hsing.trans ?_
    rw [mul_one,mul_assoc]
    have h := mul_le_of_le_one_right (by positivity : 0 ≤ 7*primeNorm v^(-5/4:ℝ)) hR
    calc
      _ ≤ 7*primeNorm v^(-5/4:ℝ) := by simpa [mul_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq.le _)
  · rw [ite_eq_right (by omega)]
    have hj' : 2 ≤ j+1 := by omega
    have hsmooth := quarticSmoothMass_weighted_bound v (j+1) hj'
    rw [quarticDeepRegion_decompose v (j+1) (by omega)]
    calc
      _ ≤ primeNorm v^(((j+1:ℕ):ℝ)/(4*6)) *
          ((localVectorHaar v 5).real (quarticDeepRegion v (j+1) ∩ quarticSingularResidueRegion v) +
            (localVectorHaar v 5).real (quarticSmoothRegion v (j+1))) :=
        mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)
      _ ≤ 37*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*6):ℝ))^(j+1) := by
        rw [mul_add]
        exact (add_le_add hsing hsmooth).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)

/-- The R3/R6 weighted sum for binary quartics, with the actual singular
and deep valuation Haar masses, including all places above 2 and 3. -/
theorem quarticBadIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K => (I.val.absNorm:ℝ)^(1/(4*6):ℝ) *
      representationIdealMass quarticBadMass I) := by
  apply representationIdealSeries_summable 6 quarticBadMass quarticBadMass_nonneg
    quarticBadMass_weighted_summable
  apply representationValuationTail_summable 6 37 (by norm_num) (by norm_num)
    quarticBadMass quarticBadMass_nonneg (wildPlaces K)
  intro v hv
  exact quarticBadMass_tame_weighted_bound v (by simpa using hv)

end SelmerRank
