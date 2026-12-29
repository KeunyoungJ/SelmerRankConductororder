import SelmerRank.QuadricExceptionalPlaces
import SelmerRank.RepresentationIdealSeries

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Away from the fixed exceptional set retain only the singular discriminant locus for
order one, and the full high discriminant locus for orders at least two.
All orders are retained at the finitely many exceptional primes. -/
def quadricBadRegion (v : FinitePrime K) (j : ℕ) : Set (Fin 20 → LocalIntegers v) :=
  if v ∉ quadricExceptionalPlaces K ∧ j=1 then quadricSingularResidueRegion v else quadricDeepRegion v j

def quadricBadMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  (localVectorHaar v 20).real (quadricBadRegion v j)

theorem quadricBadRegion_subset_deep (v : FinitePrime K) (j : ℕ) :
    quadricBadRegion v j ⊆ quadricDeepRegion v j := by
  unfold quadricBadRegion
  split
  · rename_i h
    rw [h.2]
    exact fun x hx => ((quadricSingularResidueRegion_iff v x).mp hx).1
  · exact Subset.rfl

theorem quadricBadMass_nonneg (v : FinitePrime K) (j : ℕ) :
    0 ≤ quadricBadMass v j := measureReal_nonneg

theorem quadricDeepMass_global_bound (v : FinitePrime K) (j : ℕ) :
    (localVectorHaar v 20).real (quadricDeepRegion v j) ≤
      24*primeNorm v^((localNatOrder v 65229815808:ℝ)/24)*primeNorm v^(-(j:ℝ)/24) := by
  let t := localNatOrder v 65229815808
  have hq := primeNorm_pos v
  have he : 24*primeNorm v^((t:ℝ)/24)*primeNorm v^(-(j:ℝ)/24) =
      24*primeNorm v^(((t:ℝ)-j)/24) := by
    rw [mul_assoc,← Real.rpow_add hq]
    congr 2
    ring
  change _ ≤ 24*primeNorm v^((t:ℝ)/24)*primeNorm v^(-(j:ℝ)/24)
  rw [he]
  by_cases hj : j ≤ t
  · refine measureReal_le_one.trans ?_
    have h' : (j:ℝ) ≤ t := by exact_mod_cast hj
    have hh := Real.one_le_rpow (primeNorm_one_le v) (by linarith : 0 ≤ ((t:ℝ)-j)/24)
    linarith
  · let k := (j-t+23)/24
    have hk : 0 < k := by dsimp [k]; omega
    have hjk : t+1+24*(k-1) ≤ j := by dsimp [k]; omega
    have hjk' : j ≤ t+24*k := by dsimp [k]; omega
    have hjk'' : (j:ℝ) ≤ (t:ℝ)+24*(k:ℝ) := by exact_mod_cast hjk'
    calc
      _ ≤ 24/primeNorm v^k := quadricDeepRegion_mass v j k hk hjk
      _ = 24*primeNorm v^(-(k:ℝ)) := by rw [Real.rpow_neg hq.le,Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) (by linarith)) (by norm_num)

theorem quadricBadMass_weighted_summable (v : FinitePrime K) :
    Summable (representationWeightedMass 24 quadricBadMass v) := by
  apply representationWeightedMass_summable 24
    (24*primeNorm v^((localNatOrder v 65229815808:ℝ)/24)) (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg (primeNorm_pos v).le _))
    quadricBadMass v (quadricBadMass_nonneg v)
  intro j
  exact (measureReal_mono (quadricBadRegion_subset_deep v j) (measure_ne_top _ _)).trans
    (quadricDeepMass_global_bound v j)

theorem quadricDeepRegion_decompose (v : FinitePrime K) (j : ℕ) (hj : 0 < j) :
    quadricDeepRegion v j =
      (quadricDeepRegion v j ∩ quadricSingularResidueRegion v) ∪ quadricSmoothRegion v j := by
  ext x
  constructor
  · intro hx
    by_cases h : ∀ i : Fin 20, quadricGradient i x ∈ localResidueIdeal v 1
    · exact Or.inl ⟨hx,(quadricSingularResidueRegion_iff v x).mpr
        ⟨localResidueIdeal_mono v hj hx,h⟩⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  · rintro (⟨hx,_⟩|hx)
    · exact hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1

theorem quadricSingularDeepMass_weighted_bound (v : FinitePrime K)
    (hv : v ∉ quadricExceptionalPlaces K) (j : ℕ) :
    primeNorm v^((j:ℝ)/(4*24))*
      (localVectorHaar v 20).real (quadricDeepRegion v j ∩ quadricSingularResidueRegion v) ≤
      (24*(quadricResultantDegree+1):ℝ)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*24):ℝ))^j := by
  apply weighted_singular_root_le (primeNorm_one_le v) (by norm_num) (by positivity) j
  · refine (measureReal_mono (inter_subset_right : _ ⊆ quadricSingularResidueRegion v)
      (measure_ne_top _ _)).trans ((quadricSingularResidueRegion_mass v ((quadricExceptionalPlaces_iff v).mp hv).1
      ((quadricExceptionalPlaces_iff v).mp hv).2).trans ?_)
    rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_ofNat]
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · have h := (measureReal_mono (inter_subset_left : quadricDeepRegion v j ∩ quadricSingularResidueRegion v ⊆ quadricDeepRegion v j)
      (measure_ne_top _ _)).trans (quadricDeepMass_global_bound v j)
    rw [quadricDiscriminantLine_tame_order v ((quadricExceptionalPlaces_iff v).mp hv).1] at h
    simp only [Nat.cast_zero,zero_div,Real.rpow_zero,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) quadricResultantDegree]) (Real.rpow_nonneg (primeNorm_pos v).le _))

theorem quadricSmoothMass_weighted_bound (v : FinitePrime K)
    (j : ℕ) (hj : 2 ≤ j) :
    primeNorm v^((j:ℝ)/(4*24))*(localVectorHaar v 20).real (quadricSmoothRegion v j) ≤
      480*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*24):ℝ))^j := by
  apply weighted_smooth_root_le (primeNorm_one_le v) (by norm_num) (by norm_num) j hj
  refine (quadricSmoothRegion_mass v j (by omega)).trans_eq ?_
  rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_natCast]
  ring

theorem quadricBadMass_tame_weighted_bound (v : FinitePrime K)
    (hv : v ∉ quadricExceptionalPlaces K) (j : ℕ) :
    representationWeightedMass 24 quadricBadMass v (j+1) ≤
      (24*(quadricResultantDegree+1)+480:ℝ)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*24):ℝ))^j := by
  have hq := primeNorm_pos v
  have hR : primeNorm v^(-1/(8*24):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (primeNorm_one_le v) (by norm_num)
  have hR₀ : 0 ≤ primeNorm v^(-1/(8*24):ℝ) := Real.rpow_nonneg hq.le _
  have hsing := quadricSingularDeepMass_weighted_bound v hv (j+1)
  have hdec : (primeNorm v^(-1/(8*24):ℝ))^(j+1) ≤ (primeNorm v^(-1/(8*24):ℝ))^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hR₀ _) hR
  unfold representationWeightedMass quadricBadMass quadricBadRegion
  by_cases hj : j=0
  · subst j
    simp only [zero_add,hv,pow_zero]
    have he : quadricDeepRegion v 1 ∩ quadricSingularResidueRegion v = quadricSingularResidueRegion v :=
      inter_eq_right.mpr fun x hx => ((quadricSingularResidueRegion_iff v x).mp hx).1
    simp only [zero_add,he,pow_one] at hsing
    refine hsing.trans ?_
    rw [mul_one,mul_assoc]
    have h := mul_le_of_le_one_right (by positivity : 0 ≤ (24*(quadricResultantDegree+1):ℝ)*primeNorm v^(-5/4:ℝ)) hR
    calc
      _ ≤ (24*(quadricResultantDegree+1):ℝ)*primeNorm v^(-5/4:ℝ) := by simpa [mul_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hq.le _)
  · rw [ite_eq_right (by omega)]
    have hj' : 2 ≤ j+1 := by omega
    have hsmooth := quadricSmoothMass_weighted_bound v (j+1) hj'
    rw [quadricDeepRegion_decompose v (j+1) (by omega)]
    calc
      _ ≤ primeNorm v^(((j+1:ℕ):ℝ)/(4*24)) *
          ((localVectorHaar v 20).real (quadricDeepRegion v (j+1) ∩ quadricSingularResidueRegion v) +
            (localVectorHaar v 20).real (quadricSmoothRegion v (j+1))) :=
        mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)
      _ ≤ (24*(quadricResultantDegree+1)+480:ℝ)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*24):ℝ))^(j+1) := by
        rw [mul_add]
        exact (add_le_add hsing hsmooth).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)

/-- The R3/R6 weighted sum for pairs of quaternary quadrics, with the actual singular
and deep valuation Haar masses, including all places in the fixed exceptional set. -/
theorem quadricBadIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K => (I.val.absNorm:ℝ)^(1/(4*24):ℝ) *
      representationIdealMass quadricBadMass I) := by
  apply representationIdealSeries_summable 24 quadricBadMass quadricBadMass_nonneg
    quadricBadMass_weighted_summable
  apply representationValuationTail_summable 24 (24*(quadricResultantDegree+1)+480) (by norm_num) (by positivity)
    quadricBadMass quadricBadMass_nonneg (quadricExceptionalPlaces K)
  intro v hv
  exact quadricBadMass_tame_weighted_bound v hv

end SelmerRank
