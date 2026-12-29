import SelmerRank.HomogeneousDiscriminantLocalMass

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField Topology

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

theorem finite_integer_support (m : ℤ) (hm : m≠0) :
    {v : FinitePrime K | (m:𝓞 K)∈v.asIdeal}.Finite := by
  have h : Ideal.span {(m:𝓞 K)}≠⊥ := Ideal.span_singleton_eq_bot.not.mpr (Int.cast_ne_zero.mpr hm)
  exact (Ideal.finite_factors h).subset fun v hv=>Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)

def exceptionalPlaces (K : Type) [Field K] [NumberField K] : Finset (FinitePrime K) :=
  (finite_integer_support D.leading D.leading_ne_zero').toFinset ∪
    (finite_integer_support D.resultant D.resultant_ne_zero').toFinset

theorem exceptionalPlaces_iff (v : FinitePrime K) :
    v∉D.exceptionalPlaces K ↔ (D.leading:LocalResidue v)≠0 ∧ (D.resultant:LocalResidue v)≠0 := by
  unfold exceptionalPlaces
  rw [Finset.mem_union,not_or,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
  exact and_congr (not_congr (residue_int_eq_zero_iff v _)).symm (not_congr (residue_int_eq_zero_iff v _)).symm

def badRegion (v : FinitePrime K) (j : ℕ) : Set (Fin (n+1)→LocalIntegers v) :=
  if v∉D.exceptionalPlaces K ∧ j=1 then D.singularResidueRegion v else D.deepRegion v j

def badMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  (localVectorHaar v (n+1)).real (D.badRegion v j)

theorem badRegion_subset_deep (v : FinitePrime K) (j : ℕ) : D.badRegion v j⊆D.deepRegion v j := by
  unfold badRegion
  split
  · rename_i h
    rw [h.2]
    exact fun x hx=>((D.singularResidueRegion_iff v x).mp hx).1
  · exact Subset.rfl

theorem badMass_nonneg (v : FinitePrime K) (j : ℕ) : 0≤D.badMass v j := measureReal_nonneg

theorem deepMass_global_bound (he : 0<e) (v : FinitePrime K) (j : ℕ) :
    (localVectorHaar v (n+1)).real (D.deepRegion v j)≤
      (e:ℝ)*primeNorm v^((D.leadingOrder v:ℝ)/e)*primeNorm v^(-(j:ℝ)/e) := by
  let t := D.leadingOrder v
  have hq := primeNorm_pos v
  have he' : 0<(e:ℝ) := by exact_mod_cast he
  have hformula : (e:ℝ)*primeNorm v^((t:ℝ)/e)*primeNorm v^(-(j:ℝ)/e)=
      (e:ℝ)*primeNorm v^(((t:ℝ)-j)/e) := by rw [mul_assoc,← Real.rpow_add hq]; congr 2; ring
  change _≤(e:ℝ)*primeNorm v^((t:ℝ)/e)*primeNorm v^(-(j:ℝ)/e)
  rw [hformula]
  by_cases hj : j≤t
  · refine measureReal_le_one.trans ?_
    have h' : (j:ℝ)≤t := by exact_mod_cast hj
    have hh := Real.one_le_rpow (primeNorm_one_le v) (div_nonneg (sub_nonneg.mpr h') he'.le)
    have he₁ : (1:ℝ)≤e := by exact_mod_cast he
    exact one_le_mul_of_one_le_of_one_le he₁ hh
  · let k := (j-t-1)/e+1
    have hk : 0<k := Nat.succ_pos _
    have hfloor := Nat.div_mul_le_self (j-t-1) e
    have hceil := Nat.lt_mul_div_succ (j-t-1) he
    have htj : t<j := Nat.lt_of_not_ge hj
    have hjk : t+1+e*(k-1)≤j := by
      dsimp [k]
      rw [Nat.mul_comm e]
      omega
    have hjk' : j≤t+e*k := by
      dsimp [k]
      omega
    have hjk'' : (j:ℝ)≤(t:ℝ)+e*(k:ℝ) := by exact_mod_cast hjk'
    calc
      _ ≤ e/primeNorm v^k := D.deepRegion_mass v he j k hk hjk
      _ = (e:ℝ)*primeNorm v^(-(k:ℝ)) := by rw [Real.rpow_neg hq.le,Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (primeNorm_one_le v) ((le_div_iff₀ he').mpr (by linarith))) he'.le

theorem badMass_weighted_summable (he : 0<e) (v : FinitePrime K) :
    Summable (representationWeightedMass e D.badMass v) := by
  apply representationWeightedMass_summable e
    ((e:ℝ)*primeNorm v^((D.leadingOrder v:ℝ)/e)) (by exact_mod_cast he)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (primeNorm_pos v).le _))
    D.badMass v (D.badMass_nonneg v)
  intro j
  exact (measureReal_mono (D.badRegion_subset_deep v j) (measure_ne_top _ _)).trans (D.deepMass_global_bound he v j)

theorem deepRegion_decompose (v : FinitePrime K) (j : ℕ) (hj : 0<j) :
    D.deepRegion v j=(D.deepRegion v j∩D.singularResidueRegion v)∪D.smoothRegion v j := by
  ext x
  constructor
  · intro hx
    by_cases h : ∀ i,D.gradient i x∈localResidueIdeal v 1
    · exact Or.inl ⟨hx,(D.singularResidueRegion_iff v x).mpr ⟨localResidueIdeal_mono v hj hx,h⟩⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  · rintro (⟨hx,_⟩|hx)
    · exact hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1

theorem singularDeepMass_weighted_bound (hn : 0<n) (he : 0<e) (v : FinitePrime K)
    (hv : v∉D.exceptionalPlaces K) (j : ℕ) :
    primeNorm v^((j:ℝ)/(4*e))*(localVectorHaar v (n+1)).real (D.deepRegion v j∩D.singularResidueRegion v)≤
      ((e:ℝ)*(D.resultantPolynomial.totalDegree+1))*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e):ℝ))^j := by
  apply weighted_singular_root_le (primeNorm_one_le v) (by exact_mod_cast he) (by positivity) j
  · refine (measureReal_mono (inter_subset_right : _⊆D.singularResidueRegion v) (measure_ne_top _ _)).trans
      ((D.singularResidueRegion_mass v hn he ((D.exceptionalPlaces_iff v).mp hv).1
        ((D.exceptionalPlaces_iff v).mp hv).2).trans ?_)
    rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_ofNat,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (primeNorm_pos v).le _)
    nlinarith [Nat.cast_nonneg (α:=ℝ) e]
  · have h := (measureReal_mono (inter_subset_left : D.deepRegion v j∩D.singularResidueRegion v⊆D.deepRegion v j) (measure_ne_top _ _)).trans
      (D.deepMass_global_bound he v j)
    rw [D.leadingOrder_zero_of_residue v ((D.exceptionalPlaces_iff v).mp hv).1] at h
    simp only [Nat.cast_zero,zero_div,Real.rpow_zero,mul_one] at h
    have hh : (e:ℝ)≤(e:ℝ)*(D.resultantPolynomial.totalDegree+1) :=
      le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) D.resultantPolynomial.totalDegree])
    exact h.trans (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (primeNorm_pos v).le _))

theorem smoothMass_weighted_bound (he : 0<e) (v : FinitePrime K) (j : ℕ) (hj : 2≤j) :
    primeNorm v^((j:ℝ)/(4*e))*(localVectorHaar v (n+1)).real (D.smoothRegion v j)≤
      ((n+1:ℝ)*e)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e):ℝ))^j := by
  apply weighted_smooth_root_le (primeNorm_one_le v) (by exact_mod_cast he) (by positivity) j hj
  refine (D.smoothRegion_mass v j (by omega)).trans_eq ?_
  rw [Real.rpow_neg (primeNorm_pos v).le,Real.rpow_natCast]
  ring

theorem badMass_good_weighted_bound (hn : 0<n) (he : 0<e) (v : FinitePrime K)
    (hv : v∉D.exceptionalPlaces K) (j : ℕ) :
    representationWeightedMass e D.badMass v (j+1)≤
      ((e:ℝ)*(D.resultantPolynomial.totalDegree+1)+(n+1)*e)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e):ℝ))^j := by
  have he' : 0<(e:ℝ) := by exact_mod_cast he
  have hq := primeNorm_pos v
  have hR : primeNorm v^(-1/(8*e):ℝ)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (primeNorm_one_le v) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hR₀ : 0≤primeNorm v^(-1/(8*e):ℝ) := Real.rpow_nonneg hq.le _
  have hsing := D.singularDeepMass_weighted_bound hn he v hv (j+1)
  have hdec : (primeNorm v^(-1/(8*e):ℝ))^(j+1)≤(primeNorm v^(-1/(8*e):ℝ))^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hR₀ _) hR
  unfold representationWeightedMass badMass badRegion
  by_cases hj : j=0
  · subst j
    simp only [zero_add,hv,pow_zero]
    have hh : D.deepRegion v 1∩D.singularResidueRegion v=D.singularResidueRegion v :=
      inter_eq_right.mpr fun x hx=>((D.singularResidueRegion_iff v x).mp hx).1
    simp only [zero_add,hh,pow_one] at hsing
    refine hsing.trans ?_
    rw [mul_one,mul_assoc]
    have h := mul_le_of_le_one_right (by positivity : 0≤((e:ℝ)*(D.resultantPolynomial.totalDegree+1))*primeNorm v^(-5/4:ℝ)) hR
    calc
      _ ≤ ((e:ℝ)*(D.resultantPolynomial.totalDegree+1))*primeNorm v^(-5/4:ℝ) := by simpa [mul_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hq.le _)
  · rw [ite_eq_right (by omega)]
    have hsmooth := D.smoothMass_weighted_bound he v (j+1) (by omega)
    rw [D.deepRegion_decompose v (j+1) (by omega)]
    calc
      _ ≤ primeNorm v^(((j+1:ℕ):ℝ)/(4*e))*
          ((localVectorHaar v (n+1)).real (D.deepRegion v (j+1)∩D.singularResidueRegion v)+
            (localVectorHaar v (n+1)).real (D.smoothRegion v (j+1))) :=
        mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)
      _ ≤ ((e:ℝ)*(D.resultantPolynomial.totalDegree+1)+(n+1)*e)*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e):ℝ))^(j+1) := by
        rw [mul_add]
        exact (add_le_add hsing hsmooth).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)

theorem badIdealSeries_summable (hn : 0<n) (he : 0<e) :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/(4*e):ℝ)*representationIdealMass D.badMass I) := by
  apply representationIdealSeries_summable e D.badMass D.badMass_nonneg (D.badMass_weighted_summable he)
  apply representationValuationTail_summable e ((e:ℝ)*(D.resultantPolynomial.totalDegree+1)+(n+1)*e)
    (by exact_mod_cast he) (by positivity) D.badMass D.badMass_nonneg (D.exceptionalPlaces K)
  exact D.badMass_good_weighted_bound hn he

end SelmerRank.HomogeneousDiscriminant
