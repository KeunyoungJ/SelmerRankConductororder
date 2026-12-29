import SelmerRank.LocalDensityBounds

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localVerticalMass_le (v : FinitePrime K)
    {S : Set (LocalIntegers v × LocalIntegers v)} (hS : MeasurableSet S)
    {A : Set (LocalIntegers v)} (hA : MeasurableSet A)
    (C : ℝ) (hC : 0 ≤ C)
    (hsub : ∀ p ∈ S, p.1 ∈ A)
    (hbound : ∀ a ∈ A, (localHaar v).real (Prod.mk a ⁻¹' S) ≤ C) :
    (localPairHaar v).real S ≤ (localHaar v).real A * C := by
  have he : localPairHaar v S ≤ localHaar v A * ENNReal.ofReal C := by
    rw [localPairHaar,Measure.prod_apply hS]
    have hle : ∀ a, localHaar v (Prod.mk a ⁻¹' S) ≤ A.indicator (fun _ => ENNReal.ofReal C) a := by
      intro a
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_ofReal hC]
        exact hbound a ha
      · have hz : Prod.mk a ⁻¹' S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro b hb
          exact ha (hsub (a,b) hb)
        rw [hz,measure_empty,Set.indicator_of_notMem ha]
    refine (lintegral_mono hle).trans_eq ?_
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm]
  have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mpr he
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at h

theorem quadraticFiber_mass_le (v : FinitePrime K) (m t h : ℕ)
    (a c : LocalIntegers v) (hc : localValuation v (c:LocalField v) = residueThreshold t)
    (S : Set (LocalIntegers v))
    (hS : ∀ b ∈ S, residueThreshold h ≤ localValuation v (2*(b:LocalField v)) ∧
      localValuation v ((a:LocalField v)+c*(b:LocalField v)^2) ≤ residueThreshold m) :
    (localHaar v).real S ≤ 2 / primeNorm v^(m-(t+h)) := by
  by_cases hne : S.Nonempty
  · obtain ⟨b₀,hb₀⟩ := hne
    let n := m-(t+h)
    have hsub : S ⊆ {b | localValuation v ((b:LocalField v)-b₀) ≤ residueThreshold n} ∪
        {b | localValuation v ((b:LocalField v)-(-b₀:LocalIntegers v)) ≤ residueThreshold n} := by
      intro b hb
      have hh := quadraticCongruence_two_balls v a c b₀ m t h hc (hS b₀ hb₀).1 (hS b₀ hb₀).2 b (hS b hb).2
      change localValuation v ((b:LocalField v)-b₀) ≤ residueThreshold n ∨
        localValuation v ((b:LocalField v)- -(b₀:LocalField v)) ≤ residueThreshold n
      rw [sub_neg_eq_add]
      exact hh
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [localResidueBall_mass,localResidueBall_mass]
    ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
    exact div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _) 

theorem localRectangle_mass (v : FinitePrime K) (m n : ℕ) :
    (localPairHaar v).real ((localResidueIdeal v m : Set (LocalIntegers v)) ×ˢ
      (localResidueIdeal v n : Set (LocalIntegers v))) = 1 / primeNorm v^(m+n) := by
  rw [localPairHaar,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def,
    localResidueIdeal_mass,localResidueIdeal_mass,← mul_div_mul_comm,one_mul,← pow_add]

end SelmerRank
