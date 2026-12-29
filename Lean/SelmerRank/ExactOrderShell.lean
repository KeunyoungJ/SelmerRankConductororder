import SelmerRank.TorsionExceptionSaving

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def classExactOrderCount (m : ℕ) (E : IsoClass K) : ℝ :=
  exactOrderCount (shortCurve E.out) m

theorem exactOrderCount_increment_prime_actual (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool) (m : ℕ) (hm : m.Prime) (hm' : m ≠ 4)
    (E : IsoClass K) [Finite (SelmerClasses (shortCurve E.out) m)] :
    classExactOrderCount m E = selmerIncrement ((actualConductorData hC).family negative) m E := by
  have he := exactOrderCount_prime (W:=shortCurve E.out) m hm
  have he' : (exactOrderCount (shortCurve E.out) m:ℝ)+1 = Nat.card (SelmerClasses (shortCurve E.out) m) := by exact_mod_cast he
  unfold classExactOrderCount selmerIncrement
  rw [ite_eq_right hm']
  change (exactOrderCount (shortCurve E.out) m:ℝ) = (Nat.card (SelmerClasses (shortCurve E.out) m):ℝ)-1
  linarith

theorem exactOrderCount_four_error (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (hG : GeometricMultiplicationInput K) (E : IsoClass K)
    [Finite (SelmerClasses (shortCurve E.out) 4)] :
    |classExactOrderCount 4 E-selmerIncrement ((actualConductorData hC).family negative) 4 E| ≤
      ind (rationalTorsionException 4 E) *
        (selmerSize ((actualConductorData hC).family negative) 4 E+
         selmerSize ((actualConductorData hC).family negative) 2 E) := by
  by_cases he : rationalTorsionException 4 E
  · rw [show ind (rationalTorsionException 4 E) = 1 by simp [ind,he],one_mul]
    have hle : classExactOrderCount 4 E ≤ selmerSize ((actualConductorData hC).family negative) 4 E := by
      change (exactOrderCount (shortCurve E.out) 4:ℝ) ≤ Nat.card (SelmerClasses (shortCurve E.out) 4)
      exact_mod_cast exactOrderCount_le (shortCurve E.out) 4
    have hn : 0 ≤ classExactOrderCount 4 E := by unfold classExactOrderCount; positivity
    have h₄ : 0 ≤ selmerSize ((actualConductorData hC).family negative) 4 E := by positivity
    have h₂ : 0 ≤ selmerSize ((actualConductorData hC).family negative) 2 E := by positivity
    simp only [selmerIncrement,ite_true]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [show ind (rationalTorsionException 4 E) = 0 by simp [ind,he],zero_mul,
      show classExactOrderCount 4 E = selmerIncrement ((actualConductorData hC).family negative) 4 E from
        exactOrderCount_increment_no_exception _ E (fun _ => rfl) hG 4 (by decide) (by decide) he,sub_self,abs_zero]

/-- The rational-torsion exclusion in the level-four orbit count can
be absorbed uniformly in the conductor cutoff. -/
theorem actualExactOrder_four_shell_error (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum ((actualConductorData hC).family negative) h (fun X E => U X E*classExactOrderCount 4 E) X Z -
        shellSum ((actualConductorData hC).family negative) h
          (fun X E => U X E*selmerIncrement ((actualConductorData hC).family negative) 4 E) X Z| ≤
      B*Z^(1/2+ε) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M := by positivity
  have hfin := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨B₄,hB₄,h₄⟩ := heightTorsion_weighted hC hR hI hG C hf negative h
    (m:=4) (j:=4) (by decide) (by decide) (by decide) (by decide) hε
  obtain ⟨B₂,hB₂,h₂⟩ := heightTorsion_weighted hC hR hI hG C hf negative h
    (m:=4) (j:=2) (by decide) (by decide) (by decide) (by decide) hε
  refine ⟨(B₄+B₂)*2^(1/2+ε),by positivity,fun X Z _ hZ => ?_⟩
  let T := (centralSample F h correctedHeight X (2*Z)).filter (fun E => Z ≤ correctedHeight E)
  let S := T.filter (rationalTorsionException 4)
  let V := heightTorsionSample 4 F h M (2*Z)
  have hsub : S ⊆ V := by
    intro E hE
    obtain ⟨hh,ht⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE',_⟩ := Finset.mem_filter.mp hh
    obtain ⟨_,hreg,hH⟩ := Finset.mem_filter.mp hE'
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F h M hM (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,ht⟩
  change |(∑ E ∈ T, U X E*classExactOrderCount 4 E)-(∑ E ∈ T, U X E*selmerIncrement F 4 E)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ E ∈ T, |U X E*classExactOrderCount 4 E-U X E*selmerIncrement F 4 E| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ E ∈ T, ind (rationalTorsionException 4 E)*(selmerSize F 4 E+selmerSize F 2 E) := by
      apply Finset.sum_le_sum
      intro E _
      let : Finite (SelmerClasses (shortCurve E.out) 4) := hfin 4 (by decide) (by decide) E
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hU X E)).trans (exactOrderCount_four_error hC negative hG E)
    _ = ∑ E ∈ S, (selmerSize F 4 E+selmerSize F 2 E) := by
      rw [show (∑ E ∈ S, (selmerSize F 4 E+selmerSize F 2 E)) = ∑ E ∈ T, if rationalTorsionException 4 E then (selmerSize F 4 E+selmerSize F 2 E) else 0 from Finset.sum_filter ..]
      apply Finset.sum_congr rfl
      intro E _
      by_cases he : rationalTorsionException 4 E <;> simp [ind,he]
    _ ≤ ∑ E ∈ V, (selmerSize F 4 E+selmerSize F 2 E) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (B₄+B₂)*(2*Z)^(1/2+ε) := by
      rw [Finset.sum_add_distrib,add_mul]
      exact add_le_add (h₄ (2*Z) (by linarith)) (h₂ (2*Z) (by linarith))
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith),mul_assoc]

end SelmerRank
