import SelmerRank.ActualSmallSelmerBounds
import SelmerRank.TorsionFreeOrbitTransfer

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Filter Asymptotics
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem heightTorsion_weighted_actualMultiplication (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m j : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) (hj : 1 ≤ j) (hj' : j ≤ 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ E ∈ heightTorsionSample m ((actualConductorData hC).family negative) h
        ((496:ℝ)^Module.finrank ℚ K) Y, selmerSize ((actualConductorData hC).family negative) j E) ≤
      B*Y^(1/2+ε) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  obtain ⟨A,hA,hbound⟩ := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).2 ε hε
  obtain ⟨B,hB,hcard⟩ := heightTorsionSample_bound m hm hm' F h M
  refine ⟨B*A*M^ε,by positivity,fun Y hY => ?_⟩
  let T := heightTorsionSample m F h M Y
  have hM : 0 < M := by positivity
  have hY0 := zero_lt_one.trans_le hY
  have hpoint (E : IsoClass K) (hE : E ∈ T) :
      selmerSize F j E ≤ A*(M*Y)^ε := by
    have hH := (heightSample_mem F h M hM (conductor_le_height hC) hY0 E).mp (Finset.mem_filter.mp hE).1
    have hh : (W.candidateNorm E:ℝ) ≤ M*Y := (conductor_le_height hC E).trans (mul_le_mul_of_nonneg_left hH hM.le)
    exact (hbound j hj hj' E).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hε.le) hA)
  calc
    _ ≤ ∑ _ ∈ T, A*(M*Y)^ε := Finset.sum_le_sum hpoint
    _ = (T.card:ℝ)*(A*(M*Y)^ε) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (B*Y^(1/2:ℝ))*(A*(M*Y)^ε) := mul_le_mul_of_nonneg_right (hcard Y hY) (by positivity)
    _ = _ := by rw [Real.mul_rpow hM.le hY0.le,Real.rpow_add hY0]; ring

theorem exactOrderCount_increment_no_exception_actualMultiplication (F : Family K) (E : IsoClass K)
    (hF : ∀ m, selmerSize F m E = (Nat.card (SelmerClasses (shortCurve E.out) m):ℝ))
    (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5)
    [Finite (SelmerClasses (shortCurve E.out) m)] (he : ¬rationalTorsionException m E) :
    (exactOrderCount (shortCurve E.out) m:ℝ) = selmerIncrement F m E := by
  by_cases h₄ : m=4
  · subst m
    have h₂ : NoRationalTwoTorsion (shortCurve E.out) := by
      intro P hP
      by_contra hn
      apply he
      exact ⟨P,hn,by rw [show (4:ℕ)=2*2 by decide,mul_nsmul,hP]; simp⟩
    have hh := exactOrderCount_four h₂ (actualGeometricMultiplication_small E 2 (by decide) (by decide)).1
    have hh' : (exactOrderCount (shortCurve E.out) 4:ℝ)+Nat.card (SelmerClasses (shortCurve E.out) 2) =
        Nat.card (SelmerClasses (shortCurve E.out) 4) := by exact_mod_cast hh
    simp only [selmerIncrement,ite_true,hF]
    linarith
  · have hp : m.Prime := by interval_cases m <;> first | contradiction | decide
    have hh := exactOrderCount_prime (W:=shortCurve E.out) m hp
    have hh' : (exactOrderCount (shortCurve E.out) m:ℝ)+1 = Nat.card (SelmerClasses (shortCurve E.out) m) := by exact_mod_cast hh
    simp only [selmerIncrement,ite_eq_right h₄,hF]
    linarith

theorem exactOrderCount_four_error_actualMultiplication (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (E : IsoClass K)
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
        exactOrderCount_increment_no_exception_actualMultiplication _ E (fun _ => rfl) 4 (by decide) (by decide) he,sub_self,abs_zero]

/-- The rational-torsion exclusion in the level-four orbit count can
be absorbed uniformly in the conductor cutoff. -/
theorem actualExactOrder_four_shell_error_actualMultiplication (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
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
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨B₄,hB₄,h₄⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative h
    (m:=4) (j:=4) (by decide) (by decide) (by decide) (by decide) hε
  obtain ⟨B₂,hB₂,h₂⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative h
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
      exact (mul_le_of_le_one_left (abs_nonneg _) (hU X E)).trans (exactOrderCount_four_error_actualMultiplication hC negative E)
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

theorem exactOrder_torsionFree_shell_error_actualMultiplication (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum ((actualConductorData hC).family negative) h (fun X E => U X E*classExactOrderCount m E) X Z -
        torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U X Z| ≤ B*Z^(7/12:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M := by positivity
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨B,hB,hb⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative h
    hm hm' (j:=m) (by omega) hm' (ε:=1/12) (by norm_num)
  refine ⟨B*2^(7/12:ℝ),by positivity,fun X Z _ hZ => ?_⟩
  let T := (centralSample F h correctedHeight X (2*Z)).filter (fun E => Z ≤ correctedHeight E)
  let S := T.filter (rationalTorsionException m)
  let V := heightTorsionSample m F h M (2*Z)
  have hsub : S ⊆ V := by
    intro E hE
    obtain ⟨hh,ht⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE',_⟩ := Finset.mem_filter.mp hh
    obtain ⟨_,hreg,hH⟩ := Finset.mem_filter.mp hE'
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F h M hM (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,ht⟩
  change |(∑ E ∈ T, U X E*classExactOrderCount m E) -
      (∑ E ∈ T, if rationalTorsionException m E then 0 else U X E*classExactOrderCount m E)| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ E ∈ T, if rationalTorsionException m E then selmerSize F m E else 0 := by
      apply Finset.sum_le_sum
      intro E _
      let : Finite (SelmerClasses (shortCurve E.out) m) := hfin m (by omega) hm' E
      by_cases he : rationalTorsionException m E
      · rw [ite_eq_left he,ite_eq_left he,sub_zero,abs_mul,abs_of_nonneg (show 0 ≤ classExactOrderCount m E by unfold classExactOrderCount; positivity)]
        apply (mul_le_of_le_one_left (show 0 ≤ classExactOrderCount m E by unfold classExactOrderCount; positivity) (hU X E)).trans
        change (exactOrderCount (shortCurve E.out) m:ℝ) ≤ Nat.card (SelmerClasses (shortCurve E.out) m)
        exact_mod_cast exactOrderCount_le (shortCurve E.out) m
      · simp [he]
    _ = ∑ E ∈ S, selmerSize F m E := by
      change _ = ∑ E ∈ T.filter (rationalTorsionException m), selmerSize F m E
      exact (Finset.sum_filter ..).symm
    _ ≤ ∑ E ∈ V, selmerSize F m E := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ B*(2*Z)^(1/2+1/12:ℝ) := hb (2*Z) (by linarith)
    _ = _ := by rw [show (1/2+1/12:ℝ)=7/12 by norm_num,Real.mul_rpow (by norm_num) (by linarith),mul_assoc]

theorem shellApprox_restore_torsion_actualMultiplication (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (V : ℝ → ℝ → ℝ)
    (ho : ShellApprox (torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U) V) :
    ShellApprox (shellSum ((actualConductorData hC).family negative) h (fun X E => U X E*classExactOrderCount m E)) V := by
  obtain ⟨B,hB,hb⟩ := exactOrder_torsionFree_shell_error_actualMultiplication hC hR hI C hf negative h hm hm' U hU
  exact ShellApprox.transfer (by norm_num : (0:ℝ)<7/12) (by norm_num) hB hb ho

theorem ExactOrbitShellCount.to_increment_actualMultiplication (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) {r : ℝ}
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (hs : ExactOrbitShellCount ((actualConductorData hC).family negative) h m r U) :
    CommonShellCount ((actualConductorData hC).family negative) h m r U := by
  let W := actualConductorData hC
  let F := W.family negative
  obtain ⟨b,C₀,C₁,V,hb,hb',h₀,h₁,hp,ho⟩ := hs
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  by_cases h₄ : m=4
  · subst m
    obtain ⟨B,hB,herr⟩ := actualExactOrder_four_shell_error_actualMultiplication hC hR hI C hf negative h U hU
      (ε:=1/12) (by norm_num)
    let c := max b (7/12)
    have hc : c < 5/6 := max_lt hb' (by norm_num)
    refine ⟨c,C₀,C₁+B,V,hb.trans_le (le_max_left _ _),hc,h₀,by positivity,?_,?_⟩
    · intro X Z hX hZ
      exact (hp X Z hX hZ).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) h₀)
    · intro X Z hX hZ
      let a := shellSum F h (fun X E => U X E*classExactOrderCount 4 E) X Z
      let d := shellSum F h (fun X E => U X E*selmerIncrement F 4 E) X Z
      have hD := herr X Z hX hZ
      change |a-d| ≤ B*Z^(1/2+1/12:ℝ) at hD
      have hO := ho X Z hX hZ
      change |a-r*V X Z| ≤ C₁*Z^b at hO
      change |d-r*V X Z| ≤ _
      have he : d-r*V X Z = (a-r*V X Z)-(a-d) := by ring
      rw [he]
      have hZ' : 1 ≤ Z := by linarith
      calc
        _ ≤ |a-r*V X Z|+|a-d| := abs_sub _ _
        _ ≤ C₁*Z^b+B*Z^(7/12:ℝ) := add_le_add hO (hD.trans_eq (by norm_num))
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ' (le_max_left _ _)) h₁)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ' (le_max_right _ _)) hB)
  · have hp' : m.Prime := by interval_cases m <;> first | contradiction | decide
    refine ⟨b,C₀,C₁,V,hb,hb',h₀,h₁,hp,?_⟩
    intro X Z hX hZ
    have he : shellSum F h (fun X E => U X E*classExactOrderCount m E) X Z =
        shellSum F h (fun X E => U X E*selmerIncrement F m E) X Z := by
      unfold shellSum
      apply Finset.sum_congr rfl
      intro E _
      let : Finite (SelmerClasses (shortCurve E.out) m) := hfin m (by omega) hm' E
      change U X E*classExactOrderCount m E = U X E*selmerIncrement F m E
      rw [exactOrderCount_increment_prime_actual hC negative m hp' h₄ E]
    rw [← he]
    exact ho X Z hX hZ

end SelmerRank
