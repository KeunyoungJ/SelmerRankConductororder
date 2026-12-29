import SelmerRank.ClassOddTorsionCount
import SelmerRank.HeightAxisCalibration

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Filter Asymptotics
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rationalTorsionException (m : ℕ) (E : IsoClass K) : Prop :=
  ∃ P : (shortCurve E.out).toAffine.Point, P ≠ 0 ∧ m • P = 0

omit [NumberField K] in
theorem rationalFourTorsion_two (E : IsoClass K) (h : rationalTorsionException 4 E) :
    rationalTorsionException 2 E := by
  obtain ⟨P,hP,h₄⟩ := h
  by_cases h₂ : 2 • P = 0
  · exact ⟨P,hP,h₂⟩
  · exact ⟨2 • P,h₂,by rw [← mul_nsmul]; exact h₄⟩

def heightTorsionSample (m : ℕ) (F : Family K) (h : FiniteCutoffs F) (M Y : ℝ) : Finset (IsoClass K) :=
  (heightSample F h M Y).filter fun E => regularClass E = true ∧ rationalTorsionException m E

theorem heightTorsionSample_bound (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5)
    (F : Family K) (h : FiniteCutoffs F) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ((heightTorsionSample m F h M Y).card:ℝ) ≤ C*Y^(1/2:ℝ) := by
  have ht₂ (E : IsoClass K) (he : rationalTorsionException 2 E) : classCubicRoot E := by
    obtain ⟨P,hP,h₂⟩ := he
    exact rationalTwoTorsion_has_root E.out P hP h₂
  interval_cases m
  · obtain ⟨C,hC,hb⟩ := heightCubicRootSample_bound F h M
    refine ⟨C,hC,fun Y hY => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hb Y (zero_lt_one.trans_le hY))
    intro E hE
    obtain ⟨h,hreg,ht⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨h,hreg,ht₂ E ht⟩
  · obtain ⟨C,hC,hb⟩ := heightOddRootSample_bound 3 F h M
    refine ⟨C,hC,fun Y hY => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hb Y hY)
    intro E hE
    obtain ⟨h,hreg,P,hP,ht⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨h,hreg,rationalOddTorsion_classRoot 3 (Or.inl rfl) E P hP ht⟩
  · obtain ⟨C,hC,hb⟩ := heightCubicRootSample_bound F h M
    refine ⟨C,hC,fun Y hY => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hb Y (zero_lt_one.trans_le hY))
    intro E hE
    obtain ⟨h,hreg,ht⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨h,hreg,ht₂ E (rationalFourTorsion_two E ht)⟩
  · obtain ⟨C,hC,hb⟩ := heightOddRootSample_bound 5 F h M
    refine ⟨C,hC,fun Y hY => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hb Y hY)
    intro E hE
    obtain ⟨h,hreg,P,hP,ht⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨h,hreg,rationalOddTorsion_classRoot 5 (Or.inr rfl) E P hP ht⟩

theorem heightTorsion_weighted (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m j : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) (hj : 1 ≤ j) (hj' : j ≤ 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ E ∈ heightTorsionSample m ((actualConductorData hC).family negative) h
        ((496:ℝ)^Module.finrank ℚ K) Y, selmerSize ((actualConductorData hC).family negative) j E) ≤
      B*Y^(1/2+ε) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  obtain ⟨A,hA,hbound⟩ := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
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

theorem exactOrderCount_le (W : WeierstrassCurve K) (m : ℕ) [Finite (SelmerClasses W m)] :
    exactOrderCount W m ≤ Nat.card (SelmerClasses W m) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem exactOrderCount_increment_no_exception (F : Family K) (E : IsoClass K)
    (hF : ∀ m, selmerSize F m E = (Nat.card (SelmerClasses (shortCurve E.out) m):ℝ))
    (hG : GeometricMultiplicationInput K)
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
    have hh := exactOrderCount_four h₂ (hG E 2 (by decide)).1
    have hh' : (exactOrderCount (shortCurve E.out) 4:ℝ)+Nat.card (SelmerClasses (shortCurve E.out) 2) =
        Nat.card (SelmerClasses (shortCurve E.out) 4) := by exact_mod_cast hh
    simp only [selmerIncrement,ite_true,hF]
    linarith
  · have hp : m.Prime := by interval_cases m <;> first | contradiction | decide
    have hh := exactOrderCount_prime (W:=shortCurve E.out) m hp
    have hh' : (exactOrderCount (shortCurve E.out) m:ℝ)+1 = Nat.card (SelmerClasses (shortCurve E.out) m) := by exact_mod_cast hh
    simp only [selmerIncrement,ite_eq_right h₄,hF]
    linarith

end SelmerRank
