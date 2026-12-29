import SelmerRank.HigherQuadricMarkedTransport
import SelmerRank.HigherQuadricPole
import SelmerRank.HigherQuadricSoluble
import SelmerRank.HigherQuadricRetained
import SelmerRank.HigherQuadricArchPlace

/-! Integral translates at finite places, then the family of
retained rational representatives at level four. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels QuadricWeilGroup WeilPairAdmissible
attribute [local instance] QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local instance arrivalChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem quadric_integral_arrival (v : FinitePrime K) (x : Fin 20 → LocalField v)
    (hs : solubleFour x) (hr : regular (invFour x))
    (hA : localValuation v (invFour x 0) ≤ 1) (hB : localValuation v (invFour x 1) ≤ 1) :
    ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • x) := by
  let W := quarticLocalShortCurve v (invFour x)
  let := quarticLocalShortCurve_elliptic v (invFour x) hr
  obtain ⟨P,g,hg⟩ := marked_model_orbit W x hs rfl rfl
  have h : ∃ u : GroupFour (LocalField v), localVectorIntegral v (u • markedModel W P) := by
    cases P with
    | zero =>
      refine ⟨1,?_⟩
      rw [one_smul]
      have h₂ : localValuation v 2 ≤ 1 := localValuation_nat_le v 2
      intro i
      fin_cases i <;> simp [markedModel,W,quarticLocalShortCurve,SectionKernel.quadricSection,
        Valuation.map_neg,hA,h₂]
      exact (mul_le_of_le_one_left zero_le h₂).trans hB
    | some p q h =>
      exact marked_quadric_arrival v _ _ p q hA hB (shortPoint_equation W p q h)
  obtain ⟨u,hu⟩ := h
  exact ⟨u*g,by rw [mul_smul,hg]; exact hu⟩

theorem retained_coeff_integral (hC : LocalConductorInput K) (m : ℕ)
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b X Z : ℝ) (i : Retained hC m U c S b X Z) (v : FinitePrime K) :
    localValuation v (algebraMap K (LocalField v) i.1.val.val.1) ≤ 1 ∧
    localValuation v (algebraMap K (LocalField v) i.1.val.val.2) ≤ 1 := by
  have h : 0 ≤ contentOrder v i.1.val := by
    rw [←contentIdeal_count,(retained_data hC m U c S b X Z i).2.2]
    exact contentAt_nonneg (chosenContent c) v
  obtain ⟨ha,hb⟩ := nonnegative_content_orders _ _ h
  exact ⟨localValuation_algebraMap_le_one v _ ha,localValuation_algebraMap_le_one v _ hb⟩

theorem retained_models_ht_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)
    (hP : StableLineInput K 4) : RetainedWithTransportFour hC U T b := by
  refine retained_ht_four hC U T b ?_
  intro c X Z _ _ i
  obtain ⟨x,t,ht,hs,hi⟩ := quadric_global_models (shortCurve i.1.val) hP
    (retainedCocycle 4 hC U c (T c) b X Z i) (retained_local 4 hC U c (T c) b X Z i)
  have hx := rational_invariants_four _ _ _ _ ht
  refine ⟨x,t,ht,hs,fun v => ?_,quadric_arch_representative i.1.val x hx hi⟩
  have h : invFour (WeilPairAdmissible.model x v) = algebraMap K (LocalField v) ∘ invFour x :=
    invariant_four_map _ _
  obtain ⟨ha,hb⟩ := retained_coeff_integral hC 4 U c (T c) b X Z i v
  rw [←hx.1] at ha
  rw [←hx.2] at hb
  refine quadric_integral_arrival v _ (hs v) ?_ (by rw [h]; exact ha) (by rw [h]; exact hb)
  have hr : regular (invFour x) := by rw [regular,hx.1,hx.2]; exact i.1.val.property
  have he := (map_ne_zero (algebraMap K (LocalField v))).mpr hr
  unfold regular at he ⊢
  rw [map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at he
  rw [h]
  exact he

theorem retained_models_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)
    (hP : StableLineInput K 4) : RetainedModelsFour hC U T b := by
  intro c X Z hX hZ
  obtain ⟨x, _, rest⟩ := retained_models_ht_four hC U T b hP c X Z hX hZ
  exact ⟨x, rest⟩

end SelmerRank.HigherRecord
