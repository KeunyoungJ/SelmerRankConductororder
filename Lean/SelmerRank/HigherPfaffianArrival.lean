import SelmerRank.HigherPfaffianMarkedTransport
import SelmerRank.HigherPfaffianPole
import SelmerRank.HigherPfaffianRetained
import SelmerRank.HigherQuadricArrival
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels PfaffianWeilGroup WeilPairAdmissible
attribute [local instance] PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local instance arrivalFiveChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB₀ : BhargavaHoPfaffianOrbit)

include hInv hB₀ in
theorem pfaffian_integral_arrival (v : FinitePrime K) (x : Fin 50 → LocalField v)
    (hs : solubleFive x) (hr : regular (invFive hD N₀ x))
    (hA : localValuation v (invFive hD N₀ x 0) ≤ 1) (hB : localValuation v (invFive hD N₀ x 1) ≤ 1) :
    ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • x) := by
  let W := quarticLocalShortCurve v (invFive hD N₀ x)
  let := quarticLocalShortCurve_elliptic v (invFive hD N₀ x) hr
  obtain ⟨P,g,hg⟩ := marked_five_orbit W hInv hD N₀ hB₀ x hs rfl rfl
  have h : ∃ u : GroupFive (LocalField v), localVectorIntegral v (u • markedModelFive W P) := by
    have hsection : localVectorIntegral v (SectionKernel.pfaffianSection W.a₄ W.a₆) := by
      intro i
      fin_cases i <;> simp [W,quarticLocalShortCurve,SectionKernel.pfaffianSection,Valuation.map_neg,hA,hB]
    unfold markedModelFive
    split
    · exact ⟨1,by rw [one_smul]; exact hsection⟩
    cases P with
    | zero => exact ⟨1,by rw [one_smul]; exact hsection⟩
    | some p q h =>
      exact marked_five_arrival v _ _ p q hA hB (shortPoint_equation W p q h)
  obtain ⟨u,hu⟩ := h
  exact ⟨u*g,by rw [mul_smul,hg]; exact hu⟩

include hInv hB₀ in
theorem retained_models_ht_five (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)
    (hP : StableLineInput K 5) : RetainedWithTransportFiveFor hC U T hD N₀ TransportFive b := by
  refine retained_ht_five hC U T hInv hD N₀ b ?_
  intro c X Z _ _ i
  obtain ⟨x,t,ht,hs,hi⟩ := pfaffian_global_models (shortCurve i.1.val) hP
    (retainedCocycle 5 hC U c (T c) b X Z i) (retained_local 5 hC U c (T c) b X Z i)
  have hx : invFive hD N₀ x 0 = i.1.val.val.1 ∧ invFive hD N₀ x 1 = i.1.val.val.2 :=
    pfaffian_rational_invariant hInv hD N₀ _ _ _ _ ht
  refine ⟨x,t,ht,hs,fun v => ?_,pfaffian_arch_representative hInv hD N₀ hB₀ i.1.val x hx hi⟩
  have h : invFive hD N₀ (WeilPairAdmissible.model x v) = algebraMap K (LocalField v) ∘ invFive hD N₀ x :=
    invariant_five_map hD N₀ _ _
  obtain ⟨ha,hb⟩ := retained_coeff_integral hC 5 U c (T c) b X Z i v
  rw [←hx.1] at ha
  rw [←hx.2] at hb
  refine pfaffian_integral_arrival hInv hD N₀ hB₀ v _ (hs v) ?_ (by rw [h]; exact ha) (by rw [h]; exact hb)
  have hr : regular (invFive hD N₀ x) := by rw [regular,hx.1,hx.2]; exact i.1.val.property
  have he := (map_ne_zero (algebraMap K (LocalField v))).mpr hr
  unfold regular at he ⊢
  rw [map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at he
  rw [h]
  exact he

include hInv hB₀ in
theorem retained_models_five (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)
    (hP : StableLineInput K 5) : RetainedModelsFiveFor hC U T hD N₀ TransportFive b := by
  intro c X Z hX hZ
  obtain ⟨x, _, rest⟩ := retained_models_ht_five hInv hD N₀ hB₀ hC U T b hP c X Z hX hZ
  exact ⟨x, rest⟩

end SelmerRank.HigherRecord
