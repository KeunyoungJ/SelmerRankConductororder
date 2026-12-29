import SelmerRank.HigherRetainedActive
import SelmerRank.HigherRetainedCut

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel WeilPairAdmissible QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (a : IntegralContent K) (S : Finset (FinitePrime K))

theorem active_nonzero (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (h : ∀ v, v ∉ S → D.eval (x v) ≠ 0 → localNatOrder v (D.eval (x v)) ≤ 1 → w v (x v) = 1)
    (hw : localProduct S w x (D.activePrimes S x) ≠ 0) (v : FinitePrime K) :
    w v (x v) ≠ 0 := by
  by_cases hs : v ∈ S ∪ D.activePrimes S x
  · intro he
    exact hw (Finset.prod_eq_zero hs he)
  · have h₁ : v ∉ S := fun e => hs (Finset.mem_union_left _ e)
    have h₂ : localNatOrder v (D.eval (x v)) ≤ 1 := by
      by_contra! hp
      have hd : x v ∈ D.deepRegion v 2 := (localResidueIdeal_iff v _ _).mpr (Or.inr hp)
      exact hs (Finset.mem_union_right _ ((D.activePrimes_mem S x hx.2 v).mpr ⟨hd,h₁⟩))
    exact (h v h₁ (hx.1 v) h₂).trans_ne one_ne_zero

theorem recover_content (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    (p : Pair K) (h₁ : p.val.1 ≠ 0) (h₂ : p.val.2 ≠ 0) (x : AdelicVectors K (n+1))
    (h : ∀ v, content I v (localNatOrder v b + (contentAt a v).toNat) (x v) ∧
      I.evalA ((LocalIntegers v).subtype ∘ x v) / (b:LocalField v)^4 = algebraMap K (LocalField v) p.val.1 ∧
      I.evalB ((LocalIntegers v).subtype ∘ x v) / (b:LocalField v)^6 = algebraMap K (LocalField v) p.val.2) :
    contentIdeal p = (a.val : NFFractionalIdeal K) := by
  have ha : (a.val : NFFractionalIdeal K) ≠ 0 := by
    rw [ne_eq,FractionalIdeal.coeIdeal_eq_zero]
    exact nonZeroDivisors.ne_zero a.property
  rw [contentIdeal,←FractionalIdeal.finprod_heightOneSpectrum_factorization' K ha]
  apply finprod_congr
  intro v
  apply congrArg
  obtain ⟨hv,hA,hB⟩ := h v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hn : (b:LocalField v) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hA' := (div_eq_iff (pow_ne_zero _ hn)).mp hA
  have hB' := (div_eq_iff (pow_ne_zero _ hn)).mp hB
  rw [mul_comm] at hA' hB'
  have hA₀ : ((I.evalA (x v) : LocalIntegers v):LocalField v) = _ :=
    (I.evalA_map (LocalIntegers v).subtype (x v)).trans hA'
  have hB₀ : ((I.evalB (x v) : LocalIntegers v):LocalField v) = _ :=
    (I.evalB_map (LocalIntegers v).subtype (x v)).trans hB'
  exact ((pair_depth v I (x v) p h₁ h₂ b hb _ hA₀ hB₀).mp hv).trans
    (Int.toNat_of_nonneg (contentAt_nonneg a v))

theorem shell_nonzero (p : Pair K) (Z : ℝ) (hp : quarticShellSlice a Z (archPairOf p)) :
    p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 := by
  let v : InfinitePlace K := Classical.choice inferInstance
  have hv := hp.1.1 v
  simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hv
  exact ⟨InfinitePlace.pos_iff.mp hv.1,InfinitePlace.pos_iff.mp hv.2.1⟩

open CubicWeilFinite HigherLocalModels
local instance recoverChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

theorem recover_four (hLow : LowFour K) (hS : wildPlaces K ⊆ S) (hcontent : contentSupport a ⊆ S)
    (q : Class K) (t : Data 20 K) (h : ∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x)
    (Z : ℝ) (p : Pair K) (hp : quarticShellSlice a Z (archPairOf p))
    (z : GlobalTwistedVectors (twist t)) (hz : invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2)
    (hw : localProduct S (fun v => localFour v a) (globalRecord t z)
      (quadricDeltaStarData.activePrimes S (globalRecord t z)) ≠ 0) :
    contentIdeal p = (a.val : NFFractionalIdeal K) ∧ ∀ v, solubleFour (model z.val v) := by
  have ht (v : FinitePrime K) := active_nonzero S _ (globalRecord t z)
    (regular_record_four q t h z p hz) (fun v hv => HigherRecord.good_four v hLow _ S hS hcontent hv _) hw v
  have hd (v : FinitePrime K) : content quadricDeltaStarInvariantPair v
      (localNatOrder v 24 + (contentAt a v).toNat) (globalRecord t z v) ∧
      solubleFour ((LocalIntegers v).subtype ∘ globalRecord t z v) := by
    have hv := ht v
    unfold localFour placeWeight at hv
    split at hv
    · rename_i he
      exact he.2
    · contradiction
  obtain ⟨ha,hb⟩ := shell_nonzero a p Z hp
  refine ⟨recover_content a quadricDeltaStarInvariantPair 24 (by decide) p ha hb (globalRecord t z) (fun v => ?_),fun v => ?_⟩
  · have hi := invFour_act (beta q v) (model z.val v)
    rw [global_cast,←h]
    refine ⟨(hd v).1,?_,?_⟩
    · norm_num
      rw [←hz.1]
      refine (congrFun hi 0).trans ?_
      simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
    · norm_num
      rw [←hz.2]
      refine (congrFun hi 1).trans ?_
      simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
  · have hs := (hd v).2
    rw [global_cast,←h] at hs
    have hl : solubleFour ((beta q v)⁻¹ • (beta q v • model z.val v)) :=
      quadric_invariant _ _ hs
    rwa [inv_smul_smul] at hl

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

theorem recover_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hLow : LowFive K) (hS : wildPlaces K ⊆ S) (hcontent : contentSupport a ⊆ S)
    (q : Class K) (t : Data 50 K) (h : ∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x)
    (Z : ℝ) (p : Pair K) (hp : quarticShellSlice a Z (archPairOf p))
    (z : GlobalTwistedVectors (twist t)) (hz : invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2)
    (hw : localProduct S (fun v => localFive v hD N₀ a) (globalRecord t z)
      ((pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z)) ≠ 0) :
    contentIdeal p = (a.val : NFFractionalIdeal K) ∧ ∀ v, solubleFive (model z.val v) := by
  have ht (v : FinitePrime K) := active_nonzero S _ (globalRecord t z)
    (regular_record_five hInv hD N₀ q t h z p hz) (fun v hv => HigherRecord.good_five v hInv hD N₀ hLow _ S hS hcontent hv _) hw v
  have hd (v : FinitePrime K) : content (pfaffianActualInvariantPair hD N₀) v
      (localNatOrder v 6 + (contentAt a v).toNat) (globalRecord t z v) ∧
      solubleFive ((LocalIntegers v).subtype ∘ globalRecord t z v) := by
    have hv := ht v
    unfold localFive placeWeight at hv
    split at hv
    · rename_i he
      exact he.2
    · contradiction
  obtain ⟨ha,hb⟩ := shell_nonzero a p Z hp
  refine ⟨recover_content a (pfaffianActualInvariantPair hD N₀) 6 (by decide) p ha hb (globalRecord t z) (fun v => ?_),fun v => ?_⟩
  · have hi := invFive_act hInv hD N₀ (beta q v) (model z.val v)
    rw [global_cast,←h]
    refine ⟨(hd v).1,?_,?_⟩
    · norm_num
      rw [←hz.1]
      refine (congrFun hi 0).trans ?_
      simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
    · norm_num
      rw [←hz.2]
      refine (congrFun hi 1).trans ?_
      simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
  · have hs := (hd v).2
    rw [global_cast,←h] at hs
    have hl : solubleFive ((beta q v)⁻¹ • (beta q v • model z.val v)) :=
      pfaffian_invariant _ _ hs
    rwa [inv_smul_smul] at hl

end Five

end SelmerRank.HigherRecord
