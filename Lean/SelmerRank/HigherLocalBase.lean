import SelmerRank.HigherLocalSaturation
import SelmerRank.HigherLocalMass

/-! The scaled polynomial content and the normalized invariant base
describe the same set of integral vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherLocalComparison
open HigherLocalIntegral HigherRecord HigherWeilNormalized HigherLocalModels HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (l : ℕ) (hl : l ≠ 0)
    (x : Fin (n+1) → LocalIntegers v)
local instance baseFinite : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hl in
theorem depth_scale (z : LocalIntegers v) (u : LocalField v) (d m : ℕ)
    (hz : (z:LocalField v) = (l:LocalField v)^d * u) :
    z ∈ localResidueIdeal v (d*(localNatOrder v l+m)) ↔
      localValuation v u ≤ residueThreshold (d*m) := by
  rw [mem_localResidueIdeal,hz,map_mul,map_pow,localNatOrder_natCast_val v l hl,
    residueThreshold_pow,Nat.mul_add,←residueThreshold_mul,mul_le_mul_iff_right₀
      (show 0 < residueThreshold (d*localNatOrder v l) from WithZero.exp_pos)]

variable (p : Fin 2 → LocalField v)
    (hA : p 0 = I.evalA (castIntegral v _ x) / (l:LocalField v)^4)
    (hB : p 1 = I.evalB (castIntegral v _ x) / (l:LocalField v)^6)

include hl hA hB in
theorem depth_iff (m : ℕ) :
    I.localVectorDepth v (localNatOrder v l+m) x ↔ p ∈ quarticLocalPairDepth v m := by
  have h : (l:LocalField v) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have ha : ((I.evalA x : LocalIntegers v):LocalField v) = (l:LocalField v)^4 * p 0 := by
    change (LocalIntegers v).subtype (I.evalA x) = _
    rw [I.evalA_map,hA,mul_div_cancel₀ _ (pow_ne_zero _ h)]
    rfl
  have hb : ((I.evalB x : LocalIntegers v):LocalField v) = (l:LocalField v)^6 * p 1 := by
    change (LocalIntegers v).subtype (I.evalB x) = _
    rw [I.evalB_map,hB,mul_div_cancel₀ _ (pow_ne_zero _ h)]
    rfl
  rw [IntegralInvariantDiscriminant.localVectorDepth,depth_scale v l hl _ _ 4 m ha,
    depth_scale v l hl _ _ 6 m hb]
  rfl

include hl hA hB in
theorem disc_iff :
    D.eval x ≠ 0 ↔ regular p := by
  have h : (l:LocalField v) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have ha := (eq_div_iff (pow_ne_zero _ h)).mp hA
  have hb := (eq_div_iff (pow_ne_zero _ h)).mp hB
  have he : ((D.eval x : LocalIntegers v):LocalField v) =
      -16 * (l:LocalField v)^12 * (4 * (p 0)^3 + 27 * (p 1)^2) := by
    change (LocalIntegers v).subtype (D.eval x) = _
    rw [I.eval_formula,map_mul,map_neg,map_ofNat,map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,
      I.evalA_map,I.evalB_map]
    change -16 * (4 * (I.evalA (castIntegral v _ x))^3 + 27 * (I.evalB (castIntegral v _ x))^2) = _
    rw [←ha,←hb]
    ring
  have hn : D.eval x ≠ 0 ↔ ((D.eval x : LocalIntegers v):LocalField v) ≠ 0 :=
    ⟨fun h he => h (Subtype.ext he),fun h he => h (by rw [he,ZeroMemClass.coe_zero])⟩
  rw [hn,he,mul_ne_zero_iff]
  exact and_iff_right (mul_ne_zero (by norm_num) (pow_ne_zero _ h))

include hl hA hB in
theorem base_iff (m : ℕ) :
    p ∈ quarticLocalInvariantBase v m ↔
      D.eval x ≠ 0 ∧ content I v (localNatOrder v l + m) x := by
  rw [content,Nat.add_assoc,depth_iff v I l hl x p hA hB,depth_iff v I l hl x p hA hB,
    disc_iff v I l hl x p hA hB,and_comm]
  rfl

section Four
open WeilPairAction QuadricWeilLocal HigherWeilMultiplicity WeilPairCoset

theorem base_four (a : IntegralContent K) (x : Fin 20 → LocalIntegers v) :
    invFour (castIntegral v _ x) ∈ quarticLocalInvariantBase v (contentAt a v).toNat ↔
      quadricDeltaStarData.eval x ≠ 0 ∧
      content quadricDeltaStarInvariantPair v (localNatOrder v 24 + (contentAt a v).toNat) x := by
  refine base_iff v quadricDeltaStarInvariantPair 24 (by decide) x _ ?_ ?_ _
  · norm_num [invFour]
  · norm_num [invFour]

theorem open_four (b : ℕ) :
    IsOpen (saturated v (four (LocalField v)) invFour solubleFour b) := by
  refine saturated_open v _ _ _ _ invFour_act quadric_invariant (fun g => ?_) ?_
  · have h : Continuous (fun x => HigherSiegel.matrix (four (LocalField v)) g *ᵥ x) := by
      fun_prop
    exact h.congr (HigherWeilRepresentation.four_act g)
  · refine integral_open v quadricDeltaStarData invFour
      (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976)
      (fun _ => solubleFour) HigherRecord.soluble_precision_four (fun x hx => ?_) b
    refine (disc_iff v quadricDeltaStarInvariantPair 24 (by decide) x _ ?_ ?_).mpr hx
    · norm_num [invFour]
    · norm_num [invFour]

theorem density_four (a : IntegralContent K) (x : Fin 20 → LocalIntegers v) :
    ENNReal.ofReal (localFour v a x) =
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat).indicator
        (fun y => (M v (four (LocalField v)) (groupU v) y)⁻¹) (castIntegral v _ x) := by
  simp only [Set.indicator,saturated_member v _ _ _ _ (castIntegral v _ x) (fun i => (x i).property),base_four,
    localFour,placeWeight,and_assoc]
  split
  · rename_i h
    rw [ite_eq_left (show _ ∧ _ ∧ solubleFour (castIntegral v _ x) from h)]
    have hr : regular (invFour (castIntegral v _ x)) :=
      (integral_base v _ _ ((base_four v a x).mpr ⟨h.1,h.2.1⟩)).1
    rw [HigherWeilMultiplicity.finite v _ _ _ (four_finite v _ hr),
      ← Nat.card_congr (allFourEquiv v x)]
    rw [ENNReal.ofReal_div_of_pos]
    · simp
      rfl
    · have ht := active v _ _ _ (four_finite v _ hr)
        ⟨1,by rw [Chart.act_one]; exact fun i => (x i).property⟩
      rw [HigherWeilMultiplicity.finite v _ _ _ (four_finite v _ hr)] at ht
      exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ht.1)
  · rename_i h
    rw [ite_eq_right (show ¬ (_ ∧ _ ∧ solubleFour (castIntegral v _ x)) from h),ENNReal.ofReal_zero]

end Four
section Five
open WeilPairAction PfaffianWeilLocal HigherWeilMultiplicity WeilPairCoset

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

theorem base_five (a : IntegralContent K) (x : Fin 50 → LocalIntegers v) :
    invFive hD N₀ (castIntegral v _ x) ∈ quarticLocalInvariantBase v (contentAt a v).toNat ↔
      (pfaffianScaledDiscriminantData hD).eval x ≠ 0 ∧
      content (pfaffianActualInvariantPair hD N₀) v (localNatOrder v 6 + (contentAt a v).toNat) x := by
  refine base_iff v (pfaffianActualInvariantPair hD N₀) 6 (by decide) x _ ?_ ?_ _
  · norm_num [invFive]
  · norm_num [invFive]

include hInv in
theorem open_five (b : ℕ) :
    IsOpen (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive b) := by
  refine saturated_open v _ _ _ _ (invFive_act hInv hD N₀) pfaffian_invariant (fun g => ?_) ?_
  · have h : Continuous (fun x => HigherSiegel.matrix (five (LocalField v)) g *ᵥ x) := by
      fun_prop
    exact h.congr (HigherWeilRepresentation.five_act g)
  · refine integral_open v (pfaffianScaledDiscriminantData hD) (invFive hD N₀)
      (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656)
      (fun _ => solubleFive) (HigherRecord.soluble_precision_five hInv hD) (fun x hx => ?_) b
    refine (disc_iff v (pfaffianActualInvariantPair hD N₀) 6 (by decide) x _ ?_ ?_).mpr hx
    · norm_num [invFive]
    · norm_num [invFive]

include hInv in
theorem density_five (a : IntegralContent K) (x : Fin 50 → LocalIntegers v) :
    ENNReal.ofReal (localFive v hD N₀ a x) =
      (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat).indicator
        (fun y => (M v (five (LocalField v)) (groupU v) y)⁻¹) (castIntegral v _ x) := by
  simp only [Set.indicator,saturated_member v _ _ _ _ (castIntegral v _ x) (fun i => (x i).property),base_five,
    localFive,placeWeight,and_assoc]
  split
  · rename_i h
    rw [ite_eq_left (show _ ∧ _ ∧ solubleFive (castIntegral v _ x) from h)]
    have hr : regular (invFive hD N₀ (castIntegral v _ x)) :=
      (integral_base v _ _ ((base_five v hD N₀ a x).mpr ⟨h.1,h.2.1⟩)).1
    rw [HigherWeilMultiplicity.finite v _ _ _ (five_finite v hInv hD N₀ _ hr),
      ← Nat.card_congr (allFiveEquiv v x)]
    rw [ENNReal.ofReal_div_of_pos]
    · simp
      rfl
    · have ht := active v _ _ _ (five_finite v hInv hD N₀ _ hr)
        ⟨1,by rw [Chart.act_one]; exact fun i => (x i).property⟩
      rw [HigherWeilMultiplicity.finite v _ _ _ (five_finite v hInv hD N₀ _ hr)] at ht
      exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ht.1)
  · rename_i h
    rw [ite_eq_right (show ¬ (_ ∧ _ ∧ solubleFive (castIntegral v _ x)) from h),ENNReal.ofReal_zero]

end Five
end SelmerRank.HigherLocalComparison
