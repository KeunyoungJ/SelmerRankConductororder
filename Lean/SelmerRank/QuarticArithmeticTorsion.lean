import SelmerRank.QuarticArithmeticShell
import SelmerRank.ActualMultiplicationTorsionTransfer
import SelmerRank.WeightedRawSample

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem arithmeticOrbitCount_nonneg_le_exactOrder (p : Pair K) (hm : HasseMinkowskiTernaryInput K)
    [Finite (SelmerClasses (shortCurve (pairClass p).out) 2)] (hp : ∀ v,0≤contentOrder v p) :
    0≤arithmeticOrbitCount p ∧ arithmeticOrbitCount p≤classExactOrderCount 2 (pairClass p) := by
  obtain ⟨hfin,he⟩ := orbitCount_eq p hm
  let : Finite (SolubleOrbits p) := hfin
  let : Fintype (SolubleOrbits p) := Fintype.ofFinite _
  have h (o : SolubleOrbits p) : 0≤quarticActualOrbitMass o.out.val.val ∧
      quarticActualOrbitMass o.out.val.val≤1 := by
    rw [(quarticActualOrbitMass_eq p o.out.val o.out.property.1 hp).2]
    refine ⟨by positivity,?_⟩
    by_cases hT : Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}=0
    · simp [hT]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hT)]
      exact_mod_cast Nat.pos_of_ne_zero hT
  constructor
  · rw [arithmeticOrbitCount,finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg (fun o _=>(h o).1)
  rw [←he,arithmeticOrbitCount,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ _ : SolubleOrbits p,(1:ℝ) := Finset.sum_le_sum (fun o _=>(h o).2)
    _ = _ := by simp

theorem exactRawSample_mono_height (hC : LocalConductorInput K) (a : IntegralContent K)
    (X : ℝ) {Z₁ Z₂ : ℝ} (hZ : Z₁≤Z₂) :
    exactRawSample hC a X Z₁ ⊆ exactRawSample hC a X Z₂ := by
  intro q hq
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := (exactRawSample_mem hC a X Z₁ q).mp hq
  exact (exactRawSample_mem hC a X Z₂ q).mpr ⟨h₀,h₁,h₂,h₃,h₄.trans_le hZ,h₅⟩

def arithmeticAllTorsionOrbitShell (hC : LocalConductorInput K) (U : ℝ→IsoClass K→ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) : ℝ :=
  ∑ q ∈ exactRawSample hC (chosenContent c) X (2*Z) \ exactRawSample hC (chosenContent c) X Z,
    U X (pairClass q)*arithmeticOrbitCount q

theorem arithmeticOrbitShell_eq_sum_sdiff (hC : LocalConductorInput K) (U : ℝ→IsoClass K→ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) (hZ : 0≤Z) :
    arithmeticOrbitShell hC U c X Z=
      ∑ q ∈ exactRawSample hC (chosenContent c) X (2*Z) \ exactRawSample hC (chosenContent c) X Z,
        if rationalTorsionException 2 (pairClass q) then 0 else U X (pairClass q)*arithmeticOrbitCount q := by
  have hsub := exactRawSample_mono_height hC (chosenContent c) X (show Z≤2*Z by linarith)
  exact (Finset.sum_sdiff_eq_sub hsub).symm

theorem arithmeticAllTorsionOrbitShell_error (hC : LocalConductorInput K)
    (hHM : HasseMinkowskiTernaryInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hF : FiniteCutoffs ((actualConductorData hC).family negative))
    (U : ℝ→IsoClass K→ℝ) (hU : ∀ X E,|U X E|≤1) :
    ∃ D : ℝ, 0≤D ∧ ∀ (c : ClassGroup (𝓞 K)) (X Z : ℝ), 2≤Z →
      |arithmeticAllTorsionOrbitShell hC U c X Z-arithmeticOrbitShell hC U c X Z| ≤
        D*Z^(7/12:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨D,hD,hbound⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative hF
    (m:=2) (j:=2) (by decide) (by decide) (by decide) (by decide) (ε:=1/12) (by norm_num)
  refine ⟨(Units.torsionOrder K:ℝ)/2 * D*2^(7/12:ℝ),by positivity,?_⟩
  intro c X Z hZ
  have hZ₀ : 0≤Z := by linarith
  let w (E : IsoClass K) : ℝ := if rationalTorsionException 2 E then selmerSize F 2 E else 0
  let R := exactRawSample hC (chosenContent c) X (2*Z)
  let S := R \ exactRawSample hC (chosenContent c) X Z
  let T := (centralSample F hF correctedHeight X (2*Z)).filter (fun E=>classContent E=c)
  let V := heightTorsionSample 2 F hF M (2*Z)
  have hw (E : IsoClass K) : 0≤w E := by unfold w; split_ifs <;> positivity
  have hTV : T.filter (rationalTorsionException 2) ⊆ V := by
    intro E hE
    obtain ⟨hT,hE⟩ := Finset.mem_filter.mp hE
    have ⟨_,hreg,hH⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F hF M (by positivity)
      (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,hE⟩
  rw [arithmeticOrbitShell_eq_sum_sdiff hC U c X Z hZ₀,arithmeticAllTorsionOrbitShell,
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ S,w (pairClass q) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases ht : rationalTorsionException 2 (pairClass q)
      · let : Finite (SelmerClasses (shortCurve (pairClass q).out) 2) :=
          hfin 2 (by decide) (by decide) (pairClass q)
        have hp := rawSample_content_nonnegative hC (chosenContent c) X (2*Z) q (Finset.mem_sdiff.mp hq).1
        have ho := arithmeticOrbitCount_nonneg_le_exactOrder q hHM hp
        rw [ite_eq_left ht,sub_zero,abs_mul,abs_of_nonneg ho.1,show w (pairClass q)=_ from ite_eq_left ht]
        apply (mul_le_of_le_one_left ho.1 (hU X _)).trans (ho.2.trans ?_)
        change (exactOrderCount (shortCurve (pairClass q).out) 2:ℝ) ≤
          (Nat.card (SelmerClasses (shortCurve (pairClass q).out) 2):ℝ)
        exact_mod_cast exactOrderCount_le (shortCurve (pairClass q).out) 2
      · simp [ht,w]
    _ ≤ ∑ q∈R,w (pairClass q) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun q _ _=>hw (pairClass q))
    _ = ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ T,w E := by
      have he := exactRawSample_weighted hC negative hF c X (2*Z) w
      change 2*(∑ q∈R,w (pairClass q))=(Units.torsionOrder K:ℝ)*∑ E∈T,w E at he
      linarith
    _ ≤ ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ V,selmerSize F 2 E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTV (fun _ _ _=>by positivity)
    _ ≤ ((Units.torsionOrder K:ℝ)/2)* (D*(2*Z)^(1/2+1/12:ℝ)) :=
      mul_le_mul_of_nonneg_left (hbound (2*Z) (by linarith)) (by positivity)
    _ = _ := by
      rw [show (1/2+1/12:ℝ)=7/12 by norm_num,Real.mul_rpow (by norm_num) hZ₀]
      ring

end SelmerRank.QuarticDescent
