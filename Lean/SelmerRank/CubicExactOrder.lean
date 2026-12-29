import SelmerRank.CubicConductorSaving
import SelmerRank.ContentShellTransfer
import SelmerRank.QuarticArithmeticTorsion

/-! Exact order three in the cubic orbit count. The obstruction to
surjectivity is kept as the explicit projective cocycle splitting
problem over the ground field. The local splittings, the identity
orbit and the control of torsion exceptions do not require it. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicDescent ContentShell

variable {K : Type} [Field K] [NumberField K]

/-- Splitting of projective cocycles from the level-three Selmer classes
of this pair, supplied by `CubicSplitNorm.selmer_split`. -/
def CubicSelmerSplit (p : Pair K) : Prop :=
  ∀ c : TorsionCocycle (shortCurve p) 3, cocycleClass c ∈ selmerSubgroup (shortCurve p) 3 →
    LocallySplit (projectiveCocycle (shortCurve p) c) → Split (shortCurve p) c

abbrev CubicNonsectionOrbits (p : Pair K) :=
  {o : CubicSolubleOrbits p // ¬ o.out.val.SectionEquivalent}

section Orbits
variable (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) (p : Pair K)

theorem cubicSelmerEmbedding_surjective_iff :
    Function.Surjective (cubicSelmerEmbedding v₀ hInv p) ↔ CubicSelmerSplit p := by
  constructor
  · intro h c hc _
    exact (cubicSelmerEmbedding_image v₀ hInv p c hc).mp (h _)
  · intro h x
    let c := x.val.out
    have he : cocycleClass c = x.val := Quotient.out_eq _
    have hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3 := he.symm ▸ x.property
    obtain ⟨o,ho⟩ := (cubicSelmerEmbedding_image v₀ hInv p c hc).mpr
      (h c hc (locallySplit_of_selmer p c hc))
    exact ⟨o,ho.trans (Subtype.ext he)⟩

theorem cubicSelmerEmbedding_zero_exists :
    ∃ o, cubicSelmerEmbedding v₀ hInv p o = 0 := by
  have hc : cocycleClass (0 : TorsionCocycle (shortCurve p) 3) ∈
      selmerSubgroup (shortCurve p) 3 := zero_mem _
  apply (cubicSelmerEmbedding_image v₀ hInv p 0 hc).mpr
  refine ⟨1,fun σ => ?_⟩
  rw [inv_one,map_one,one_mul]
  rfl

include hInv in
theorem cubicSectionOrbit_unique : ∃! o : CubicSolubleOrbits p, o.out.val.SectionEquivalent := by
  obtain ⟨o,ho⟩ := cubicSelmerEmbedding_zero_exists v₀ hInv p
  exact ⟨o,(cubicSelmerEmbedding_zero v₀ hInv p o).mp ho,fun o' ho' =>
    (cubicSelmerEmbedding v₀ hInv p).injective
      (((cubicSelmerEmbedding_zero v₀ hInv p o').mpr ho').trans ho.symm)⟩

include hInv in
theorem cubicNonsection_card_add_one [Finite (CubicSolubleOrbits p)] :
    Nat.card (CubicNonsectionOrbits p) + 1 = Nat.card (CubicSolubleOrbits p) := by
  obtain ⟨o,ho,hu⟩ := cubicSectionOrbit_unique v₀ hInv p
  let : Unique {x : CubicSolubleOrbits p // x.out.val.SectionEquivalent} :=
    ⟨⟨o,ho⟩,fun x => Subtype.ext (hu x.val x.property)⟩
  have h := Nat.card_congr (Equiv.sumCompl (fun x : CubicSolubleOrbits p => x.out.val.SectionEquivalent))
  rw [Nat.card_sum,Nat.card_unique,add_comm] at h
  exact h

include hInv in
theorem cubicExactOrbits (h : CubicSelmerSplit p) :
    Nonempty (CubicNonsectionOrbits p ≃ {x : SelmerClasses (shortCurve p) 3 // addOrderOf x = 3}) := by
  let e := CubicPoint.cubicSelmerEmbedding v₀ hInv p
  let b := Equiv.ofBijective e ⟨e.injective,(cubicSelmerEmbedding_surjective_iff v₀ hInv p).mpr h⟩
  refine ⟨Equiv.subtypeEquiv b ?_⟩
  intro o
  change ¬ o.out.val.SectionEquivalent ↔ addOrderOf (e o) = 3
  rw [←cubicSelmerEmbedding_zero v₀ hInv p]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills (e o))
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with he|he
  · have hz : e o = 0 := by
      simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq he)
    change e o ≠ 0 ↔ _
    simp [hz]
  · exact ⟨fun _ => he,fun h₃ hz => by rw [show e o = 0 from hz] at h₃; simp at h₃⟩


variable [Finite (SelmerClasses (shortCurve (pairClass p).out) 3)]

theorem cubicPairSelmer_finite : Finite (SelmerClasses (shortCurve p) 3) :=
  Nat.finite_of_card_ne_zero ((selmer_card_pairClass p 3).trans_ne Nat.card_pos.ne')

include hInv in
theorem cubicOrbits_finite : Finite (CubicSolubleOrbits p) := by
  let := cubicPairSelmer_finite p
  exact Finite.of_injective _ (cubicSelmerEmbedding v₀ hInv p).injective

include hInv in
theorem cubicNonsection_card_le :
    Nat.card (CubicNonsectionOrbits p) ≤ exactOrderCount (shortCurve (pairClass p).out) 3 := by
  let := cubicPairSelmer_finite p
  let := cubicOrbits_finite v₀ hInv p
  suffices Nat.card (CubicNonsectionOrbits p) + 1 ≤ exactOrderCount (shortCurve (pairClass p).out) 3 + 1 by
    exact Nat.le_of_add_le_add_right this
  rw [cubicNonsection_card_add_one v₀ hInv p,exactOrderCount_prime 3 Nat.prime_three,
    ←selmer_card_pairClass p 3]
  exact Nat.card_le_card_of_injective _ (cubicSelmerEmbedding v₀ hInv p).injective

include hInv in
theorem cubicNonsection_card_eq_iff :
    Nat.card (CubicNonsectionOrbits p) = exactOrderCount (shortCurve (pairClass p).out) 3 ↔
      CubicSelmerSplit p := by
  let := cubicPairSelmer_finite p
  let := cubicOrbits_finite v₀ hInv p
  let e := cubicSelmerEmbedding v₀ hInv p
  rw [←cubicSelmerEmbedding_surjective_iff v₀ hInv p,
    ←show ∀ a b : ℕ, a + 1 = b + 1 ↔ a = b from fun _ _ => Nat.add_right_cancel_iff,
    cubicNonsection_card_add_one v₀ hInv p,exactOrderCount_prime 3 Nat.prime_three,
    ←selmer_card_pairClass p 3]
  exact ⟨fun h => ((Nat.bijective_iff_injective_and_card e).mpr ⟨e.injective,h⟩).2,
    fun h => Nat.card_eq_of_bijective e ⟨e.injective,h⟩⟩

end Orbits

def cubicSectionOrbitWeight (p : Pair K) : ℝ :=
  (Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} : ℝ)⁻¹

def cubicNonsectionOrbitCount (p : Pair K) : ℝ :=
  (cubicArithmeticOrbitCount p).toReal - cubicSectionOrbitWeight p

def cubicNonsectionOrbitSum (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ :=
  cubicShellOrbitSum T U - ∑ p ∈ T, U p * cubicSectionOrbitWeight p

theorem cubicSectionOrbitWeight_bounds (p : Pair K) :
    0 < cubicSectionOrbitWeight p ∧ cubicSectionOrbitWeight p ≤ 1 := by
  have ht : (1:ℝ) ≤ Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cubicTorsion_card_ne_zero p)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le ht),inv_le_one_of_one_le₀ ht⟩

theorem cubicSectionOrbitWeight_eq_one (p : Pair K)
    (ht : ¬rationalTorsionException 3 (pairClass p)) : cubicSectionOrbitWeight p = 1 := by
  obtain ⟨e⟩ := pointEquiv_of_scale K pointChangeInput_of_stoll
    (Quotient.exact (Quotient.out_eq (pairClass p)))
  have hz (P : (shortCurve p).toAffine.Point) (hp : 3 • P=0) : P=0 := by
    have hP : 3 • e.symm P=0 := by rw [←map_nsmul,hp,map_zero]
    have hzero : e.symm P=0 := by
      by_contra hne
      exact ht ⟨e.symm P,hne,hP⟩
    exact e.symm.injective (hzero.trans (map_zero e.symm).symm)
  let : Unique {P : (shortCurve p).toAffine.Point // 3 • P=0} :=
    ⟨⟨0,by simp⟩,fun P=>Subtype.ext (hz P.val P.property)⟩
  rw [cubicSectionOrbitWeight,Nat.card_unique,Nat.cast_one,inv_one]

section Counts
variable (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) (p : Pair K)
include hInv

theorem cubicNonsectionOrbitCount_eq [Finite (CubicSolubleOrbits p)] :
    cubicNonsectionOrbitCount p =
      (Nat.card (CubicNonsectionOrbits p) : ℝ) * cubicSectionOrbitWeight p := by
  rw [cubicNonsectionOrbitCount,cubicArithmeticOrbitCount_eq,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,←cubicNonsection_card_add_one v₀ hInv p,
    Nat.cast_add,Nat.cast_one,cubicSectionOrbitWeight,div_eq_mul_inv]
  ring

variable [Finite (SelmerClasses (shortCurve (pairClass p).out) 3)]

theorem cubicNonsectionOrbitCount_bounds :
    0 ≤ cubicNonsectionOrbitCount p ∧
      cubicNonsectionOrbitCount p ≤ classExactOrderCount 3 (pairClass p) := by
  let := cubicOrbits_finite v₀ hInv p
  rw [cubicNonsectionOrbitCount_eq v₀ hInv p]
  have ht := cubicSectionOrbitWeight_bounds p
  refine ⟨mul_nonneg (by positivity) ht.1.le,
    (mul_le_of_le_one_right (by positivity) ht.2).trans ?_⟩
  exact Nat.cast_le.mpr (cubicNonsection_card_le v₀ hInv p)

theorem cubicNonsectionOrbitCount_exact_iff (ht : ¬rationalTorsionException 3 (pairClass p)) :
    cubicNonsectionOrbitCount p = classExactOrderCount 3 (pairClass p) ↔ CubicSelmerSplit p := by
  let := cubicOrbits_finite v₀ hInv p
  rw [cubicNonsectionOrbitCount_eq v₀ hInv p,cubicSectionOrbitWeight_eq_one p ht,mul_one,
    classExactOrderCount,Nat.cast_inj,cubicNonsection_card_eq_iff v₀ hInv p]

end Counts

theorem cubicNonsectionOrbitSum_eq (T : Finset (Pair K)) (U : Pair K → ℝ) :
    cubicNonsectionOrbitSum T U = ∑ p ∈ T, U p * cubicNonsectionOrbitCount p := by
  simp only [cubicNonsectionOrbitSum,cubicShellOrbitSum,cubicNonsectionOrbitCount,
    mul_sub,Finset.sum_sub_distrib]

def cubicTorsionFreeSample (a : IntegralContent K) (hC : LocalConductorInput K) (X Z : ℝ) :=
  (cubicConductorSample a hC X Z).filter (fun p => ¬ rationalTorsionException 3 (pairClass p))

section Shell

variable (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (hC : LocalConductorInput K)

theorem cubicTorsionFreeSample_mem (a : IntegralContent K) (X Z : ℝ) (p : Pair K) :
    p ∈ cubicTorsionFreeSample a hC X Z ↔
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ QuarticPoint.quarticShellSlice a Z (archPairOf p) ∧
      ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X ∧
        ¬ rationalTorsionException 3 (pairClass p) := by
  rw [cubicTorsionFreeSample,Finset.mem_filter,cubicConductorSample_mem]
  tauto

include hInv in
theorem cubicTorsionFreeOrbitSum_eq_contentShell
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 3))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) (hZ : 0 ≤ Z)
    (h : ∀ p ∈ cubicTorsionFreeSample (chosenContent c) hC X Z, CubicSelmerSplit p) :
    cubicNonsectionOrbitSum (cubicTorsionFreeSample (chosenContent c) hC X Z) (U X ∘ pairClass) =
      contentShell hC 3 U c X Z := by
  have hsub := QuarticDescent.exactRawSample_mono_height hC (chosenContent c) X
    (show Z ≤ 2*Z by linarith)
  rw [cubicNonsectionOrbitSum_eq,cubicTorsionFreeSample,Finset.sum_filter]
  unfold contentShell
  dsimp only
  rw [←Finset.sum_sdiff_eq_sub hsub]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : rationalTorsionException 3 (pairClass p)
  · simp [ht,exactWeight]
  let : Finite (SelmerClasses (shortCurve (pairClass p).out) 3) := hfin (pairClass p)
  have he := (cubicNonsectionOrbitCount_exact_iff v₀ hInv p ht).mpr
    (h p (Finset.mem_filter.mpr ⟨hp,ht⟩))
  simp [ht,exactWeight,he]

variable (hR : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (hF : FiniteCutoffs ((actualConductorData hC).family negative))

include hInv hR hI hf hF in
/-- The torsion exception is controlled before resolving the global
splitting problem. The same constant works for every bounded signed test. -/
theorem cubicNonsectionOrbitSum_torsion_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ U : ℝ → IsoClass K → ℝ, (∀ X E, |U X E| ≤ 1) →
      ∀ (c : ClassGroup (𝓞 K)) (X Z : ℝ), 2 ≤ Z →
      |cubicNonsectionOrbitSum (cubicConductorSample (chosenContent c) hC X Z) (U X ∘ pairClass) -
        cubicNonsectionOrbitSum (cubicTorsionFreeSample (chosenContent c) hC X Z) (U X ∘ pairClass)| ≤
          D * Z^(7/12:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨D,hD,hbound⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative hF
    (m:=3) (j:=3) (by decide) (by decide) (by decide) (by decide) (ε:=1/12) (by norm_num)
  refine ⟨(Units.torsionOrder K:ℝ)/2 * D*2^(7/12:ℝ),by positivity,?_⟩
  intro U hU c X Z hZ
  have hZ₀ : 0≤Z := by linarith
  let w (E : IsoClass K) : ℝ := if rationalTorsionException 3 E then selmerSize F 3 E else 0
  let R := exactRawSample hC (chosenContent c) X (2*Z)
  let S := R \ exactRawSample hC (chosenContent c) X Z
  let T := (centralSample F hF correctedHeight X (2*Z)).filter (fun E=>classContent E=c)
  let V := heightTorsionSample 3 F hF M (2*Z)
  have hw (E : IsoClass K) : 0≤w E := by unfold w; split_ifs <;> positivity
  have hTV : T.filter (rationalTorsionException 3) ⊆ V := by
    intro E hE
    obtain ⟨hT,hE⟩ := Finset.mem_filter.mp hE
    have ⟨_,hreg,hH⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F hF M (by positivity)
      (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,hE⟩
  rw [cubicNonsectionOrbitSum_eq,cubicNonsectionOrbitSum_eq,cubicTorsionFreeSample,
    Finset.sum_filter,←Finset.sum_sub_distrib]
  simp only [Function.comp_apply,ite_not]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ S,w (pairClass q) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases ht : rationalTorsionException 3 (pairClass q)
      · let : Finite (SelmerClasses (shortCurve (pairClass q).out) 3) :=
          hfin 3 (by decide) (by decide) (pairClass q)
        have ho := cubicNonsectionOrbitCount_bounds v₀ hInv q
        rw [ite_eq_left ht,sub_zero,abs_mul,abs_of_nonneg ho.1,show w (pairClass q)=_ from ite_eq_left ht]
        apply (mul_le_of_le_one_left ho.1 (hU X _)).trans (ho.2.trans ?_)
        change (exactOrderCount (shortCurve (pairClass q).out) 3:ℝ) ≤
          (Nat.card (SelmerClasses (shortCurve (pairClass q).out) 3):ℝ)
        exact_mod_cast exactOrderCount_le (shortCurve (pairClass q).out) 3
      · simp [ht,w]
    _ ≤ ∑ q∈R,w (pairClass q) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun q _ _=>hw (pairClass q))
    _ = ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ T,w E := by
      have he := exactRawSample_weighted hC negative hF c X (2*Z) w
      change 2*(∑ q∈R,w (pairClass q))=(Units.torsionOrder K:ℝ)*∑ E∈T,w E at he
      linarith
    _ ≤ ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ V,selmerSize F 3 E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTV (fun _ _ _=>by positivity)
    _ ≤ ((Units.torsionOrder K:ℝ)/2)* (D*(2*Z)^(1/2+1/12:ℝ)) :=
      mul_le_mul_of_nonneg_left (hbound (2*Z) (by linarith)) (by positivity)
    _ = _ := by
      rw [show (1/2+1/12:ℝ)=7/12 by norm_num,Real.mul_rpow (by norm_num) hZ₀]
      ring

include hInv hR hI hf hF in
theorem cubicNonsectionOrbitSum_content_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ U : ℝ → IsoClass K → ℝ, (∀ X E, |U X E| ≤ 1) →
      ∀ (c : ClassGroup (𝓞 K)) (X Z : ℝ), 2 ≤ Z →
      (∀ p ∈ cubicTorsionFreeSample (chosenContent c) hC X Z, CubicSelmerSplit p) →
      |cubicNonsectionOrbitSum (cubicConductorSample (chosenContent c) hC X Z) (U X ∘ pairClass) -
        contentShell hC 3 U c X Z| ≤ D * Z^(7/12:ℝ) := by
  obtain ⟨D,hD,hB⟩ := cubicNonsectionOrbitSum_torsion_error v₀ hInv hC hR hI C hf negative hF
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  refine ⟨D,hD,fun U hU c X Z hZ h => ?_⟩
  rw [←cubicTorsionFreeOrbitSum_eq_contentShell v₀ hInv hC (hfin 3 (by decide) (by decide))
    U c X Z (by linarith) h]
  exact hB U hU c X Z hZ

include hInv hR hI hf hF in
theorem cubicContentShell_of_nonsection
    (h : ∀ p : Pair K, ¬rationalTorsionException 3 (pairClass p) → CubicSelmerSplit p)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (c : ClassGroup (𝓞 K)) (V : ℝ → ℝ → ℝ)
    (ho : ShellApprox (fun X Z =>
      cubicNonsectionOrbitSum (cubicConductorSample (chosenContent c) hC X Z) (U X ∘ pairClass)) V) :
    ShellApprox (contentShell hC 3 U c) V := by
  obtain ⟨D,hD,hB⟩ := cubicNonsectionOrbitSum_content_error v₀ hInv hC hR hI C hf negative hF
  apply ShellApprox.transfer (by norm_num : (0:ℝ) < 7/12) (by norm_num) hD _ ho
  intro X Z _ hZ
  rw [abs_sub_comm]
  exact hB U hU c X Z hZ fun p hp => h p (Finset.mem_filter.mp hp).2

def cubicWeightedOrbitShell (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  2 / (Units.torsionOrder K : ℝ) * ∑ c : ClassGroup (𝓞 K),
    cubicNonsectionOrbitSum (cubicConductorSample (chosenContent c) hC X Z) (U X ∘ pairClass)

include hR hI hf in
theorem cubicExactOrder_torsion_error :
    let F := (actualConductorData hC).family negative
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : ℝ → IsoClass K → ℝ, (∀ X E, |U X E| ≤ 1) →
      ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum F hF (fun X E => U X E * classExactOrderCount 3 E) X Z -
        torsionFreeOrbitShell F hF 3 U X Z| ≤ B * Z^(7/12:ℝ) := by
  intro F
  obtain ⟨B,hB,hb⟩ := exactOrder_torsionFree_shell_error_actualMultiplication
    hC hR hI C hf negative hF (m:=3) (by decide) (by decide)
    (fun _ _ => 1) (fun _ _ => by norm_num)
  refine ⟨B,hB,fun U hU X Z hX hZ => le_trans ?_ (hb X Z hX hZ)⟩
  unfold torsionFreeOrbitShell shellSum
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  apply Finset.sum_le_sum
  intro E _
  by_cases ht : rationalTorsionException 3 E
  · have hp : 0 ≤ classExactOrderCount 3 E := by unfold classExactOrderCount; positivity
    simp only [ite_eq_left ht,sub_zero,one_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_left hp (hU X E)
  · simp [ht]

include hInv hR hI hf in
/-- The class multiplicity is removed after summing the actual
nonsection orbit masses over all ideal classes. Splitting is needed
only at pairs in the shell outside the torsion exception. -/
theorem cubicWeightedOrbitShell_exact_error :
    let F := (actualConductorData hC).family negative
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : ℝ → IsoClass K → ℝ, (∀ X E, |U X E| ≤ 1) →
      ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      (∀ c, ∀ p ∈ cubicTorsionFreeSample (chosenContent c) hC X Z, CubicSelmerSplit p) →
      |shellSum F hF (fun X E => U X E * classExactOrderCount 3 E) X Z -
        cubicWeightedOrbitShell hC U X Z| ≤ B * Z^(7/12:ℝ) := by
  intro F
  obtain ⟨D,hD,hB⟩ := cubicNonsectionOrbitSum_content_error v₀ hInv hC hR hI C hf negative hF
  obtain ⟨L,hL,hT⟩ := cubicExactOrder_torsion_error hC hR hI C hf negative hF
  let w := (Units.torsionOrder K : ℝ)
  have hw : 0 < w := by
    dsimp [w,Units.torsionOrder]
    exact_mod_cast Nat.card_pos (α:=Units.torsion K)
  refine ⟨L + 2 / w * (NumberField.classNumber K : ℝ) * D,by positivity,?_⟩
  intro U hU X Z hX hZ h
  let A (c : ClassGroup (𝓞 K)) :=
    cubicNonsectionOrbitSum (cubicConductorSample (chosenContent c) hC X Z) (U X ∘ pairClass)
  let B (c : ClassGroup (𝓞 K)) := contentShell hC 3 U c X Z
  have he : 2 * (∑ c, B c) = w * torsionFreeOrbitShell F hF 3 U X Z := by
    have hh := exactRawShell_weighted hC negative hF X Z (by linarith) (exactWeight 3 U X)
    rw [Subsingleton.elim (Fintype.ofFinite (ClassGroup (𝓞 K)))
      (inferInstance : Fintype (ClassGroup (𝓞 K)))] at hh
    exact hh
  have ht : torsionFreeOrbitShell F hF 3 U X Z = 2 / w * ∑ c, B c := by
    rw [div_mul_eq_mul_div,eq_div_iff hw.ne',mul_comm _ w,he]
  have hb : |(∑ c, B c) - ∑ c, A c| ≤
      (NumberField.classNumber K : ℝ) * (D * Z^(7/12:ℝ)) := by
    rw [abs_sub_comm,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ClassGroup (𝓞 K), D * Z^(7/12:ℝ) :=
        Finset.sum_le_sum fun c _ => hB U hU c X Z hZ (h c)
      _ = _ := by simp [NumberField.classNumber]
  rw [add_mul]
  refine (abs_sub_le _ (torsionFreeOrbitShell F hF 3 U X Z) _).trans
    (add_le_add (hT U hU X Z hX hZ) ?_)
  change |torsionFreeOrbitShell F hF 3 U X Z - 2 / w * ∑ c, A c| ≤ _
  rw [ht,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2 / w)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / w)).trans_eq (by ring)

end Shell

end SelmerRank.CubicPoint
