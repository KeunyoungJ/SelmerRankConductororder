import SelmerRank.HigherRealTwist
import SelmerRank.HigherPfaffianArchPlace

/-! An exact archimedean stabilizer size for each admissible section.
The real negative-discriminant case uses divisibility by two. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action
open HigherWeilNormalized HigherLocalModels QuarticPoint QuarticArchChart

theorem real_four_negative_le (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic] (hn : W.Δ < 0) :
    Nat.card {P : W.toAffine.Point // 4 • P = 0} ≤ 4 := by
  have h (T : Torsion W) : ∃ Q : W.toAffine.Point, 2 • Q = T.val :=
    (pointOrbit_eq_zero_iff W _).mp (real_orbit_neg W hn _)
  choose f hf using h
  let x (P : {T : W.toAffine.Point // 4 • T = 0}) : Torsion W :=
    ⟨2 • P.val,by rw [←mul_nsmul]; exact P.property⟩
  let y (P : {T : W.toAffine.Point // 4 • T = 0}) : Torsion W :=
    ⟨P.val-f (x P),by rw [nsmul_sub,hf]; exact sub_self _⟩
  have hi : Function.Injective (fun P => (x P,y P)) := by
    intro P Q e
    have h₁ : x P = x Q := congrArg Prod.fst e
    have h₂ := congrArg Subtype.val (congrArg Prod.snd e)
    change P.val-f (x P) = Q.val-f (x Q) at h₂
    rw [h₁] at h₂
    exact Subtype.ext (sub_left_injective h₂)
  let : Finite (Torsion W) := twoTorsion_finite W
  have h' := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,torsion_card_real_neg W hn] at h'
  exact h'

theorem real_four_exact (z : Fin 2 → ℝ) (hz : regular z) :
    Nat.card {P : (QuarticArchChart.shortCurve z).toAffine.Point // 4 • P = 0} =
      if threeReal (z 0) (z 1) then 8 else 4 := by
  let W := QuarticArchChart.shortCurve z
  let := shortCurve_elliptic z hz
  apply le_antisymm _ (quadric_real_torsion z hz)
  by_cases h : threeReal (z 0) (z 1)
  · rw [ite_eq_left h]
    exact real_four_card_le W
  · rw [ite_eq_right h]
    have hn := isUnit_iff_ne_zero.mp (show IsUnit W.Δ from WeierstrassCurve.IsElliptic.isUnit)
    exact real_four_negative_le W (lt_of_le_of_ne (le_of_not_gt (fun q => h ((threeReal_iff W).mpr q))) hn)

theorem section_four_card {F : Type} [NontriviallyNormedField F] [CharZero F]
    (z : Fin 2 → F) (hz : regular z) :
    Nat.card (stabilizer (QuadricWeilGroup.GroupFour F) (sectionFour z)) =
      Nat.card {P : (QuarticArchChart.shortCurve z).toAffine.Point // 4 • P = 0} :=
  quadric_arch_stabilizer z hz ⟨sectionFour z,invFour_section z,quadric_section_soluble z⟩

theorem root_four_card (z : Fin 2 → ℝ) (hz : regular z) (h : threeReal (z 0) (z 1)) (b : Bool) :
    Nat.card (stabilizer (QuadricWeilGroup.GroupFour ℝ) (rootBranch b z)) = 8 := by
  have e := quadric_arch_stabilizer z hz
    ⟨rootBranch b z,HigherRecord.root_invariant b z h,root_branch_soluble b z⟩
  exact e.trans ((real_four_exact z hz).trans (ite_eq_left h))

theorem section_four_complex_card (z : Fin 2 → ℂ) (hz : regular z) :
    Nat.card (stabilizer (QuadricWeilGroup.GroupFour ℂ) (sectionFour z)) = 16 := by
  let := shortCurve_elliptic z hz
  rw [section_four_card z hz]
  simpa using (shortGeometricMultiplication_products (QuarticArchChart.shortCurve z) 2 0 0).2.2

variable (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
include hInv hD N₀ hB in
theorem section_five_card {F : Type} [NontriviallyNormedField F] [CharZero F]
    (z : Fin 2 → F) (hz : regular z) :
    Nat.card (stabilizer (PfaffianWeilGroup.GroupFive F) (sectionFive z)) =
      Nat.card {P : (QuarticArchChart.shortCurve z).toAffine.Point // 5 • P = 0} := by
  let y : {x : Fin 50 → F // invFive hD N₀ x = z ∧ solubleFive x} :=
    ⟨sectionFive z,invFive_section hD N₀ z,pfaffian_section_soluble z⟩
  obtain ⟨P,hP⟩ := pfaffian_arch_class hInv hD N₀ hB z hz
  obtain ⟨e⟩ := hP y y
  rw [sub_self] at e
  exact Nat.card_congr e

variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticArchChart.completionCharZero
open NumberField.InfinitePlace NumberField.mixedEmbedding
omit [NumberField K] in
theorem arch_label_two (v : InfinitePlace K) (hv : v.IsReal) :
    Nat.card {b : Bool // archLabelAllowed v true b} = 2 := by
  let e : {b : Bool // archLabelAllowed v true b} ≃ Bool :=
    ⟨Subtype.val,fun b => ⟨b,by simp [archLabelAllowed,hv]⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_bool]

theorem quadric_place_card (p : ArchPair K) (σ : ArchSectionLabels K)
    (hp : mixedPair p ∈ tupleBase σ) (u : ArchSectionIndex σ) (v : InfinitePlace K) :
    Nat.card (stabilizer (QuadricWeilGroup.GroupFour v.Completion)
      (sectionAt (sectionsFour σ u) p v)) =
      Nat.card {b : Bool // archLabelAllowed v (σ v) b} * 4^v.mult := by
  have hc := hp v (Set.mem_univ _)
  change mixedPair p v ∈ placeBase v (σ v) at hc
  by_cases hv : v.IsReal
  · let w : RealPlaces K := ⟨v,hv⟩
    let e := Completion.ringEquivRealOfIsReal hv
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    rw [base_real _ hv] at hc
    change e ∘ mixedPair p v ∈ realBase (σ v) at hc
    rw [hz] at hc
    have ht (r : Fin 20 → ℝ) := (quadric_place_transfer e (e.symm ∘ r) r
      ⟨1,by rw [one_smul]; exact funext fun _ => (e.apply_symm_apply _).symm⟩).1
    by_cases h : σ v = true
    · have h₁ := of_decide_eq_true (hc.2.trans h)
      simp only [sectionAt,dite_eq_left hv,sectionsFour,h,ite_true,hv.mult_eq_one,arch_label_two v hv,pow_one]
      exact (ht _).symm.trans (root_four_card z hc.1 h₁ _)
    · have h₁ : ¬threeReal (z 0) (z 1) := fun h₁ => h (hc.2.symm.trans (decide_eq_true h₁))
      simp only [sectionAt,dite_eq_left hv,sectionsFour,ite_eq_right h,hv.mult_eq_one,
        arch_label_one v _ (Or.inr h),one_mul,pow_one]
      exact (ht _).symm.trans ((section_four_card z hc.1).trans
        ((real_four_exact z hc.1).trans (ite_eq_right h₁)))
  · let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    let e := Completion.ringEquivComplexOfIsComplex w.property
    let z : Fin 2 → ℂ := ![p.1.2 w,p.2.2 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    rw [base_complex _ w.property] at hc
    change e ∘ mixedPair p v ∈ complexBase (σ v) at hc
    rw [hz] at hc
    have ht (r : Fin 20 → ℂ) := (quadric_place_transfer e (e.symm ∘ r) r
      ⟨1,by rw [one_smul]; exact funext fun _ => (e.apply_symm_apply _).symm⟩).1
    simp only [sectionAt,dite_eq_right hv,sectionsFour,show v.mult = 2 from w.property.mult_eq_two,
      arch_label_one v _ (Or.inl hv),one_mul]
    exact (ht _).symm.trans (section_four_complex_card z hc.1)

theorem quadric_section_card_exact (p : ArchPair K) (σ : ArchSectionLabels K)
    (hp : mixedPair p ∈ tupleBase σ) (u : ArchSectionIndex σ) :
    Nat.card (stabilizer (QuadricWeilBeta.Arch K) (sectionAt (sectionsFour σ u) p)) = branchCount σ := by
  rw [Nat.card_congr (archStabilizers _),Nat.card_pi,branchCount,Nat.card_pi,
    ←InfinitePlace.sum_mult_eq (K:=K),←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => quadric_place_card p σ hp u v

include hInv hD N₀ hB in
theorem pfaffian_place_card (p : ArchPair K) (hp : archRegular p) (v : InfinitePlace K) :
    Nat.card (stabilizer (PfaffianWeilGroup.GroupFive v.Completion)
      (sectionAt (sectionsFive K) p v)) = 5^v.mult := by
  have hr : regular (mixedPair p v) := mixedPair_regular hp v
  by_cases hv : v.IsReal
  · let w : RealPlaces K := ⟨v,hv⟩
    let e := Completion.ringEquivRealOfIsReal hv
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    have hc : regular z := by
      rw [←hz]
      unfold regular
      simp only [Function.comp_apply,←map_pow,←map_ofNat e,←map_mul,←map_add]
      exact (map_ne_zero e).mpr hr
    have ht (r : Fin 50 → ℝ) := (pfaffian_place_transfer e (e.symm ∘ r) r
      ⟨1,by rw [one_smul]; exact funext fun _ => (e.apply_symm_apply _).symm⟩).1
    simp only [sectionAt,dite_eq_left hv,sectionsFive,hv.mult_eq_one,pow_one]
    let := shortCurve_elliptic z hc
    exact (ht _).symm.trans ((section_five_card hInv hD N₀ hB z hc).trans (real_five_card_eq _))
  · let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    let e := Completion.ringEquivComplexOfIsComplex w.property
    let z : Fin 2 → ℂ := ![p.1.2 w,p.2.2 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    have hc : regular z := by
      rw [←hz]
      unfold regular
      simp only [Function.comp_apply,←map_pow,←map_ofNat e,←map_mul,←map_add]
      exact (map_ne_zero e).mpr hr
    have ht (r : Fin 50 → ℂ) := (pfaffian_place_transfer e (e.symm ∘ r) r
      ⟨1,by rw [one_smul]; exact funext fun _ => (e.apply_symm_apply _).symm⟩).1
    simp only [sectionAt,dite_eq_right hv,sectionsFive,show v.mult = 2 from w.property.mult_eq_two]
    let := shortCurve_elliptic z hc
    exact (ht _).symm.trans ((section_five_card hInv hD N₀ hB z hc).trans (shortFiveTorsion_card _))

include hInv hD N₀ hB in
theorem pfaffian_section_card_exact (p : ArchPair K) (hp : archRegular p) :
    Nat.card (stabilizer (PfaffianWeilBeta.Arch K) (sectionAt (sectionsFive K) p)) = 5^Module.finrank ℚ K := by
  rw [Nat.card_congr (archStabilizers _),Nat.card_pi,←InfinitePlace.sum_mult_eq (K:=K),←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => pfaffian_place_card hInv hD N₀ hB p hp v

end SelmerRank.HigherSiegel
