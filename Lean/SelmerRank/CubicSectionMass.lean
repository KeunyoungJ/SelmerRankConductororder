import SelmerRank.CubicShellComparison

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicSiegel
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p))
    (hT : ∀ p, contentIdeal p = (a.val : NFFractionalIdeal K) →
      quarticShellSlice a Z (archPairOf p) → p ∈ T)

include hInv hZ hdet in
theorem cubicBodyArchWeight_measurable (f : TernaryCubic K) :
    Measurable (fun g => cubicBodyArchWeight a Z d g f) := by
  by_cases hn : ternaryCubicDiscriminant f.coordinates ≠ 0
  · simp_rw [cubicBodyArchWeight,dite_eq_left hn]
    split
    · obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
      obtain ⟨u,hu⟩ := cubicShellSection_equivalent v₀ (hInv v₀) f hn _ (cubicShellScale_pos (K:=K) Z hZ)
      let r := cubicShellSection (archPairOf (cubicNormalizedPair f hn)) (cubicShellScale K Z)
      let : Finite (stabilizer (CubicArchGroup K) r) :=
        ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec f hn r u hu).1
      rw [←hu]
      exact cubicArchWindowWeight_measurable r _ _ (cubicSmallWindow_compact d hdet).measurableSet
    · exact measurable_const
  · simp_rw [cubicBodyArchWeight,dite_eq_right hn]
    exact measurable_const

include hInv hZ hdet in
theorem cubicSectionMass_measurable (q : CubicAdelicClass K) :
    Measurable (cubicSectionMass a q d Z) := by
  let : Countable (TernaryCubic K) := cubic_countable
  unfold cubicSectionMass
  apply Measurable.tsum
  intro x
  by_cases he : x.val.SectionEquivalent
  · simp_rw [ite_eq_left he]
    exact (cubicBodyArchWeight_measurable a Z d hInv hZ hdet x.val).const_mul _
  · simp_rw [ite_eq_right he]
    exact measurable_const

include hInv hs hT ht in
theorem cubicSectionMass_eq (q : CubicAdelicClass K) (g : CubicArchGroup K)
    (v₀ : FinitePrime K) :
    cubicSectionMass a q d Z g =
      ∑' p : T, ∑' o : CubicSolubleOrbits p.val,
        if cubicSelmerEmbedding v₀ (hInv v₀) p.val o = 0 then cubicBodyOrbitTally a Z d q g o else 0 := by
  let W := fun x : CubicBodyPoint q => if x.val.SectionEquivalent then
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) *
      cubicBodyArchWeight a Z d g x.val else 0
  have hW : Function.support W ⊆ Set.range (cubicBodyPointOf T q) := by
    intro x hx
    change W x ≠ 0 at hx
    unfold W at hx
    split at hx
    · have hfin : cubicFullVectorWeight a (cubicBodyVector q x) ≠ 0 :=
        fun h => hx (by rw [h,ENNReal.ofReal_zero,zero_mul])
      have harch : cubicBodyArchWeight a Z d g x.val ≠ 0 := fun h => hx (by rw [h,mul_zero])
      obtain ⟨hn,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val harch
      rw [cubicBodyVector_weight hInv hs a q x hn] at hfin
      split at hfin
      · rename_i h
        exact cubicBodyPointOf_range T q x hn (hT _ h.1 hp) h.2
      · contradiction
    · contradiction
  change ∑' x, W x = _
  rw [←(cubicBodyPointOf_injective hInv T q).tsum_eq hW,
    ENNReal.tsum_sigma (fun p i => W (cubicBodyPointOf T q ⟨p,i⟩))]
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_sigma (fun o x => W (cubicBodyPointOf T q ⟨p,o,x⟩))]
  apply tsum_congr
  intro o
  rw [cubicSelmerEmbedding_zero]
  have he (x : CubicBetaIntegralPoint q o.out.val) : x.val.SectionEquivalent ↔ o.out.val.SectionEquivalent := by
    obtain ⟨b,hb⟩ := x.property.1
    change b • o.out.val = x.val at hb
    obtain ⟨G,hG⟩ := Matrix.ProjGenLinGroup.mk_surjective b.unop
    rw [←hb,←show MulOpposite.op (Matrix.ProjGenLinGroup.mk G) = b from MulOpposite.unop_injective hG,
      cubicProjective_smul_mk]
    exact TernaryCubic.sectionEquivalent_transform_iff _ _
  by_cases h : o.out.val.SectionEquivalent
  · rw [ite_eq_left h]
    apply tsum_congr
    intro x
    obtain ⟨hn,hp,_⟩ := cubicSolubleOrbit_invariants hInv o.out x.val x.property.1
    unfold W cubicBodyPointOf
    dsimp only
    rw [ite_eq_left ((he x).mpr h),cubicBodyArchWeight,dite_eq_left hn,hp,
      ite_eq_left (ht p.val p.property).2]
  · rw [ite_eq_right h]
    have hz (x : CubicBetaIntegralPoint q o.out.val) : W (cubicBodyPointOf T q ⟨p,o,x⟩) = 0 :=
      ite_eq_right (mt (he x).mp h)
    simp_rw [hz,tsum_zero]

include hInv hs hZ hdet ht hT in
theorem cubicSectionMass_integral_bound (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p)) :
    (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K) ≤
      (T.card:ℝ≥0∞) * cubicArchHaarMeasure K (cubicSmallWindow K d) := by
  let : ∀ p : T, Finite (CubicSolubleOrbits p.val) := fun p => hf p.val p.property
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  let μ := cubicArchHaarMeasure K
  let W := cubicSmallWindow K d
  let H := fun (q : CubicAdelicClass K) (p : T) (o : CubicSolubleOrbits p.val) (g : CubicArchGroup K) =>
    if cubicSelmerEmbedding v₀ (hInv v₀) p.val o = 0 then cubicBodyOrbitTally a Z d q g o else 0
  have hm (q p o) : Measurable (H q p o) := by
    dsimp only [H]
    split
    · exact cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o
    · exact measurable_const
  have he (q : CubicAdelicClass K) :
      (∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂μ) =
        ∑' p : T, ∑' o : CubicSolubleOrbits p.val, ∫⁻ g in (F q).F, H q p o g ∂μ := by
    simp_rw [fun g => cubicSectionMass_eq a Z d hInv hs T ht hT q g v₀]
    rw [lintegral_tsum (fun p => (Measurable.tsum fun o => hm q p o).aemeasurable)]
    exact tsum_congr fun p => lintegral_tsum (fun o => (hm q p o).aemeasurable)
  change (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicSectionMass a q d Z g ∂μ) ≤ (T.card:ℝ≥0∞)*μ W
  simp_rw [he]
  rw [ENNReal.tsum_comm,show (T.card:ℝ≥0∞) * μ W = ∑' _ : T, μ W from by
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]]
  apply ENNReal.tsum_le_tsum
  intro p
  rw [ENNReal.tsum_comm]
  by_cases h : ∃ o, cubicSelmerEmbedding v₀ (hInv v₀) p.val o = 0
  · obtain ⟨o,ho⟩ := h
    rw [tsum_eq_single o]
    · obtain ⟨hn,hp,hsol⟩ := o.out.property
      have hmass := cubicShellOrbitMass hInv o.out.val hn a
        (by rw [hp]; exact (ht p.val p.property).1) hsol F _ d (cubicShellScale_pos (K:=K) Z hZ) hdet
      rw [hp] at hmass
      unfold H cubicBodyOrbitTally
      simp_rw [ite_eq_left ho]
      rw [hmass,CubicDescent.normalizedStabilizer_card v₀ (hInv v₀) _ hn,hp]
      rw [div_eq_mul_inv]
      apply mul_le_of_le_one_right'
      apply ENNReal.inv_le_one.mpr
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cubicTorsion_card_ne_zero p.val)
    · intro o' ho'
      have hz : cubicSelmerEmbedding v₀ (hInv v₀) p.val o' ≠ 0 :=
        fun h' => ho' ((cubicSelmerEmbedding v₀ (hInv v₀) p.val).injective (h'.trans ho.symm))
      simp [H,hz]
  · push Not at h
    simp [H,h]

end SelmerRank.CubicPoint
