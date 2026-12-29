import SelmerRank.ActualPairHaarIntegral
import SelmerRank.CellPairVolume

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cellFiniteEvent {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) : Set (FiniteLocalSpace K) :=
  Set.univ.pi (cellLocalEvent R H Γ i.1 i.2.1)

def cellArchEvent (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (X Z : ℝ) : Set (ArchPair K) :=
  {p | archDomain p ∧ archPairHeight p < Z ∧ archSigns p = i.2.2.1 ∧
    archPairHeight p*archRatio p/(X*recordQuotientNorm i.1) ∈
      radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2}

theorem cellArchEvent_eq (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (X Z : ℝ) (hX : 0 < X) :
    cellArchEvent H Γ i X Z =
      archSignedCut Z ((cellRadialEndpoints H Γ i).2*(X*recordQuotientNorm i.1)) i.2.2.1 \
      archSignedCut Z ((cellRadialEndpoints H Γ i).1*(X*recordQuotientNorm i.1)) i.2.2.1 := by
  have hD := mul_pos hX (recordQuotientNorm_pos i.1)
  ext p
  simp only [cellArchEvent,mem_ofPred_eq,(cellRadialEndpoints_spec H Γ i).2.2.2,mem_Ico,
    le_div_iff₀ hD,div_lt_iff₀ hD,archSignedCut,archConductorCut,Set.mem_sdiff,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨hd,hH,hs,hl,hu⟩
    exact ⟨⟨⟨hd,hH,hu⟩,hs⟩,fun ht => (not_lt_of_ge hl) ht.1.2.2⟩
  · rintro ⟨⟨⟨hd,hH,hu⟩,hs⟩,hn⟩
    refine ⟨hd,hH,hs,?_,hu⟩
    by_contra! ht
    exact hn ⟨⟨hd,hH,ht⟩,hs⟩

theorem cellFiniteEvent_mass {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    (rawPairHaarLaw K).real (cellFiniteEvent R H Γ i) = cellUnweightedMass R H Γ i := by
  let := finitePrime_countable (K:=K)
  rw [Measure.real_def,rawPairHaarLaw,cellFiniteEvent,
    Measure.infinitePi_pi_univ _ (cellLocalEvent_measurable R H hR Γ _ _),cellUnweightedMass]

theorem cellFiniteEvent_special_subset {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) {x : FiniteLocalSpace K}
    (hx : x ∈ cellFiniteEvent R H Γ i) : twistSpecialPrimes H Γ ⊆ i.1.1 := by
  intro v hv
  have hr := (hx v (mem_univ _)).2.1
  by_contra hn
  simp [localRecordAt,hv,recordValue,hn] at hr

theorem cellFiniteEvent_quotient_norm {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) {x : FiniteLocalSpace K}
    (hx : x ∈ cellFiniteEvent R H Γ i) :
    orderProduct (fun v => (localQuotientVector hC x v:ℤ)) = recordQuotientNorm i.1 := by
  have hh (v : FinitePrime K) : localQuotientVector hC x v = recordQuotient i.1 v :=
    (cellLocalEvent_quotient R H Γ i.1 i.2.1 v (x v) (hx v (mem_univ _)) (cellFiniteEvent_special_subset R H Γ i hx)).2.2
  simp_rw [hh]
  rw [orderProduct_eq_prod _ i.1.1 (by intro v hv; simp [recordQuotient,hv])]
  unfold recordQuotientNorm
  simp_rw [zpow_natCast]

theorem cellPairVolume_product_measure {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
    cellPairVolume R H Γ i X Z =
      (volume.prod (rawPairHaarLaw K)).real (cellArchEvent H Γ i X Z ×ˢ cellFiniteEvent R H Γ i)/baseCovolume K := by
  rw [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def,
    cellFiniteEvent_mass R H hR Γ i]
  let e := cellRadialEndpoints H Γ i
  rw [cellArchEvent_eq H Γ i X Z hX]
  unfold cellPairVolume
  dsimp only
  by_cases hv : twistSpecialPrimes H Γ ⊆ i.1.1 ∧ e.1 ≤ e.2
  · rw [ite_eq_left hv]
    have hsub : archSignedCut Z (e.1*(X*recordQuotientNorm i.1)) i.2.2.1 ⊆
        archSignedCut Z (e.2*(X*recordQuotientNorm i.1)) i.2.2.1 := by
      intro p hp
      exact ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.trans_le
        (mul_le_mul_of_nonneg_right hv.2 (mul_nonneg hX.le (recordQuotientNorm_pos i.1).le))⟩,hp.2⟩
    rw [measureReal_sdiff hsub (archSignedCut_measurable _ _ _) (ne_top_of_le_ne_top
      (archConductorCut_finite _ _ hZ).ne (measure_mono inter_subset_left))]
    ring
  · rw [ite_eq_right hv]
    by_cases hs : twistSpecialPrimes H Γ ⊆ i.1.1
    · have hle : e.2 ≤ e.1 := le_of_lt (lt_of_not_ge fun h => hv ⟨hs,h⟩)
      have hsub : archSignedCut Z (e.2*(X*recordQuotientNorm i.1)) i.2.2.1 ⊆
          archSignedCut Z (e.1*(X*recordQuotientNorm i.1)) i.2.2.1 := by
        intro p hp
        exact ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.trans_le
          (mul_le_mul_of_nonneg_right hle (mul_nonneg hX.le (recordQuotientNorm_pos i.1).le))⟩,hp.2⟩
      rw [sdiff_eq_empty.mpr hsub,measureReal_empty,zero_mul,zero_div]
    · have hz : cellFiniteEvent R H Γ i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hs (cellFiniteEvent_special_subset R H Γ i hx)
      rw [← cellFiniteEvent_mass R H hR Γ i,hz,measureReal_empty,mul_zero,zero_div]

end SelmerRank
