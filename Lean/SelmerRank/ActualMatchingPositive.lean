import SelmerRank.CellLocalReplacement
import SelmerRank.RadialPositive

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1500000 in
theorem actualTwistCells_positive_witness {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (hG : GoodRamifiedReductionInput K)
    (hKT : KramerTunnellGoodInput R) :
    ∃ Γ : FiniteTwistGroup K, ∃ i : CellIndex H Γ, 0 < (actualTwistCells R H hR Γ).mass i ∧
      (∃ d, (actualTwistCells R H hR Γ).flags i d = (true,false)) ∧
      (∃ d, (actualTwistCells R H hR Γ).flags i d = (true,true)) := by
  let hS := localRootStability_conductor R hR
  obtain ⟨v,hv⟩ := tamePrime_exists K
  let D := squareClass (globalUniformizer v)
  let Γ := twoTwistGroup D
  let d : Γ.val := ⟨D,twoTwistGroup_generator D⟩
  let u := squareClassRepresentative d.val
  have hodd : ¬ (2:ℤ) ∣ ordPrime K v u := representative_odd_uniformizer v
  have hr : v ∈ ramifiedPlaces H u := (mem_ramifiedPlaces H u v).mpr ((H.tame_ramified v u hv).mpr hodd)
  have hspecial : v ∈ twistSpecialPrimes H Γ := ramified_subset_twistSpecialPrimes H Γ d hr
  obtain ⟨i,hi⟩ := positive_cell_exists R H hR Γ
  rw [limitCell_mass_product R H hR Γ] at hi
  have hshape := (ENNReal.mul_pos_iff.mp (ENNReal.mul_pos_iff.mp hi).1.bot_lt).2
  have hprod : 0 < ∏' w : FinitePrime K, localWeightedProbability hC (5/6) w (cellLocalEvent R H Γ i.1 i.2.1 w) :=
    (ENNReal.mul_pos_iff.mp hi).2.bot_lt
  let f := fun w : FinitePrime K => localWeightedProbability hC (5/6) w (cellLocalEvent R H Γ i.1 i.2.1 w)
  have hle (w : FinitePrime K) : f w ≤ 1 := by
    let := localWeightedProbability_isProbability hC hS (s:=5/6) (by norm_num) (by norm_num) w
    unfold f
    exact (measure_mono (μ:=localWeightedProbability hC (5/6) w) (subset_univ _)).trans_eq measure_univ
  have hfv : 0 < f v := by
    apply hprod.trans_le
    change (∏' w, f w) ≤ f v
    rw [ENNReal.tprod_eq_iInf_prod hle]
    calc
      _ ≤ ∏ w ∈ ({v}:Finset (FinitePrime K)), f w := iInf_le _ {v}
      _ = _ := by simp
  obtain ⟨q,hq⟩ : (cellLocalEvent R H Γ i.1 i.2.1 v).Nonempty := nonempty_of_measure_ne_zero hfv.ne'
  have hva : v ∈ i.1.1 := by
    apply (recordValue_support i.1 v).mp
    have hh := hq.2.1
    rw [localRecordAt,ite_eq_left (Or.inl hspecial)] at hh
    rw [← hh]
    simp
  let target := 1+recordRatioBit H Γ i.1 i.2.1 i.2.2.1 d + rootDatumRatio (i.2.1 d ⟨v,hr⟩)
  obtain ⟨A,hAm,hApos,hA⟩ := localOppositeSignCylinders R H hS hG hKT (5/6) v u hodd hv target
  obtain ⟨p,hp,hpPos⟩ := positive_signature_fiber R H Γ v A hApos
  let a := replaceDiscRecord i.1 v (localDiscConductorData hC v p)
  let l : Γ.val → RootTestDatum := fun e => localRootTestData R v (squareClassRepresentative e.val) p
  let b := replaceRamifiedRecord H Γ i.2.1 v l
  have hnew : 0 < localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ a b v) := by
    apply hpPos.trans_le
    apply measure_mono
    intro z hz
    exact cellLocalEvent_replace_self R H Γ i.1 i.2.1 v hva hspecial p z
      ⟨(hA z hz.1).1.1,(hA z hz.1).1.2.1⟩ hz.2
  let g := fun w : FinitePrime K => localWeightedProbability hC (5/6) w (cellLocalEvent R H Γ a b w)
  have hgle (w) : g w ≤ 1 := by
    let := localWeightedProbability_isProbability hC hS (s:=5/6) (by norm_num) (by norm_num) w
    unfold g
    exact (measure_mono (μ:=localWeightedProbability hC (5/6) w) (subset_univ _)).trans_eq measure_univ
  have hg : 0 < ∏' w, g w := tprod_positive_replace f g v hle hgle hprod hnew (fun w hw => by
    unfold g f a b
    rw [cellLocalEvent_replace_other R H Γ i.1 i.2.1 v w _ _ hw])
  obtain ⟨j,hj⟩ := radialRecord_all_admissible H Γ b
  let i' : CellIndex H Γ := (a,b,i.2.2.1,j,fun _ => true)
  have hmass : 0 < twistLimitLaw hC (limitCell R H Γ i') := by
    rw [limitCell_mass_product R H hR Γ]
    change 0 < conductorCoordinateLaw (radialRecordEvent H Γ b j (fun _ => true)) *
      weightedShapeLaw K {p | archSigns p = i.2.2.1} * ∏' w, g w
    rw [hj]
    exact ENNReal.mul_pos (ENNReal.mul_pos (radialRecord_mass_pos j).ne' hshape.ne').ne' hg.ne'
  have hbit : recordRatioBit H Γ a b i.2.2.1 d = 1 := by
    unfold a b
    rw [recordRatioBit_replace H Γ i.1 i.2.1 i.2.2.1 d v hr]
    have hh : rootDatumRatio (l d) = target := (hA p hp).2
    rw [hh]
    dsimp [target]
    ring_nf
    rw [show (2:ZMod 2)=0 by decide,mul_zero,mul_zero,add_zero,add_zero]
  let := twistLimitLaw_probability hC hS
  refine ⟨Γ,i',ENNReal.toReal_pos hmass.ne' (measure_ne_top _ _),?_,?_⟩
  · let e : Γ.val := ⟨1,Γ.val.one_mem⟩
    refine ⟨e,?_⟩
    change actualCellFlags H Γ i' e = (true,false)
    unfold actualCellFlags
    change (true,decide (recordRatioBit H Γ a b i.2.2.1 e = 1)) = _
    rw [recordRatioBit_identity H Γ a b i.2.2.1 e rfl]
    decide
  · refine ⟨d,?_⟩
    change actualCellFlags H Γ i' d = (true,true)
    unfold actualCellFlags
    change (true,decide (recordRatioBit H Γ a b i.2.2.1 d = 1)) = _
    rw [hbit]
    decide

theorem actualTwistCells_positive {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (hG : GoodRamifiedReductionInput K)
    (hKT : KramerTunnellGoodInput R) :
    ∃ Γ : FiniteTwistGroup K, (0:ℝ) < (actualTwistCells R H hR Γ).κ := by
  obtain ⟨Γ,i,hi,h₀,h₁⟩ := actualTwistCells_positive_witness R H hR hG hKT
  exact ⟨Γ,(actualTwistCells R H hR Γ).positive hi h₀ h₁⟩

end SelmerRank
