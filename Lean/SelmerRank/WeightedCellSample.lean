import SelmerRank.WeightedRawSample
import SelmerRank.HeightShell
import SelmerRank.CellIntervalCount

set_option autoImplicit false
noncomputable section
open NumberField Set
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem exactRawShell_weighted (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (X Z : ℝ) (hZ : 0 < Z) (w : IsoClass K → ℝ) :
    letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
    2*(∑ c : ClassGroup (𝓞 K), ((∑ p ∈ exactRawSample hC (chosenContent c) X (2*Z), w (pairClass p)) -
      (∑ p ∈ exactRawSample hC (chosenContent c) X Z, w (pairClass p)))) =
      (Units.torsionOrder K:ℝ)*shellSum ((actualConductorData hC).family negative) h (fun _ E => w E) X Z := by
  let := Fintype.ofFinite (ClassGroup (𝓞 K))
  let F := (actualConductorData hC).family negative
  let T := centralSample F h correctedHeight X (2*Z)
  let U := centralSample F h correctedHeight X Z
  rw [Finset.mul_sum]
  simp_rw [mul_sub,exactRawSample_weighted hC negative h,← mul_sub]
  have hT : ∑ c : ClassGroup (𝓞 K), ∑ E ∈ T.filter (fun E => classContent E=c), w E = ∑ E ∈ T,w E := by
    exact Finset.sum_fiberwise_of_maps_to (s:=T) (fun E _ => Finset.mem_univ (classContent E)) w
  have hU : ∑ c : ClassGroup (𝓞 K), ∑ E ∈ U.filter (fun E => classContent E=c), w E = ∑ E ∈ U,w E := by
    exact Finset.sum_fiberwise_of_maps_to (s:=U) (fun E _ => Finset.mem_univ (classContent E)) w
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  change (Units.torsionOrder K:ℝ)*((∑ c : ClassGroup (𝓞 K), ∑ E ∈ T.filter (fun E => classContent E=c), w E) -
    (∑ c : ClassGroup (𝓞 K), ∑ E ∈ U.filter (fun E => classContent E=c), w E)) = _
  have hsub : U ⊆ T := by
    intro E hE
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).1,(Finset.mem_filter.mp hE).2.1,
      (Finset.mem_filter.mp hE).2.2.trans (by linarith)⟩
  have he : T \ U = T.filter (fun E => Z ≤ correctedHeight E) := by
    ext E
    simp [T,U,centralSample]
    tauto
  rw [hT,hU,← Finset.sum_sdiff hsub,he,add_sub_cancel_right]
  rfl

theorem actualCell_test_raw {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (a : IntegralContent K) (p : Pair K) (hreg : regularClass (pairClass p) = true)
    (hc : contentIdeal p = (a.val:NFFractionalIdeal K))
    (hq : ∀ v, quotientExponent hC (pairClass p) v = recordQuotient i.1 v)
    (X : ℝ) (hX : 0 < X) (l u : ℝ) (hlu : l ≤ u)
    (hi : radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 = Ico l u) :
    ind (actualCellInside R H Γ i X (pairClass p)) =
      ind (classArchSigns (pairClass p) = i.2.2.1 ∧
        recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) ∧
        classRamifiedRecord R H Γ (pairClass p) = i.2.1) *
      (ind (pairHeightAt a p*archDiscriminantRatio p < u*(X*recordQuotientNorm i.1)) -
        ind (pairHeightAt a p*archDiscriminantRatio p < l*(X*recordQuotientNorm i.1))) := by
  let E := pairClass p
  have hH := pairHeightAt_eq a 1 p (by simpa using hc)
  simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at hH
  have hD := recordQuotientNorm_pos i.1
  have he : pairHeightAt a p*archDiscriminantRatio p =
      ((actualConductorData hC).candidateNorm E:ℝ)*recordQuotientNorm i.1 := by
    rw [hH,← classArchRatio_eq]
    change correctedHeight E*classArchRatio E = _
    rw [← conductor_height_identity hC E,recordQuotientNorm_class hC i.1 E hq]
  have hr : ((actualConductorData hC).candidateNorm E:ℝ)/X =
      (pairHeightAt a p*archDiscriminantRatio p)/(X*recordQuotientNorm i.1) := by
    rw [he]
    field_simp
  rw [← ind_radial_interval _ _ _ _ _ hD hX hlu,← hr]
  unfold actualCellInside
  rw [hi]
  by_cases hs : classArchSigns (pairClass p) = i.2.2.1 <;>
    by_cases hb : recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) <;>
    by_cases hram : classRamifiedRecord R H Γ (pairClass p) = i.2.1 <;>
    simp [ind,hX,hreg,hs,hb,hram,E]

end SelmerRank
