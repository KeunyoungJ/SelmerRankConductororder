import SelmerRank.RawPairRegion
import SelmerRank.CentralIncrements

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem regular_pairClass_iff (p : Pair K) :
    regularClass (pairClass p) = true ↔ p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 := by
  refine ⟨?_,fun h => pair_regular p h.1 h.2⟩
  intro h
  have he := (regularClass_out (pairClass p)).mp h
  obtain ⟨u,hu⟩ := scale_eq_twistPair (Quotient.exact (Quotient.out_eq (pairClass p)).symm)
  rw [hu] at he
  exact ⟨fun hz => he.1 (by simp [twistPair,hz]),fun hz => he.2 (by simp [twistPair,hz])⟩

def exactRawSample (hC : LocalConductorInput K) (a : IntegralContent K) (X Z : ℝ) : Finset (Pair K) :=
  (rawPairs a Z).filter (fun p => contentIdeal p = (a.val:NFFractionalIdeal K) ∧
    ((actualConductorData hC).candidateNorm (pairClass p):ℝ) < X)

theorem exactRawSample_mem (hC : LocalConductorInput K) (a : IntegralContent K) (X Z : ℝ) (p : Pair K) :
    p ∈ exactRawSample hC a X Z ↔ p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
      contentIdeal p = (a.val:NFFractionalIdeal K) ∧ correctedHeight (pairClass p) < Z ∧
      ((actualConductorData hC).candidateNorm (pairClass p):ℝ) < X := by
  rw [exactRawSample,Finset.mem_filter,mem_rawPairs]
  constructor
  · rintro ⟨⟨ha,hb,hr,_,hH⟩,hc,hN⟩
    have he := pairHeightAt_eq a 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    exact ⟨ha,hb,hr,hc,he ▸ hH,hN⟩
  · rintro ⟨ha,hb,hr,hc,hH,hN⟩
    have he := pairHeightAt_eq a 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    exact ⟨⟨ha,hb,hr,hc.le,he.symm ▸ hH⟩,hc,hN⟩

theorem exactRawSample_classContent (c : ClassGroup (𝓞 K)) (p : Pair K)
    (hp : contentIdeal p = ((chosenContent c).val:NFFractionalIdeal K)) :
    classContent (pairClass p) = c := by
  change ClassGroup.mk K (Units.mk0 (contentIdeal p) (contentIdeal_ne_zero p)) = c
  have he : Units.mk0 (contentIdeal p) (contentIdeal_ne_zero p) = FractionalIdeal.mk0 K (chosenContent c) := by
    apply Units.ext
    exact hp
  rw [he,ClassGroup.mk_mk0,chosenContent_class]

theorem exactRawSample_image (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) :
    (exactRawSample hC (chosenContent c) X Z).image pairClass =
      (centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).filter
        (fun E => classContent E = c) := by
  ext E
  rw [Finset.mem_image,Finset.mem_filter,centralSample,Finset.mem_filter]
  change (∃ p ∈ exactRawSample hC (chosenContent c) X Z, pairClass p = E) ↔
    ((E ∈ sample _ h X ∧ regularClass E = true ∧ correctedHeight E < Z) ∧ classContent E = c)
  have hsample : E ∈ sample ((actualConductorData hC).family negative) h X ↔
      ((actualConductorData hC).candidateNorm E:ℝ) < X := Set.Finite.mem_toFinset _
  rw [hsample]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨ha,hb,_,hc,hH,hN⟩ := (exactRawSample_mem _ _ _ _ _).mp hp
    exact ⟨⟨hN,pair_regular p ha hb,hH⟩,exactRawSample_classContent c p hc⟩
  · rintro ⟨⟨hN,hreg,hH⟩,hc⟩
    obtain ⟨p,hp,hc',hr⟩ := classContent_region E
    change pairClass p = E at hp
    have ⟨ha,hb⟩ := (regular_pairClass_iff p).mp (hp.symm ▸ hreg)
    refine ⟨p,(exactRawSample_mem _ _ _ _ _).mpr ⟨ha,hb,hr,?_,hp.symm ▸ hH,hp.symm ▸ hN⟩,hp⟩
    rwa [hc] at hc'

theorem exactRawSample_fiber_card (hC : LocalConductorInput K) (a : IntegralContent K)
    (X Z : ℝ) (E : IsoClass K) (hE : E ∈ (exactRawSample hC a X Z).image pairClass) :
    2*((exactRawSample hC a X Z).filter (fun p => pairClass p = E)).card = Units.torsionOrder K := by
  obtain ⟨p,hp,hpE⟩ := Finset.mem_image.mp hE
  obtain ⟨ha,hb,hr,hc,hH,hN⟩ := (exactRawSample_mem _ _ _ _ _).mp hp
  have he : (exactRawSample hC a X Z).filter (fun p => pairClass p = E) = torsionPairs p := by
    ext q
    rw [Finset.mem_filter,exactRawSample_mem,torsionPairs_spec p hr q]
    constructor
    · rintro ⟨⟨_,_,hqr,hqc,_,_⟩,hqE⟩
      exact ⟨Quotient.exact (hpE.trans hqE.symm),hc.trans hqc.symm,hqr⟩
    · rintro ⟨hscale,hqc,hqr⟩
      have hqE : pairClass q = E := (Quotient.sound hscale).symm.trans hpE
      have ⟨hqa,hqb⟩ := (regular_pairClass_iff q).mp (hqE.symm ▸ hpE ▸ pair_regular p ha hb)
      exact ⟨⟨hqa,hqb,hqr,hqc.symm.trans hc,(hqE.trans hpE.symm).symm ▸ hH,
        (hqE.trans hpE.symm).symm ▸ hN⟩,hqE⟩
  rw [he]
  exact torsionPairs_card p ha hb

theorem exactRawSample_card (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) :
    2*(exactRawSample hC (chosenContent c) X Z).card =
      Units.torsionOrder K *
      ((centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).filter
        (fun E => classContent E = c)).card := by
  rw [← exactRawSample_image hC negative h c X Z]
  let T := exactRawSample hC (chosenContent c) X Z
  let U := T.image pairClass
  change 2*T.card = Units.torsionOrder K * U.card
  rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := U) (f := pairClass) (fun p hp => Finset.mem_image_of_mem _ hp),
    Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun E hE => exactRawSample_fiber_card hC _ _ _ E hE),
    Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem exactRawSample_sieve_sum (hC : LocalConductorInput K) (a : IntegralContent K) (X Z : ℝ) :
    ((exactRawSample hC a X Z).card:ℝ) =
      ∑ p ∈ rawPairs a Z, pairSieveSum hC (pairClass p) (excessContent a p)
        (fun I => ind (pairHeightAt a p*archDiscriminantRatio p < X*sievePositiveNorm hC (pairClass p) I)) := by
  unfold exactRawSample
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have h := (mem_rawPairs a Z p).mp hp
  rw [rawPairSieve_conductor_exact hC a _ p (excessContent_spec a p h.2.2.2.1),
    excessContent_one_iff a p h.2.2.2.1]
  simp [ind]

end SelmerRank
