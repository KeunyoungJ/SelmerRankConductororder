import SelmerRank.HigherPotentialThreeModel
import SelmerRank.HigherPotentialWild
import SelmerRank.HigherSwanWildGroup
import SelmerRank.HigherSwanThree

/-! A rational point of order two rules out a nontrivial first ramification
group at residue characteristic three. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
variable (W : WeierstrassCurve (LocalField v))
local notation "L" => localDivisionField v W

theorem potential_three_swan (hv : residueCharacteristic v = 3)
    (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) : IsLocalSwan v W 0 := by
  apply local_swan_unramified v W hW
  intro σ hσ
  by_contra hn
  have hc := local_three_no_fixed v W hW hv 1 (by decide) ⟨σ,hσ,hn⟩
  obtain ⟨P,hP,h₂⟩ := potential_three_torsion v W hv hW h
  let f := Affine.Point.map (W':=W.toAffine) (Algebra.ofId F L)
  have he : f P ∈ localFixedTorsion v W 1 := by
    constructor
    · rw [auxiliaryPrime,ite_eq_right (by omega)]
      exact (map_nsmul f 2 P).symm.trans ((congrArg f h₂).trans (map_zero f))
    · intro τ _
      exact Affine.Point.map_baseChange (W':=W.toAffine) τ.toAlgHom P
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  have hz := hs.elim (⟨f P,he⟩ : localFixedTorsion v W 1) ⟨0,(localFixedSubgroup v W 1).zero_mem⟩
  exact hP (Affine.Point.map_injective (W':=W.toAffine) (Algebra.ofId F L) (congrArg Subtype.val hz))

theorem potential_three_exponent (hC : LocalConductorInput K) (hv : residueCharacteristic v = 3)
    (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) (hmin : W.IsMinimal A) :
    ∃ n : ℤ, (n = 0 ∨ n = 1) ∧ w (-W.c₆/W.c₄) = WithZero.exp (-n) ∧
      (localConductorExponent v hC W : ℤ) = 1+n := by
  let := hmin
  obtain ⟨n,h₄,_,hr,he⟩ := local_potential_orders v W hW h
  have hn := potential_three_minimal v W hv hW h hmin n hr
  refine ⟨n,hn,hr,?_⟩
  have h₀ : w W.Δ < 1 := by
    apply he.trans_le
    rw [←WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  have hg := (localConductorExponent_spec v hC W hW).1.2 1 (by rw [one_smul]; exact hmin)
  rw [one_smul] at hg
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction (W:=W) A with g|m|a
  · exact (h₀.ne ((localValuation_eq_one_iff v _).mpr g.goodReduction)).elim
  · have hit := (localValuation_eq_one_iff v _).mpr m.multiplicativeReduction
    rw [h₄,←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at hit
    rw [hg.2.1 m]
    omega
  · have hit : w W.c₄ ≠ 1 := fun ht => a.additiveReduction.ne ((localValuation_eq_one_iff v _).mp ht)
    rw [h₄,←WithZero.exp_zero] at hit
    have hn' : n = 1 := hn.resolve_left (fun h' => hit (by rw [h',mul_zero]))
    obtain ⟨s,hs,he'⟩ := hg.2.2 a
    rw [he',hs.unique v (potential_three_swan v W hv hW h),hn']
    norm_num


theorem potential_three_conductor (hC : LocalConductorInput K) (hv : residueCharacteristic v = 3)
    (V : WeierstrassCurve F) (h₁ : W.IsMinimal A) (h₂ : V.IsMinimal A)
    (hW : W.Δ ≠ 0) (hV : V.Δ ≠ 0)
    (h : 1 < w (W.c₄^3/W.Δ)) (h' : 1 < w (V.c₄^3/V.Δ))
    (he : ∃ u : F, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) :
    localConductorExponent v hC W = localConductorExponent v hC V := by
  obtain ⟨n,hn,ha,hf⟩ := potential_three_exponent v W hC hv hW h h₁
  obtain ⟨m,hm,hb,hg⟩ := potential_three_exponent v V hC hv hV h' h₂
  obtain ⟨u,hu,hq⟩ := he
  rw [hq,map_mul,map_pow,ha,←WithZero.exp_log ((w).ne_zero_iff.mpr hu),
    ←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at hb
  omega

def PotentialTwoInput (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K), residueCharacteristic v = 2 →
    ∀ (W V : WeierstrassCurve (LocalField v)), W.IsMinimal (LocalIntegers v) →
      V.IsMinimal (LocalIntegers v) → W.Δ ≠ 0 → V.Δ ≠ 0 →
      1 < localValuation v (W.c₄^3/W.Δ) → 1 < localValuation v (V.c₄^3/V.Δ) →
      (W.HasAdditiveReduction (LocalIntegers v) ∨ V.HasAdditiveReduction (LocalIntegers v)) →
      (∃ u : LocalField v, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) →
      localConductorExponent v hC W = localConductorExponent v hC V

theorem potential_wild_of_two (hC : LocalConductorInput K) (H : PotentialTwoInput hC) :
    WildPotentialInput hC := by
  intro v hv W V h₁ h₂ hW hV h h' ha he
  have hp := residueCharacteristic_prime v
  have ht : residueCharacteristic v = 2 ∨ residueCharacteristic v = 3 := by
    interval_cases ht : residueCharacteristic v <;> simp_all <;> norm_num at hp
  rcases ht with ht|ht
  · exact H v ht W V h₁ h₂ hW hV h h' ha he
  exact potential_three_conductor v W hC ht V h₁ h₂ hW hV h h' he

end SelmerRank.HigherRecord
