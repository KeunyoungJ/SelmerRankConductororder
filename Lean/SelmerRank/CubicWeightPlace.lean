import SelmerRank.CubicWeightDepth
import SelmerRank.CubicCartanUnique
import SelmerRank.CubicResidueLowDisc

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

/-- Since (A_*,B_*)=(6⁴ A,6⁶ B), exact content of the unscaled
short pair is tested by increasing the two valuations by 4v(6),6v(6). -/
def cubicVectorContent (a : IntegralContent K) (x : Fin 10 → A) : Prop :=
  let m := localNatOrder v 6 + (contentAt a v).toNat
  ternaryCubicExplicitInvariantPair.localVectorDepth v m x ∧
    ¬ternaryCubicExplicitInvariantPair.localVectorDepth v (m+1) x

def cubicVectorPlaceWeight (a : IntegralContent K) (x : Fin 10 → A) : ℝ :=
  let f := cubicLocalVectorModel v x
  if ternaryCubicDeltaStarData.eval x ≠ 0 ∧ cubicVectorContent v a x ∧ f.HasPoint then
    1 / Nat.card (admissibleCubicCosets v f) else 0

theorem cubicVectorPlaceWeight_mem_Icc (a : IntegralContent K) (x : Fin 10 → A) :
    cubicVectorPlaceWeight v a x ∈ Set.Icc (0:ℝ) 1 := by
  unfold cubicVectorPlaceWeight
  dsimp only
  split_ifs
  · constructor
    · positivity
    · by_cases h : Nat.card (admissibleCubicCosets v (cubicLocalVectorModel v x)) = 0
      · simp [h]
      · have hc : 1 ≤ (Nat.card (admissibleCubicCosets v (cubicLocalVectorModel v x)) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero h
        exact (div_le_one (by positivity)).mpr hc
  · exact ⟨le_rfl,zero_le_one⟩

theorem cubicVectorPlaceWeight_scaled_precision (hInv : FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) (x y : Fin 10 → A) (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (j : ℕ) (hj : 6*(1+localNatOrder v (ternaryCubicDeltaStarData.eval x)) ≤ j)
    (he : localVectorCongruent v x y j) :
    ternaryCubicDeltaStarData.eval y ≠ 0 ∧
      localNatOrder v (ternaryCubicDeltaStarData.eval y) = localNatOrder v (ternaryCubicDeltaStarData.eval x) ∧
      cubicVectorPlaceWeight v a x = cubicVectorPlaceWeight v a y := by
  obtain ⟨hy,ho,hpt,hcos,_⟩ := cubicLocalVectorModel_scaled_precision v hInv x y hx j hj he
  have hdep (m : ℕ) := ternaryCubicExplicitInvariantPair.localVectorDepth_congruent v m x y
    hx hy ho j (by omega) he
  have hc : cubicVectorContent v a x ↔ cubicVectorContent v a y := by
    simp only [cubicVectorContent,hdep]
  refine ⟨hy,ho,?_⟩
  simp only [cubicVectorPlaceWeight,hx,hy,ne_eq,not_false_eq_true,true_and,hpt,hc,hcos]

omit v in
theorem cubicVectorPlaceWeight_selectedRecord (a : IntegralContent K) (S T : Finset (FinitePrime K))
    (x y : HomogeneousDiscriminant.AdelicVectors K 10)
    (w : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant w)
    (hw : w∈S∪idealPrimeSupport (ternaryCubicDeltaStarData.selectedIdeal S x T))
    (hx : ternaryCubicDeltaStarData.eval (x w)≠0)
    (he : localVectorCongruent w (x w) (y w)
      (recordPrecisionOrder S (ternaryCubicDeltaStarData.selectedIdeal S x T) 6 w)) :
    cubicVectorPlaceWeight w a (x w) = cubicVectorPlaceWeight w a (y w) :=
  (cubicVectorPlaceWeight_scaled_precision w hInv a _ _ hx _
    (ternaryCubicDeltaStarData.selectedRecord_precision S T x 6 w hw).ge he).2.2

theorem cubicVectorPlaceWeight_good (hInv : FisherCubicDiscriminantInvariant v)
    (hs : FisherSillsCubicSmoothPoint (LocalResidue v)) (a : IntegralContent K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (ha : contentAt a v = 0) (x : Fin 10 → A)
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (hν : localNatOrder v (ternaryCubicDeltaStarData.eval x) ≤ 1) :
    cubicVectorPlaceWeight v a x = 1 := by
  have h6 : localNatOrder v 6 = 0 := by
    by_contra hn
    have hh := (localResidueIdeal_iff v 1 6).mpr (Or.inr (by omega))
    rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff,map_ofNat] at hh
    exact hv ((residue_nat_eq_zero_iff v 6).mp hh)
  have hc : cubicVectorContent v a x := by
    simp only [cubicVectorContent,h6,ha,Int.toNat_zero,zero_add]
    refine ⟨?_,?_⟩
    · simp [IntegralInvariantDiscriminant.localVectorDepth,localResidueIdeal_iff]
    · intro hh
      have h := ternaryCubicExplicitInvariantPair.localVectorDepth_order v 1 x hx hh
      omega
  let f := cubicLocalVectorModel v x
  have hf := cubicLocalVectorModel_integral v x
  have hpt : f.HasPoint := cubicLocalSoluble_scaled_low_disc v hs hv x hx hν
  have he : cubicVectorPlaceWeight v a x = 1 / (Nat.card (admissibleCubicCosets v f) : ℝ) :=
    ite_eq_left ⟨hx,hc,hpt⟩
  have hfa := cubicLocalVectorModel_integralCoeffs v x hf
  rw [ternaryCubicDeltaStar_eval] at hx hν
  obtain ⟨hconst,hdisc⟩ := mul_ne_zero_iff.mp hx
  have hd : f.discriminant v ≠ 0 := by
    rw [←f.localIntegralDiscriminant_map v hf,hfa]
    exact fun hz => hdisc (Subtype.ext hz)
  have ho : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ 1 := by
    rw [localNatOrder_mul_of_ne_zero v _ _ hconst hdisc] at hν
    rw [hfa]
    omega
  rw [he,admissibleCubicCosets_low_disc_card v hInv f hf hd ho,Nat.cast_one,div_one]

end SelmerRank
