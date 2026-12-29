import SelmerRank.CubicPrecisionMain
import SelmerRank.CubicSelectedRecordPrecision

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
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

def cubicLocalVectorModel (a : Fin 10 → A) : TernaryCubic (LocalField v) :=
  TernaryCubic.ofCoordinates ((LocalIntegers v).subtype ∘ a)

theorem cubicLocalVectorModel_integral (a : Fin 10 → A) :
    (cubicLocalVectorModel v a).IsLocalIntegral v := by
  intro i
  rw [cubicLocalVectorModel,TernaryCubic.coordinates_ofCoordinates]
  exact (a i).property

theorem cubicLocalVectorModel_integralCoeffs (a : Fin 10 → A)
    (ha : (cubicLocalVectorModel v a).IsLocalIntegral v) :
    (cubicLocalVectorModel v a).localIntegralCoeffs v ha = a := by
  funext i
  apply Subtype.ext
  change (cubicLocalVectorModel v a).coordinates i = (a i:LocalField v)
  rw [cubicLocalVectorModel,TernaryCubic.coordinates_ofCoordinates]
  rfl

/-- Simultaneous scaled precision for the actual projective point test,
all integral arrivals and the smooth arrivals used by the signed record. -/
theorem cubicLocalVectorModel_scaled_precision (hInv : FisherCubicDiscriminantInvariant v)
    (a b : Fin 10 → A) (ha : ternaryCubicDeltaStarData.eval a ≠ 0) (j : ℕ)
    (hj : 6*(1+localNatOrder v (ternaryCubicDeltaStarData.eval a)) ≤ j)
    (he : localVectorCongruent v a b j) :
    let f := cubicLocalVectorModel v a
    let h := cubicLocalVectorModel v b
    ternaryCubicDeltaStarData.eval b ≠ 0 ∧
      localNatOrder v (ternaryCubicDeltaStarData.eval b) = localNatOrder v (ternaryCubicDeltaStarData.eval a) ∧
      (f.HasPoint ↔ h.HasPoint) ∧ admissibleCubicCosets v f = admissibleCubicCosets v h ∧
      smoothAdmissibleCubicCosets v f = smoothAdmissibleCubicCosets v h := by
  let f := cubicLocalVectorModel v a
  let h := cubicLocalVectorModel v b
  have hf := cubicLocalVectorModel_integral v a
  have hh := cubicLocalVectorModel_integral v b
  have hfa := cubicLocalVectorModel_integralCoeffs v a hf
  have hcon := integralPolynomialValue_congruent v ternaryCubicDeltaStarData.polynomial a b j he
  have hP (x : Fin 10 → A) : integralPolynomialValue v ternaryCubicDeltaStarData.polynomial x =
      ternaryCubicDeltaStarData.eval x := by
    rw [integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map]
    rfl
  rw [hP,hP] at hcon
  obtain ⟨hb,ho⟩ := localNatOrder_eq_of_congruent v ha j (by omega) hcon
  refine ⟨hb,ho,?_⟩
  rw [ternaryCubicDeltaStar_eval] at ha hj
  obtain ⟨hc,hdisc⟩ := mul_ne_zero_iff.mp ha
  have hd : f.discriminant v ≠ 0 := by
    rw [←f.localIntegralDiscriminant_map v hf,hfa]
    exact fun hz => hdisc (Subtype.ext hz)
  have hj' : 6*(localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1) ≤ j := by
    rw [localNatOrder_mul_of_ne_zero v _ _ hc hdisc] at hj
    rw [hfa]
    omega
  have hco : f.LocalCongruent v h j := by
    intro i
    dsimp only [f,h,cubicLocalVectorModel]
    rw [TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates]
    exact he i
  exact ⟨cubicLocalSoluble_iff_of_congruent v hInv f h hf hh hd j (by omega) hco,
    admissibleCubicCosets_eq_of_congruent v hInv f h hf hh hd j hj' hco,
    smoothAdmissibleCubicCosets_eq_of_congruent v hInv f h hf hh hd j hj' hco⟩

omit v in
theorem cubic_selectedRecord_localTests (S T : Finset (FinitePrime K))
    (x y : HomogeneousDiscriminant.AdelicVectors K 10)
    (w : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant w)
    (hw : w∈S∪idealPrimeSupport (ternaryCubicDeltaStarData.selectedIdeal S x T))
    (hx : ternaryCubicDeltaStarData.eval (x w)≠0)
    (he : localVectorCongruent w (x w) (y w)
      (recordPrecisionOrder S (ternaryCubicDeltaStarData.selectedIdeal S x T) 6 w)) :
    let f := cubicLocalVectorModel w (x w)
    let h := cubicLocalVectorModel w (y w)
    (f.HasPoint ↔ h.HasPoint) ∧ admissibleCubicCosets w f = admissibleCubicCosets w h ∧
      smoothAdmissibleCubicCosets w f = smoothAdmissibleCubicCosets w h := by
  have hj := ternaryCubicDeltaStarData.selectedRecord_precision S T x 6 w hw
  exact (cubicLocalVectorModel_scaled_precision w hInv _ _ hx _ hj.ge he).2.2

end SelmerRank
