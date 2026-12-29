import SelmerRank.CubicBodyHaar

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
    (Ω : (P × (Fin 10 → mixedSpace K)) × D → Prop) (u : CubicBodyLabels K c → ℝ)
    (t : CubicBodyLabels K c → P) (q : CubicAdelicClass K)

def cubicBodyTruncated (Y : ℝ) (x : CubicBodyPoint q) : ℝ :=
  ternaryCubicDeltaStarData.truncatedWeight S Y
    (signedRecordWeight S (cubicRecordPlaceWeight a) (cubicBodyAux c Ω u t (cubicMixedCoeffs x.val)))
    (cubicBodyVector q x)

def cubicRecordWindow (p : P) : Set (Fin 10 → mixedSpace K) :=
  {y | ∃ d, Ω ((p,y),d)}

/-- A finite set of rational points containing all the relevant windows suffices
for the signed count. No solubility filter is imposed on a truncated summand. -/
theorem cubicBodyTruncated_sum (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hc : 6 ≤ c) (Y : ℝ) (A : Finset (CubicBodyPoint q))
    (hd : ∀ x ∈ A, ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (hA : ∀ x : CubicBodyPoint q, ∀ l : CubicBodyLabels K c, ∀ d, Ω ((t l,cubicMixedCoeffs x.val),d) → x ∈ A) :
    ∑ x ∈ A, cubicBodyTruncated a S c Ω u t q Y x =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : CubicRecordCylinders S I c,
        cubicRecordCoefficient a S I c u z *
          (Nat.card (cubicResidueArchPointSet q (CubicRecordPlaces S I) (cubicRecordOrders S I c) z.2
            (cubicRecordWindow Ω (cubicRecordParameter S I c t z))) : ℝ) := by
  let L : ∀ I, Fintype (CubicRecordCylinders S I c) :=
    fun I => @Fintype.ofFinite _ (cubicRecordCylinders_finite S I c)
  let R (I : NonzeroIntegralIdeal K) (z : CubicRecordCylinders S I c) (x : CubicBodyPoint q) :=
    cubicRecordPointTerm a S c Ω u t (cubicMixedCoeffs x.val) (cubicBodyVector q x) I z
  have he (x : CubicBodyPoint q) (hx : x ∈ A) :
      cubicBodyTruncated a S c Ω u t q Y x =
        ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ z, R I z x := by
    rw [cubicBodyTruncated,cubicRecordPointTerm_expansion a S c Ω u t _ hInv hc _
      (cubicBodyVector_record q x hInv (hd x hx))]
    simp_rw [finsum_eq_sum_of_fintype]
    rfl
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [finsum_eq_sum_of_fintype,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let p := cubicRecordParameter S I c t z
  let B := A.filter fun x => cubicRecordResidue S I c (cubicBodyVector q x) = z.2 ∧
    ∃ d, Ω ((p,cubicMixedCoeffs x.val),d)
  let C := cubicResidueArchPointSet q (CubicRecordPlaces S I) (cubicRecordOrders S I c) z.2
    (cubicRecordWindow Ω p)
  have hC : (↑(B.image Subtype.val) : Set (TernaryCubic K)) = C := by
    ext f
    simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_filter,B,C,cubicResidueArchPointSet,
      cubicRecordWindow,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x,⟨_,hr,hx⟩,rfl⟩
      exact ⟨x.property,hr,hx⟩
    · rintro ⟨hf,hr,d,hx⟩
      exact ⟨⟨f,hf⟩,⟨hA ⟨f,hf⟩ (cubicBodyLabels c (cubicRecordLift S I c z.2) (S ∪ z.1.val)) d hx,hr,d,hx⟩,rfl⟩
  have hcard : Nat.card C = B.card := by
    rw [←hC,Nat.card_coe_set_eq,Set.ncard_coe_finset,Finset.card_image_of_injective _ Subtype.val_injective]
  change ∑ x ∈ A, R I z x = _ * (Nat.card C : ℝ)
  rw [hcard,mul_comm]
  unfold R cubicRecordPointTerm
  rw [←Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul]


def cubicBodyFull (x : CubicBodyPoint q) : ℝ :=
  let y := cubicBodyVector q x
  cubicFullVectorWeight a y * cubicBodyAux c Ω u t (cubicMixedCoeffs x.val) y
    (S ∪ ternaryCubicDeltaStarData.activePrimes S y)

theorem cubicBodyPoint_error (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hS : quarticWeightExceptionalPlaces a ⊆ S) (hu : ∀ l, |u l| ≤ 1)
    (Y : ℝ) (x : CubicBodyPoint q) (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0) :
    let y := cubicBodyVector q x
    let A := ternaryCubicDeltaStarData.activePrimes S y
    let e := cubicBodyFull a S c Ω u t q x - cubicBodyTruncated a S c Ω u t q Y x
    |e| ≤ (3:ℝ)^A.card ∧
      (((ternaryCubicDeltaStarData.selectedIdeal S y A).val.absNorm:ℝ) ≤ Y → e = 0) := by
  let y := cubicBodyVector q x
  let D := ternaryCubicDeltaStarData
  let Ψ := cubicBodyAux c Ω u t (cubicMixedCoeffs x.val)
  let w := signedRecordWeight S (cubicRecordPlaceWeight a) Ψ
  have h : D.weightError S Y w y =
      ENNReal.ofReal |cubicBodyFull a S c Ω u t q x - cubicBodyTruncated a S c Ω u t q Y x| := by
    unfold weightError cubicBodyFull cubicBodyTruncated
    have he := cubicBodyVector_signed hInv hs a q x hd S hS Ψ
    dsimp only at he ⊢
    rw [cubicBodyVector_weight hInv hs a q x hd]
    unfold w y Ψ
    rw [he]
  dsimp only
  constructor
  · have hb := D.weightError_le_three_pow S Y w
      (signedRecordWeight_abs S _ _ (cubicRecordPlaceWeight_abs a)
        (cubicBodyAux_abs c Ω u hu t (cubicMixedCoeffs x.val))) y
    rw [h] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  · intro hy
    have hz := D.weightError_of_small S Y w y hy
    rw [h,ENNReal.ofReal_eq_zero] at hz
    exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

end SelmerRank.CubicPoint
