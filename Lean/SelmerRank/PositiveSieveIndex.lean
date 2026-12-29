import SelmerRank.UniformPairVolume
import SelmerRank.NegativeHaar
import SelmerRank.CellMassNormalization

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev PositiveSieveIndex (K : Type) [Field K] [NumberField K] :=
  {a : LocalExponentList K // ∀ v : a.1, 0 < a.2 v}

def positivePart (a : LocalExponentList K) : PositiveSieveIndex K :=
  ⟨⟨sieveIndexPositive a,fun v => signedPositiveOrder a v.val⟩,
    fun v => (Finset.mem_filter.mp v.property).2⟩

theorem positivePart_order (a : LocalExponentList K) (v : FinitePrime K) :
    signedPositiveOrder (positivePart a).val v = signedPositiveOrder a v := by
  by_cases hv : v ∈ sieveIndexPositive a
  · simp [positivePart,signedPositiveOrder,hv]
  · have hn : signedPositiveOrder a v = 0 := by
      by_contra hn
      have hp : v ∈ a.1 := by
        by_contra hu
        exact hn (by simp [signedPositiveOrder,hu])
      exact hv (Finset.mem_filter.mpr ⟨hp,Nat.pos_of_ne_zero hn⟩)
    change (if h : v ∈ sieveIndexPositive a then signedPositiveOrder a v else 0) = signedPositiveOrder a v
    rw [dite_eq_right hv,hn]

def signedJoin (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) : LocalExponentList K :=
  sieveIndexOf (signedPositiveOrder a.val) a.val.1 J

theorem signedJoin_positive (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) :
    sieveIndexPositive (signedJoin a J) = a.val.1 :=
  sieveIndexOf_positive _ _ _ fun v hv => by simpa [signedPositiveOrder,hv] using a.property ⟨v,hv⟩

theorem signedJoin_negative (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) (hJ : Disjoint a.val.1 J) :
    sieveIndexNegative (signedJoin a J) = J :=
  sieveIndexOf_negative _ _ _ (fun v hv => by simpa [signedPositiveOrder,hv] using a.property ⟨v,hv⟩) hJ

theorem signedJoin_order (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) (v : FinitePrime K) :
    signedPositiveOrder (signedJoin a J) v = signedPositiveOrder a.val v := by
  by_cases hv : v ∈ a.val.1
  · simp [signedJoin,sieveIndexOf,signedPositiveOrder,hv]
  · by_cases hJ : v ∈ J <;> simp [signedJoin,sieveIndexOf,signedPositiveOrder,hv,hJ]

theorem positivePart_join (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) :
    positivePart (signedJoin a J) = a := by
  apply Subtype.ext
  apply sieveIndex_ext _ _ (signedJoin_positive a J)
  intro v w he
  change signedPositiveOrder (signedJoin a J) v.val = a.val.2 w
  rw [signedJoin_order,he]
  simp [signedPositiveOrder,w.property]

theorem signedJoin_parts (a : LocalExponentList K) :
    signedJoin (positivePart a) (sieveIndexNegative a) = a := by
  apply sieveIndex_ext _ _ (sieveIndex_union a)
  intro v w he
  change (if v.val ∈ sieveIndexPositive a then signedPositiveOrder (positivePart a).val v.val else 0) = a.2 w
  rw [positivePart_order,he]
  by_cases hw : w.val ∈ sieveIndexPositive a
  · simp [hw,signedPositiveOrder,w.property]
  · have hzero : a.2 w = 0 := by
      by_contra h
      apply hw
      exact Finset.mem_filter.mpr ⟨w.property,by simpa [signedPositiveOrder,w.property] using Nat.pos_of_ne_zero h⟩
    simp [hw,hzero]

def signedSieveSplit : LocalExponentList K ≃
    Σ a : PositiveSieveIndex K, {J : Finset (FinitePrime K) // Disjoint a.val.1 J} where
  toFun a := ⟨positivePart a,⟨sieveIndexNegative a,sieveIndex_disjoint a⟩⟩
  invFun a := signedJoin a.1 a.2.val
  left_inv := signedJoin_parts
  right_inv := by
    rintro ⟨a,J,hJ⟩
    have he := positivePart_join a J
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change Disjoint (positivePart (signedJoin a J)).val.1 x ↔ Disjoint a.val.1 x
      rw [he])).mpr
    exact signedJoin_negative a J hJ

def positiveHaarCoeff (hC : LocalConductorInput K) (a : PositiveSieveIndex K) : ℝ :=
  ∏ v : a.val.1, localDensity hC v.val (a.val.2 v)

def positiveQuotientNorm (a : PositiveSieveIndex K) : ℝ :=
  excessNorm (signedPositiveIdeal a.val)

theorem signedJoin_norm (a : PositiveSieveIndex K) (J : Finset (FinitePrime K)) :
    excessNorm (signedPositiveIdeal (signedJoin a J)) = positiveQuotientNorm a := by
  unfold positiveQuotientNorm signedPositiveIdeal
  congr 1
  apply Subtype.ext
  change idealOfOrders (signedPositiveOrder (signedJoin a J)) = idealOfOrders (signedPositiveOrder a.val)
  rw [funext (signedJoin_order a J)]

theorem signedJoin_coefficient (hC : LocalConductorInput K) (a : PositiveSieveIndex K)
    (J : Finset (FinitePrime K)) (hJ : Disjoint a.val.1 J) :
    signedHaarCoefficient hC 0 (signedJoin a J) = positiveHaarCoeff hC a*negativeHaar hC a.val.1 J := by
  rw [signedHaarCoefficient,positiveHaarCoeff,negativeHaar,ite_eq_left hJ]
  let f : FinitePrime K → ℝ := fun v => signedHaarLocal hC 0 v (signedPositiveOrder a.val v)
  change (∏ v ∈ (a.val.1∪J).attach, signedHaarLocal hC 0 v.val
    (if v.val ∈ a.val.1 then signedPositiveOrder a.val v.val else 0)) = _
  have hfun (v : FinitePrime K) : signedHaarLocal hC 0 v
      (if v ∈ a.val.1 then signedPositiveOrder a.val v else 0) = f v := by
    by_cases hv : v ∈ a.val.1 <;> simp [f,hv,signedPositiveOrder]
  simp_rw [hfun]
  rw [Finset.prod_attach _ f,Finset.prod_union hJ,← Finset.prod_attach a.val.1 f,
    ← Finset.prod_neg]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp [f,signedPositiveOrder,v.property,signedHaarLocal,(a.property v).ne',
      weightedLocalDensity]
  · apply Finset.prod_congr rfl
    intro v hv
    have hn : v ∉ a.val.1 := fun h => Finset.disjoint_left.mp hJ h hv
    simp [f,signedPositiveOrder,hn,signedHaarLocal]

end SelmerRank
