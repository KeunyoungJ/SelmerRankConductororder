import SelmerRank.CubicBodyVector
import SelmerRank.RepresentationPointTail
import SelmerRank.QuarticVectorWeights

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open HomogeneousDiscriminant

def cubicNormalizedPair (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) : Pair K :=
  ⟨(ternaryCubicExplicitInvariantPair.evalA f.coordinates / 6^4,
    ternaryCubicExplicitInvariantPair.evalB f.coordinates / 6^6), by
      intro h
      apply hd
      have he := ternaryCubicExplicitInvariantPair.eval_formula f.coordinates
      rw [ternaryCubicDeltaStar_eval] at he
      dsimp only at h
      field_simp at h
      linear_combination (-1/157464 : K) * he + (16/157464 : K) * h⟩

def cubicRecordPlaceWeight (a : IntegralContent K) (x : AdelicVectors K 10) (v : FinitePrime K) : ℝ :=
  cubicVectorPlaceWeight v a (x v)

def cubicFullVectorWeight (a : IntegralContent K) (x : AdelicVectors K 10) : ℝ :=
  ∏ᶠ v, cubicRecordPlaceWeight a x v

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (a : IntegralContent K)

include hInv hs in
theorem cubicRecordPlaceWeight_support (x : AdelicVectors K 10)
    (hn : ∀ v, ternaryCubicDeltaStarData.eval (x v) ≠ 0)
    (hf : {v : FinitePrime K | x v ∈ ternaryCubicDeltaStarData.deepRegion v 2}.Finite)
    (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S) :
    Function.mulSupport (cubicRecordPlaceWeight a x) ⊆ (↑(S ∪ ternaryCubicDeltaStarData.activePrimes S x) : Set (FinitePrime K)) := by
  intro v hv
  by_contra hout
  have h : v ∉ S := fun h => hout (Finset.mem_union_left _ h)
  obtain ⟨hsmall,hcontent⟩ := quarticWeightExceptionalPlaces_outside a v (fun h' => h (hS h'))
  have hν : localNatOrder v (ternaryCubicDeltaStarData.eval (x v)) ≤ 1 := by
    by_contra! he
    exact hout (Finset.mem_union_right _
      ((ternaryCubicDeltaStarData.activePrimes_mem _ x hf v).mpr
        ⟨(localResidueIdeal_iff v 2 _).mpr (.inr he),h⟩))
  exact hv (cubicVectorPlaceWeight_good v (hInv v) (hs v) a (fun he => hsmall (Or.inl he))
    hcontent _ (hn v) hν)

include hInv hs in
theorem cubicFullVectorWeight_eq_active (x : AdelicVectors K 10)
    (hn : ∀ v, ternaryCubicDeltaStarData.eval (x v) ≠ 0)
    (hf : {v : FinitePrime K | x v ∈ ternaryCubicDeltaStarData.deepRegion v 2}.Finite)
    (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S) :
    cubicFullVectorWeight a x =
      ∏ v ∈ S ∪ ternaryCubicDeltaStarData.activePrimes S x, cubicRecordPlaceWeight a x v :=
  finprod_eq_prod_of_mulSupport_subset _ (cubicRecordPlaceWeight_support hInv hs a x hn hf S hS)

variable (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)

include hInv in
theorem cubicBodyVector_place (v : FinitePrime K) :
    cubicRecordPlaceWeight a (cubicBodyVector q x) v =
      if contentOrder v (cubicNormalizedPair x.val hd) = contentAt a v ∧
        (cubicAdelicModel x.val v).HasPoint then
        1 / (Nat.card (LocalCubicAdmissible v (cubicAdelicModel x.val v)) : ℝ) else 0 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  obtain ⟨ha,hb⟩ := cubicBodyVector_invariants q x v (hInv v)
  have hc := cubicVectorContent_iff v a (cubicBodyVector q x v) (cubicNormalizedPair x.val hd)
    (by rw [ha]; simp [cubicNormalizedPair,map_ofNat]; field_simp)
    (by rw [hb]; simp [cubicNormalizedPair,map_ofNat]; field_simp)
  have hn := (cubicBodyVector_record q x hInv hd).1 v
  simp only [cubicRecordPlaceWeight,cubicVectorPlaceWeight,hn,ne_eq,not_false_eq_true,true_and,
    hc,cubicBodyVector_point,cubicBodyVector_card]

include hInv hs in
theorem cubicBodyVector_weight :
    cubicFullVectorWeight a (cubicBodyVector q x) =
      if contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) ∧
        ∀ v : FinitePrime K, (cubicAdelicModel x.val v).HasPoint then cubicAdelicLocalWeight x.val else 0 := by
  let p := cubicNormalizedPair x.val hd
  have he : contentIdeal p = (a.val : NFFractionalIdeal K) ↔
      ∀ v, contentOrder v p = contentAt a v := by
    constructor
    · intro h v
      rw [←contentIdeal_count,h]
      rfl
    · intro h
      apply fractionalIdeal_eq_of_counts (contentIdeal_ne_zero p)
        (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property))
      intro v
      rw [contentIdeal_count]
      exact h v
  change _ = if contentIdeal p = (a.val : NFFractionalIdeal K) ∧
    ∀ v, (cubicAdelicModel x.val v).HasPoint then _ else _
  simp only [he,←forall_and]
  unfold cubicFullVectorWeight
  split
  · rename_i h
    apply finprod_congr
    intro v
    rw [cubicBodyVector_place hInv a q x hd,ite_eq_left (h v)]
  · rename_i h
    obtain ⟨v,hv⟩ := not_forall.mp h
    obtain ⟨hn,hf⟩ := cubicBodyVector_record q x hInv hd
    exact finprod_eq_zero _ v ((cubicBodyVector_place hInv a q x hd v).trans (ite_eq_right hv))
      ((Finset.finite_toSet _).subset
        (cubicRecordPlaceWeight_support hInv hs a _ hn hf _ (Finset.Subset.refl _)))

end SelmerRank
