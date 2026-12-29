import SelmerRank.HigherConductorCut
import SelmerRank.CubicCellRecord

/-! Joint local cell labels for both higher representations. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (a : IntegralContent K)

def cellLabelAccept (v : FinitePrime K) (c : ℕ) (l : ConductorLabel (n:=n) v c) : Prop :=
  ∃ (x : Fin (n+1) → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v),
    D.eval x ≠ 0 ∧ conductorPair I b a v x p ∧
      localNatOrder v (D.eval x) = l.1 ∧
      localVectorResidue v (n+1) (c*(1+l.1)) x = l.2 ∧ p ∈ cellLocalEvent R H Γ i.1 i.2.1 v

def cellLabelsAccept (c : ℕ) (l : Labels K (n+1) c) : Prop :=
  twistSpecialPrimes H Γ ⊆ i.1.1 ∧
    ∀ v : l.1, cellLabelAccept I b R H Γ i a v.val c (l.2 v)

def cellWeight (c : ℕ) (l : Labels K (n+1) c) : ℝ :=
  ind (cellLabelsAccept I b R H Γ i a c l)

theorem cellWeight_abs (c : ℕ) (l : Labels K (n+1) c) :
    |cellWeight I b R H Γ i a c l| ≤ 1 := by
  unfold cellWeight ind
  split <;> norm_num

variable (c : ℕ) (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c)
include hb hc in
theorem cellLabelAccept_iff (hi : twistSpecialPrimes H Γ ⊆ i.1.1)
    (v : FinitePrime K) {x : Fin (n+1) → LocalIntegers v} {p : LocalIntegers v × LocalIntegers v}
    (hx : D.eval x ≠ 0) (hp : p ∈ localGoodPair v)
    (he : conductorPair I b a v x p) :
    cellLabelAccept I b R H Γ i a v c (conductorLabel D v c x) ↔
      p ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
  refine ⟨?_,fun h => ⟨x,p,hx,he,rfl,rfl,h⟩⟩
  rintro ⟨y,q,_,hq,_,hr,h⟩
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (D.eval x))) :=
    fun j => Ideal.Quotient.eq.mp (congrFun hr.symm j)
  have h1 : 1 ≤ c := le_trans (by decide : 1 ≤ 6) ((CubicPoint.cubicCellPrecision_ge R H Γ i hR).trans hc)
  have hν := conductorPair_order I b hb a v he hx hp
  have hpq : localPairCongruent v c p q := by
    apply conductorPair_congruent I b hb a v he hq _ _ _ hxy
    rw [Nat.mul_add c 1,Nat.mul_one]
    apply Nat.add_le_add_left
    exact (show 6 * (localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat) ≤
      localNatOrder v (D.eval x) by omega).trans
        (Nat.le_mul_of_pos_left _ h1)
  rw [CubicPoint.cubicCellPrecision,dite_eq_left hi] at hc
  exact ((quarticCellLocalEvent_uniform R H Γ i hR hi).choose_spec v p q
    (localPairCongruent_mono ((le_max_right _ _).trans hc) hpq)).mpr h


variable (S : Finset (FinitePrime K)) (hS : i.1.1 ⊆ S)
include hb hc hS in
theorem cellLabelsAccept_full (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : ∀ v, conductorPair I b a v (y v) (p v)) :
    cellLabelsAccept I b R H Γ i a c (labels D c y (S ∪ D.activePrimes S y)) ↔ p ∈ cellFiniteEvent R H Γ i := by
  let J := S ∪ D.activePrimes S y
  have hsel (hi : twistSpecialPrimes H Γ ⊆ i.1.1) (v : J) :=
    cellLabelAccept_iff I b hb R H Γ i hR a c hc hi v.val (hy.1 v.val) (hp v.val) (he v.val)
  constructor
  · rintro ⟨hi,h⟩ v _
    by_cases hv : v ∈ J
    · exact (hsel hi ⟨v,hv⟩).mp (h ⟨v,hv⟩)
    have hS' : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
    have hdisc : localNatOrder v (D.eval (y v)) < 2 := by
      by_contra! h
      exact hv (Finset.mem_union_right _ ((D.activePrimes_mem S y hy.2 v).mpr
        ⟨(localResidueIdeal_iff v 2 _).mpr (.inr h),hS'⟩))
    have hν := conductorPair_order I b hb a v (he v) (hy.1 v) (hp v)
    rw [cellLocalEvent_outside R H Γ i hi v (fun ht => hS' (hS ht))]
    change localDiscriminant v (p v) ∉ localResidueIdeal v 2
    rw [localResidueIdeal_iff,not_or,not_le]
    exact ⟨localDisc_nonzero v (p v) (hp v).2,by omega⟩
  · intro h
    have hi := cellFiniteEvent_special_subset R H Γ i h
    exact ⟨hi,fun v => (hsel hi v).mpr (h v.val (mem_univ _))⟩

include hb hc hS in
theorem cellWeight_full (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : ∀ v, conductorPair I b a v (y v) (p v)) :
    cellWeight I b R H Γ i a c (labels D c y (S ∪ D.activePrimes S y)) = ind (p ∈ cellFiniteEvent R H Γ i) := by
  rw [cellWeight,cellLabelsAccept_full I b hb R H Γ i hR a c hc S hS y hy p hp he]


def cellTest (X : ℝ) (l : Labels K (n+1) c) (p : ArchPair K) : ℝ :=
  if quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,p),0) then
    cellWeight I b R H Γ i a c l else 0

include hb hc hS in
theorem cellTest_exact (X : ℝ) (hX : 0 < X) (p : Pair K)
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) (hr : regularClass (pairClass p) = true)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (he : ∀ v, conductorPair I b a v (x v) (quarticExactContentLocalPair a p ha v)) :
    cellTest I b R H Γ i a c X (labels D c x (S ∪ D.activePrimes S x)) (archPairOf p) =
      ind (actualCellInside R H Γ i X (pairClass p)) := by
  let r := quarticExactContentLocalPair a p ha
  obtain ⟨j,hj,_⟩ := quarticExactContentLocalPair_index hC a p ha
  have hp := ((quotientIndexEvent_iff hC j r).mp hj).1
  rw [cellTest,cellWeight_full I b hb R H Γ i hR a c hc S hS x hx r hp he,
    ←quarticCellCutGraph_rational R H Γ i a p ha hr X hX]
  by_cases hg : quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0)
  · simp [hg,r]
  · simp [hg,ind]

end SelmerRank.HigherRecord
