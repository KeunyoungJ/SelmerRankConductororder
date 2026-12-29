import SelmerRank.PairResidueTuple
import SelmerRank.SieveReindex

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveResiduePrecision (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K) (v : i.1) : ℕ :=
  sievePrecision hC hS hP v.val (i.2 v)

abbrev SieveResidueTuple (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K) :=
  ∀ v : i.1, LocalResiduePair v.val (sieveResiduePrecision hC hS hP i v)

def sieveResidueTuples (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K) :
    Finset (SieveResidueTuple hC hS hP i) :=
  Finset.pi Finset.univ (fun v : i.1 => sieveLocalResidues hC hS hP v.val (i.2 v)) |>.map
    ⟨fun f v => f v (Finset.mem_univ v),fun f g h => by funext v hv; exact congrFun h v⟩

theorem mem_sieveResidueTuples (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K)
    (r : SieveResidueTuple hC hS hP i) :
    r ∈ sieveResidueTuples hC hS hP i ↔
      ∀ v : i.1, r v ∈ sieveLocalResidues hC hS hP v.val (i.2 v) := by
  unfold sieveResidueTuples
  constructor
  · rintro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp h
    intro v
    exact Finset.mem_pi.mp hf v (Finset.mem_univ v)
  · intro h
    refine Finset.mem_map.mpr ⟨fun v _ => r v,Finset.mem_pi.mpr (fun v _ => h v),rfl⟩

theorem sieveModulus_norm_exact (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K) :
    excessNorm (sieveModulus hC hS hP i) =
      ∏ v : i.1, primeNorm v.val^(sieveResiduePrecision hC hS hP i v) := by
  unfold excessNorm sieveModulus integralIdealOfOrders
  rw [idealOfOrders_norm _ (sieveModulusOrder_cofinite hC hS hP i),
    orderProduct_eq_prod _ i.1 (by intro v hv; simp [sieveModulusOrder,hv]),← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro v _
  rw [show sieveModulusOrder hC hS hP i v.val = sieveResiduePrecision hC hS hP i v from by
    simp [sieveModulusOrder,sieveResiduePrecision,v.property],zpow_natCast]

theorem sieveResidueTuples_card (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (i : LocalExponentList K) :
    ((sieveResidueTuples hC hS hP i).card:ℝ) =
      (excessNorm (sieveModulus hC hS hP i))^2 * signedSieveWeight hC 0 i := by
  rw [sieveResidueTuples,Finset.card_map,Finset.card_pi,Nat.cast_prod]
  simp_rw [sieveLocalResidues_card hC hS hP]
  rw [sieveModulus_norm_exact,← Finset.prod_pow,Finset.prod_mul_distrib]
  unfold signedSieveWeight weightedSignedLocal
  simp only [zero_mul,Real.rpow_zero,one_mul,sieveResiduePrecision]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [← pow_mul,mul_comm]

theorem sievePositiveNorm_index (hC : LocalConductorInput K) (E : IsoClass K)
    (c : IntegralContent K) (i : LocalExponentList K) (hi : sieveIndexCompatible hC E c i) :
    sievePositiveNorm hC E (sieveIndexPositive i) = excessNorm (signedPositiveIdeal i) := by
  unfold excessNorm signedPositiveIdeal integralIdealOfOrders
  rw [idealOfOrders_norm _ (signedOrders_cofinite i).1,
    orderProduct_eq_prod _ (sieveIndexPositive i) (by
      intro v hv
      by_cases h : v ∈ i.1
      · have hh : ¬ (0 < signedPositiveOrder i v) := fun hh => hv (Finset.mem_filter.mpr ⟨h,hh⟩)
        have hz : signedPositiveOrder i v = 0 := by omega
        simp [hz]
      · simp [signedPositiveOrder,h])]
  unfold sievePositiveNorm
  apply Finset.prod_congr rfl
  intro v hv
  have hmem := Finset.mem_filter.mp hv
  let w : i.1 := ⟨v,hmem.1⟩
  have he : signedPositiveOrder i v = i.2 w := by simp [signedPositiveOrder,w,hmem.1]
  have hpos : 0 < i.2 w := he ▸ hmem.2
  have hh := hi w
  rw [ite_eq_right hpos.ne'] at hh
  rw [he,← hh.2,zpow_natCast]

theorem sieveResidueTuples_compatible (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a c : IntegralContent K) (p : Pair K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (hp : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) (i : LocalExponentList K) :
    coefficientResidueTuple a i.1 (sieveResiduePrecision hC hS hP i) (pairCoefficients a p hp) ∈
      sieveResidueTuples hC hS hP i ↔ sieveIndexCompatible hC (pairClass p) c i := by
  rw [mem_sieveResidueTuples,sieveIndexCompatible_local hC a c p h]
  apply forall_congr'
  intro v
  change localPairResidue v.val _ (coefficientLocalPair a v.val (pairCoefficients a p hp)) ∈ _ ↔ _
  rw [coefficientLocalPair_eq a c p v.val h hp]
  change prescribedLocalPair a c p v.val h ∈
    (localPairResidue v.val (sievePrecision hC hS hP v.val (i.2 v))) ⁻¹'
      ↑(sieveLocalResidues hC hS hP v.val (i.2 v)) ↔ _
  rw [sieveLocalResidues_preimage]
  by_cases hz : i.2 v = 0 <;> simp [sieveLocalTest,hz]

end SelmerRank
