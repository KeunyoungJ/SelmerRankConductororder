import SelmerRank.SieveResidueMass
import SelmerRank.RawCentralCount

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def coefficientIdeal (a : IntegralContent K) (k : ℕ) : NFFractionalIdeal K :=
  (a.val:NFFractionalIdeal K)^k

theorem coefficientIdeal_nonzero (a : IntegralContent K) (k : ℕ) :
    coefficientIdeal a k ≠ 0 :=
  pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property))

theorem coefficientIdeal_count (a : IntegralContent K) (k : ℕ) (v : FinitePrime K) :
    FractionalIdeal.count K v (coefficientIdeal a k) = k*contentAt a v := by
  rw [coefficientIdeal,FractionalIdeal.count_pow,contentAt]

abbrev CoefficientPair (a : IntegralContent K) :=
  (coefficientIdeal a 4 : Submodule (𝓞 K) K) × (coefficientIdeal a 6 : Submodule (𝓞 K) K)

def pairCoefficients (a : IntegralContent K) (p : Pair K)
    (h : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) : CoefficientPair a := by
  have hc := (pair_integral_iff_content p a).mpr h
  exact ⟨⟨p.val.1,by change p.val.1 ∈ coefficientIdeal a 4; simpa only [coefficientIdeal,FractionalIdeal.coeIdeal_pow] using hc.1⟩,
    ⟨p.val.2,by change p.val.2 ∈ coefficientIdeal a 6; simpa only [coefficientIdeal,FractionalIdeal.coeIdeal_pow] using hc.2⟩⟩

def coefficientLocalPair (a : IntegralContent K) (v : FinitePrime K) (p : CoefficientPair a) :
    LocalIntegers v × LocalIntegers v :=
  (fractionalLocalMap _ (coefficientIdeal_nonzero a 4) v p.1,
    fractionalLocalMap _ (coefficientIdeal_nonzero a 6) v p.2)

set_option maxHeartbeats 1500000 in
theorem coefficientLocalPair_eq (a c : IntegralContent K) (p : Pair K) (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (h' : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    coefficientLocalPair a v (pairCoefficients a p h') = prescribedLocalPair a c p v h := by
  apply Prod.ext <;> apply Subtype.ext
  · change algebraMap K (LocalField v) ((globalUniformizer v)^(-FractionalIdeal.count K v
      (coefficientIdeal a 4)) : Kˣ) * algebraMap K (LocalField v) p.val.1 =
      algebraMap K (LocalField v) (((((globalUniformizer v)^(-contentAt a v))^2)^2 : Kˣ) * p.val.1)
    rw [coefficientIdeal_count,map_mul]
    norm_num
    left
    rw [← pow_mul,← zpow_natCast,← zpow_mul]
    congr 1
    push_cast
    ring
  · change algebraMap K (LocalField v) ((globalUniformizer v)^(-FractionalIdeal.count K v
      (coefficientIdeal a 6)) : Kˣ) * algebraMap K (LocalField v) p.val.2 =
      algebraMap K (LocalField v) (((((globalUniformizer v)^(-contentAt a v))^2)^3 : Kˣ) * p.val.2)
    rw [coefficientIdeal_count,map_mul]
    norm_num
    left
    rw [← pow_mul,← zpow_natCast,← zpow_mul]
    congr 1
    push_cast
    ring

def coefficientResidueTuple (a : IntegralContent K) (S : Finset (FinitePrime K)) (n : S → ℕ)
    (p : CoefficientPair a) : ∀ v : S, LocalResiduePair v.val (n v) :=
  fun v => localPairResidue v.val (n v) (coefficientLocalPair a v.val p)

theorem coefficientResidueTuple_surjective (a : IntegralContent K) (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Function.Surjective (coefficientResidueTuple a S n) := by
  intro r
  obtain ⟨x,hx⟩ := fractionalResidueTuple_surjective (coefficientIdeal a 4) (coefficientIdeal_nonzero a 4) S n
    (fun v => (r v).1)
  obtain ⟨y,hy⟩ := fractionalResidueTuple_surjective (coefficientIdeal a 6) (coefficientIdeal_nonzero a 6) S n
    (fun v => (r v).2)
  refine ⟨(x,y),?_⟩
  funext v
  exact Prod.ext (congrFun hx v) (congrFun hy v)

theorem coefficientResidueTuple_eq_iff (a : IntegralContent K) (S : Finset (FinitePrime K)) (n : S → ℕ)
    (p q : CoefficientPair a) :
    coefficientResidueTuple a S n p = coefficientResidueTuple a S n q ↔
      p.1.val-q.1.val ∈ coefficientIdeal a 4 *
        (idealOfOrders (fun v => if hv : v ∈ S then n ⟨v,hv⟩ else 0):NFFractionalIdeal K) ∧
      p.2.val-q.2.val ∈ coefficientIdeal a 6 *
        (idealOfOrders (fun v => if hv : v ∈ S then n ⟨v,hv⟩ else 0):NFFractionalIdeal K) := by
  have he : coefficientResidueTuple a S n p = coefficientResidueTuple a S n q ↔
      fractionalResidueTuple _ (coefficientIdeal_nonzero a 4) S n p.1 =
        fractionalResidueTuple _ (coefficientIdeal_nonzero a 4) S n q.1 ∧
      fractionalResidueTuple _ (coefficientIdeal_nonzero a 6) S n p.2 =
        fractionalResidueTuple _ (coefficientIdeal_nonzero a 6) S n q.2 := by
    simp only [funext_iff,coefficientResidueTuple,Prod.ext_iff,localPairResidue,coefficientLocalPair,
      fractionalResidueTuple,fractionalLocalResidueHom,fractionalLocalResidue,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    exact forall_and
  rw [he,fractionalResidueTuple_eq_iff,fractionalResidueTuple_eq_iff]

end SelmerRank
