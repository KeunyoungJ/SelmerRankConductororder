import SelmerRank.IntegralIdealBoxPacking

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev IdealResidueTuple (I : NonzeroIntegralIdeal K) :=
  ∀ v : idealPrimeSupport I, LocalIntegers v.val ⧸ localResidueIdeal v.val (idealPrimeMultiplicity I v.val)

def integralIdealResidueTuple (I : NonzeroIntegralIdeal K) (a : 𝓞 K) : IdealResidueTuple I :=
  fun v=>residueQuotientMap v.val (idealPrimeMultiplicity I v.val) a

theorem integralIdealResidueTuple_surjective (I : NonzeroIntegralIdeal K) :
    Function.Surjective (integralIdealResidueTuple I) := by
  intro x
  obtain ⟨a,ha⟩ := finiteResidueCRT (idealPrimeSupport I) (fun v=>idealPrimeMultiplicity I v.val) x
  exact ⟨a,funext ha⟩

theorem ideal_mem_iff_primePower (I : NonzeroIntegralIdeal K) (a : 𝓞 K) :
    a∈I.val ↔ ∀ v∈idealPrimeSupport I,a∈v.asIdeal^idealPrimeMultiplicity I v := by
  have he : I.val=∏ v∈idealPrimeSupport I,v.asIdeal^idealPrimeMultiplicity I v := by
    rw [← idealOfOrders_eq_prod _ _ (fun v hv=>by simpa using hv)]
    exact (Ideal.finprod_heightOneSpectrum_factorization I.property).symm
  rw [he,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
  · intro v hv w hw hne
    exact (Ideal.isCoprime_of_isMaximal (fun h=>hne (HeightOneSpectrum.ext h))).pow

theorem integralIdealResidueTuple_eq_iff (I : NonzeroIntegralIdeal K) (a b : 𝓞 K) :
    integralIdealResidueTuple I a=integralIdealResidueTuple I b ↔ a-b∈I.val := by
  rw [funext_iff,ideal_mem_iff_primePower]
  constructor
  · intro h v hv
    have hz : (residueQuotientMap v (idealPrimeMultiplicity I v)) (a-b)=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (h ⟨v,hv⟩)
    have hm := RingHom.mem_ker.mpr hz
    rwa [residueQuotientMap_ker] at hm
  · intro h v
    have hm := h v.val v.property
    rw [← residueQuotientMap_ker] at hm
    have hz := RingHom.mem_ker.mp hm
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

def idealVectorResidue (I : NonzeroIntegralIdeal K) (d : ℕ) (x : Fin d→𝓞 K) :
    ∀ v : idealPrimeSupport I,Fin d→LocalIntegers v.val ⧸ localResidueIdeal v.val (idealPrimeMultiplicity I v.val) :=
  fun v i=>integralIdealResidueTuple I (x i) v

theorem idealVectorResidue_surjective (I : NonzeroIntegralIdeal K) (d : ℕ) :
    Function.Surjective (idealVectorResidue I d) := by
  intro a
  choose x hx using fun i=>integralIdealResidueTuple_surjective I (fun v=>a v i)
  refine ⟨x,?_⟩
  funext v i
  exact congrFun (hx i) v

theorem idealVectorResidue_eq_iff (I : NonzeroIntegralIdeal K) (d : ℕ) (x y : Fin d→𝓞 K) :
    idealVectorResidue I d x=idealVectorResidue I d y ↔ ∀ i,x i-y i∈I.val := by
  simp only [← integralIdealResidueTuple_eq_iff,funext_iff,idealVectorResidue]
  exact forall_comm

end SelmerRank
