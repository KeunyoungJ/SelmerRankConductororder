import SelmerRank.DiscriminantPrimeFiber

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField NumberField.mixedEmbedding
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

def largePrimeFiber (y : Fin n→𝓞 K) (S : Finset (𝓞 K)) (M : ℝ) : Finset (𝓞 K) :=
  S.filter fun t=>∃ v : FinitePrime K, v∉D.exceptionalPlaces K ∧ M<primeNorm v ∧
    D.singular (fun i=>residueMap v (D.lineCoordinates t y i))

def largePrimeResultantSupport (y : Fin n→𝓞 K) (hy : D.integralResultant y≠0) (M : ℝ) :
    Finset (FinitePrime K) :=
  (integralPrimeSupport (D.integralResultant y) hy).filter fun v=>v∉D.exceptionalPlaces K ∧ M<primeNorm v

theorem largePrimeFiber_subset (he : 0<e) (y : Fin n→𝓞 K) (hy : D.integralResultant y≠0)
    (S : Finset (𝓞 K)) (M : ℝ) :
    D.largePrimeFiber y S M⊆(D.largePrimeResultantSupport y hy M).biUnion (fun v=>D.primeSingularFiber v y S) := by
  intro t ht
  obtain ⟨htS,v,hv,hM,htv⟩ := Finset.mem_filter.mp ht
  have ht' : t∈D.primeSingularFiber v y S := Finset.mem_filter.mpr ⟨htS,htv⟩
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr
    ⟨(integralPrimeSupport_mem _ hy v).mpr (D.primeSingularFiber_resultant_mem he v y S t ht'),hv,hM⟩,ht'⟩

theorem largePrimeResultantSupport_card (y : Fin n→𝓞 K) (hy : D.integralResultant y≠0)
    (B M : ℝ) (hB : 1≤B) (hM : 1<M) (hbox : ∀ i,y i∈integralArchBox B) :
    ((D.largePrimeResultantSupport y hy M).card:ℝ)≤
      Real.log ((integralPolynomialArchConstant (K:=K) D.resultantPolynomial*B^D.resultantPolynomial.totalDegree)^
        Module.finrank ℚ K)/Real.log M := by
  let T := D.largePrimeResultantSupport y hy M
  apply primeSetNorm_card_log_bound T M _ hM
  · exact fun v hv=>(Finset.mem_filter.mp hv).2.2.le
  · refine (primeSetNorm_le_norm_of_mem (D.integralResultant y) hy T (fun v hv=>
      (integralPrimeSupport_mem _ hy v).mp (Finset.mem_filter.mp hv).1)).trans ?_
    exact integralPolynomialNorm_bound D.resultantPolynomial B hB y hbox

theorem largePrimeFiber_card (he : 0<e) (y : Fin n→𝓞 K) (hy : D.integralResultant y≠0)
    (S : Finset (𝓞 K)) (B X M : ℝ) (hB : 0≤B) (hX : 1≤X) (hM : 1<M)
    (hbox : ∀ i,y i∈integralArchBox X) (hS : ∀ t∈S,t∈integralArchBox B) :
    ((D.largePrimeFiber y S M).card:ℝ)≤
      (Real.log ((integralPolynomialArchConstant (K:=K) D.resultantPolynomial*X^D.resultantPolynomial.totalDegree)^
        Module.finrank ℚ K)/Real.log M)*
        ((e:ℝ)*(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/M+1)) := by
  let T := D.largePrimeResultantSupport y hy M
  have hc := (Finset.card_le_card (D.largePrimeFiber_subset he y hy S M)).trans
    (Finset.card_biUnion_le (s:=T) (t:=fun v=>D.primeSingularFiber v y S))
  let C := (e:ℝ)*(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/M+1)
  have hM0 : 0<M := zero_lt_one.trans hM
  have hC : 0≤C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ v∈T,((D.primeSingularFiber v y S).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _v∈T,C := by
      apply Finset.sum_le_sum
      intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      refine (D.primeSingularFiber_card he v hh.1 y S B hB hS).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (div_le_div_of_nonneg_left (pow_nonneg hB _) hM0 hh.2.le) le_rfl
    _ = (T.card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (D.largePrimeResultantSupport_card y hy X M hX hM hbox) hC

end SelmerRank.HomogeneousDiscriminant
