import SelmerRank.IntegralPolynomialPrimeSupport

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

def integralResultant (y : Fin n→𝓞 K) : 𝓞 K :=
  MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) y D.resultantPolynomial

def residueMap (v : FinitePrime K) : 𝓞 K→+*LocalResidue v :=
  (localResidueFieldEquiv v).toRingHom.comp (Ideal.Quotient.mk v.asIdeal)

theorem residueMap_eq_zero (v : FinitePrime K) (a : 𝓞 K) :
    residueMap v a=0 ↔ a∈v.asIdeal := by
  unfold residueMap
  change localResidueFieldEquiv v (Ideal.Quotient.mk v.asIdeal a)=0 ↔ _
  rw [map_eq_zero_iff _ (localResidueFieldEquiv v).injective,Ideal.Quotient.eq_zero_iff_mem]

def lineCoordinates (t : 𝓞 K) (y : Fin n→𝓞 K) : Fin (n+1)→𝓞 K :=
  fun i=>D.directionAt (𝓞 K) i*t+Fin.cons (α:=fun _=>𝓞 K) 0 y i

omit [NumberField K] in
theorem lineCoordinates_zero (t : 𝓞 K) (y : Fin n→𝓞 K) :
    D.lineCoordinates t y 0=t := by simp [lineCoordinates,D.directionAt_zero]

omit [NumberField K] in
theorem lineCoordinates_transverse (t : 𝓞 K) (y : Fin n→𝓞 K) :
    D.transverse (D.lineCoordinates t y)=y := by
  funext i
  change D.directionAt (𝓞 K) i.succ*t+y i-D.directionAt (𝓞 K) i.succ*(D.lineCoordinates t y 0)=y i
  rw [D.lineCoordinates_zero]
  ring

theorem lineCoordinates_map (v : FinitePrime K) (t : 𝓞 K) (y : Fin n→𝓞 K) :
    (fun i=>residueMap v (D.lineCoordinates t y i))=
      fun i=>D.directionAt (LocalResidue v) i*residueMap v t+
        Fin.cons (α:=fun _=>LocalResidue v) 0 (fun j=>residueMap v (y j)) i := by
  funext i
  unfold lineCoordinates
  rw [map_add,map_mul,D.directionAt_map]
  congr 1
  cases i using Fin.cases
  · exact map_zero _
  · rfl

def primeSingularFiber (v : FinitePrime K) (y : Fin n→𝓞 K) (S : Finset (𝓞 K)) : Finset (𝓞 K) :=
  S.filter fun t=>D.singular (fun i=>residueMap v (D.lineCoordinates t y i))

theorem primeSingularFiber_root (v : FinitePrime K) (y : Fin n→𝓞 K) (S : Finset (𝓞 K))
    (t : 𝓞 K) (ht : t∈D.primeSingularFiber v y S) :
    (D.line (Fin.cons 0 (fun j=>residueMap v (y j)))).eval (residueMap v t)=0 := by
  have h := (Finset.mem_filter.mp ht).2
  change D.eval (fun i=>residueMap v (D.lineCoordinates t y i))=0 ∧ _ at h
  rw [D.lineCoordinates_map] at h
  exact (D.line_eval _ _).trans h.1

theorem primeSingularFiber_resultant_mem (he : 0<e)
    (v : FinitePrime K) (y : Fin n→𝓞 K) (S : Finset (𝓞 K)) (t : 𝓞 K)
    (ht : t∈D.primeSingularFiber v y S) : D.integralResultant y∈v.asIdeal := by
  have h := (Finset.mem_filter.mp ht).2
  have ht' : D.transverse (fun i=>residueMap v (D.lineCoordinates t y i))=fun i=>residueMap v (y i) := by
    funext i
    change residueMap v (D.lineCoordinates t y i.succ)-D.directionAt (LocalResidue v) i.succ*
      residueMap v (D.lineCoordinates t y 0)=residueMap v (y i)
    rw [← D.directionAt_map (residueMap v),← map_mul,← map_sub]
    change residueMap v (D.transverse (D.lineCoordinates t y) i)=_
    rw [D.lineCoordinates_transverse]
  have hh := D.transverse_resultant_zero he _ h
  rw [ht',MvPolynomial.eval_map] at hh
  apply (residueMap_eq_zero v _).mp
  unfold integralResultant
  rw [MvPolynomial.hom_eval₂,show (residueMap v).comp (Int.castRingHom (𝓞 K))=Int.castRingHom (LocalResidue v) from Subsingleton.elim _ _]
  exact hh

theorem primeSingularFiber_card (he : 0<e) (v : FinitePrime K) (hv : v∉D.exceptionalPlaces K)
    (y : Fin n→𝓞 K) (S : Finset (𝓞 K)) (B : ℝ) (hB : 0≤B)
    (hS : ∀ t∈S,t∈integralArchBox B) :
    ((D.primeSingularFiber v y S).card:ℝ)≤
      (e:ℝ)*(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/primeNorm v+1) := by
  let P := D.line (Fin.cons 0 (fun j=>residueMap v (y j)))
  have hd : P.natDegree=e := ((D.line_top _).degree_leading ((D.exceptionalPlaces_iff v).mp hv).1).1
  have hn : P≠0 := ne_zero_of_natDegree_gt (n:=0) (hd.symm ▸ he)
  let roots := P.roots.toFinset
  let T := fun r : LocalResidue v=>S.filter (fun t=>residueMap v t=r)
  have hsub : D.primeSingularFiber v y S⊆roots.biUnion T := by
    intro t ht
    refine Finset.mem_biUnion.mpr ⟨residueMap v t,?_,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,rfl⟩⟩
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn]
    exact D.primeSingularFiber_root v y S t ht
  have hT (r : LocalResidue v) :
      ((T r).card:ℝ)≤(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/primeNorm v+1) := by
    apply integralPrimeResidue_packing v _ B hB
    · exact fun t ht=>hS t (Finset.mem_filter.mp ht).1
    · intro t ht s hs
      apply (residueMap_eq_zero v _).mp
      rw [map_sub,(Finset.mem_filter.mp ht).2,(Finset.mem_filter.mp hs).2,sub_self]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le (s:=roots) (t:=T))
  calc
    _ ≤ ∑ r∈roots,((T r).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _r∈roots,(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/primeNorm v+1) :=
      Finset.sum_le_sum fun r _=>hT r
    _ = (roots.card:ℝ)*((3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/primeNorm v+1)) := by simp
    _ ≤ (e:ℝ)*((3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/primeNorm v+1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hd))
        (mul_nonneg (by positivity) (add_nonneg (div_nonneg (pow_nonneg hB _) (primeNorm_pos v).le) zero_le_one))
    _ = _ := by ring

end SelmerRank.HomogeneousDiscriminant
