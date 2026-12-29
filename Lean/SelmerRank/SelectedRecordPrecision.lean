import SelmerRank.RecordModulusPrecision
import SelmerRank.RepresentationSignedTail
import SelmerRank.QuadricSmoothPrecision
import SelmerRank.ActualBadCosetProducts
import SelmerRank.RepresentationPairPrecision

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem recordModulus_multiplicity (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (v : FinitePrime K) :
    idealPrimeMultiplicity (recordModulus S I c) v=recordPrecisionOrder S I c v :=
  idealPrimeMultiplicity_ofOrders _ (recordPrecisionOrder_cofinite S I c) _

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

theorem selectedRecord_precision (S T : Finset (FinitePrime K)) (x : AdelicVectors K (n+1))
    (c : ℕ) (v : FinitePrime K)
    (hv : v∈S∪idealPrimeSupport (D.selectedIdeal S x T)) :
    recordPrecisionOrder S (D.selectedIdeal S x T) c v=
      c*(1+localNatOrder v (D.eval (x v))) := by
  have hn : v∈S∪T := by
    rcases Finset.mem_union.mp hv with hs | hs
    · exact Finset.mem_union_left _ hs
    · by_contra h
      have hm := (mem_idealPrimeSupport _ _).mp hs
      rw [D.selectedMultiplicity,selectedOrder,ite_eq_right h] at hm
      exact hm rfl
  rw [recordPrecisionOrder,ite_eq_left hv,D.selectedMultiplicity,selectedOrder,ite_eq_left hn]

/-- At each selected place the exact discriminant order and full
residue vector are fixed by the actual record modulus. -/
theorem selectedRecord_localLabels (S T : Finset (FinitePrime K))
    (x y : AdelicVectors K (n+1)) (c : ℕ) (hc : 0<c) (v : FinitePrime K)
    (hv : v∈S∪idealPrimeSupport (D.selectedIdeal S x T))
    (hx : D.eval (x v)≠0)
    (he : localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v)) :
    D.eval (y v)≠0 ∧ localNatOrder v (D.eval (y v))=localNatOrder v (D.eval (x v)) ∧
      (IsLocalRing.residue (LocalIntegers v) ∘ y v)=IsLocalRing.residue (LocalIntegers v) ∘ x v := by
  let j := recordPrecisionOrder S (D.selectedIdeal S x T) c v
  have hj : localNatOrder v (D.eval (x v))<j := by
    rw [show j=_ from D.selectedRecord_precision S T x c v hv]
    nlinarith
  have hcon := integralPolynomialValue_congruent v D.polynomial (x v) (y v) j he
  have hP (a : Fin (n+1)→LocalIntegers v) : integralPolynomialValue v D.polynomial a=D.eval a := by
    rw [integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map]
    rfl
  rw [hP,hP] at hcon
  obtain ⟨hy,ho⟩ := localNatOrder_eq_of_congruent v hx j hj hcon
  refine ⟨hy,ho,?_⟩
  funext i
  change IsLocalRing.residue (LocalIntegers v) (y v i)=IsLocalRing.residue (LocalIntegers v) (x v i)
  apply Eq.symm
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
  exact localResidueIdeal_mono v (show 1≤j by omega) (he i)

end HomogeneousDiscriminant

/-- The same actual record modulus controls both the full level-four
admissible coset set and its smooth arrival subset. -/
theorem quadric_selectedRecord_cosets (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ c : ℕ,0<c ∧∀ (S T : Finset (FinitePrime K)) (x y : HomogeneousDiscriminant.AdelicVectors K 20)
      (v : FinitePrime K),
      v∈S∪idealPrimeSupport (quadricDeltaStarData.selectedIdeal S x T) →
      quadricDeltaStarData.eval (x v)≠0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) c v) →
      admissibleQuadricCosets v (x v)=admissibleQuadricCosets v (y v) ∧
      smoothAdmissibleQuadricCosets v (x v)=smoothAdmissibleQuadricCosets v (y v) := by
  obtain ⟨C,hC,hfull⟩ := admissibleQuadricCosets_eq_of_congruent (K:=K) hs
  obtain ⟨C',hC',hsmooth⟩ := smoothAdmissibleQuadricCosets_eq_of_congruent (K:=K) hs
  let c := max C C'
  refine ⟨c,hC.trans_le (le_max_left _ _),?_⟩
  intro S T x y v hv hx he
  rw [quadricDeltaStarData_eval,←quadricIntegralPolynomialValue_eq_disc v] at hx
  have ⟨hconst,hx'⟩ := mul_ne_zero_iff.mp hx
  have horder : quadricDiscriminantOrder v (x v)≤localNatOrder v (quadricDeltaStarData.eval (x v)) := by
    rw [quadricDeltaStarData_eval,←quadricIntegralPolynomialValue_eq_disc v,
      localNatOrder_mul_of_ne_zero v _ _ hconst hx']
    unfold quadricDiscriminantOrder
    omega
  have hj : c*(quadricDiscriminantOrder v (x v)+1)≤
      recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) c v := by
    rw [quadricDeltaStarData.selectedRecord_precision S T x c v hv]
    exact Nat.mul_le_mul_left c (by omega)
  exact ⟨hfull v (x v) (y v) hx' _ ((Nat.mul_le_mul_right _ (le_max_left C C')).trans hj) he,
    hsmooth v (x v) (y v) hx' _ ((Nat.mul_le_mul_right _ (le_max_right C C')).trans hj) he⟩

end SelmerRank
