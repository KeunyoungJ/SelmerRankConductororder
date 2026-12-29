import SelmerRank.HigherRetainedWeight
import SelmerRank.HigherRecordCylinders
import SelmerRank.HigherLocalPrecision

/-! Actual residue precision for a signed record and for each of
its contributing subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (I : NonzeroIntegralIdeal K) (c : ℕ)

def agrees (x y : AdelicVectors K (n+1)) :=
  ∀ v ∈ places S I, localVectorCongruent v (x v) (y v) (recordPrecisionOrder S I c v)

theorem selected_transfer (hc : 0 < c) (x y : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0) (hfinx : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite)
    (hfin : {v : FinitePrime K | y v ∈ D.deepRegion v 2}.Finite)
    (h : agrees S I c x y) (hs : selected D S I x) :
    selected D S I y := by
  let T := idealPrimeSupport I \ S
  have he (v : FinitePrime K) (hv : v ∈ places S I) :
      D.eval (y v) ≠ 0 ∧ localNatOrder v (D.eval (y v)) = localNatOrder v (D.eval (x v)) := by
    have h' := h v hv
    rw [←hs.2] at hv h'
    have z := D.selectedRecord_localLabels S T x y c hc v hv (hnz v) h'
    exact ⟨z.1,z.2.1⟩
  constructor
  · intro v hv
    obtain ⟨hI,hS⟩ := Finset.mem_sdiff.mp hv
    have hv' := (he v (Finset.mem_union_right _ hI))
    have hx : x v ∈ D.deepRegion v 2 := ((D.activePrimes_mem S x hfinx v).mp (hs.1 hv)).1
    have hν := ((localResidueIdeal_iff v _ _).mp hx).resolve_left (hnz v)
    refine (D.activePrimes_mem S y hfin v).mpr ⟨?_,hS⟩
    exact (localResidueIdeal_iff v _ _).mpr (Or.inr (by rw [hv'.2]; exact hν))
  · apply Eq.trans _ hs.2
    apply Subtype.ext
    exact congrArg idealOfOrders (funext fun v => by
      unfold selectedOrder
      split
      · rename_i hv
        have h' : v ∈ places S I := by
          rcases Finset.mem_union.mp hv with hs|ht
          · exact Finset.mem_union_left _ hs
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp ht).1
        exact (he v h').2
      · rfl)


theorem record_event_transfer (hc : 0 < c) (x y : AdelicVectors K (n+1))
    (h : agrees S I c x y) (hx : x ∈ D.recordEvent S I) :
    y ∈ D.recordEvent S I := by
  intro v hv
  have hx' := hx v hv
  let k := idealPrimeMultiplicity I v
  change y v ∈ D.recordRegion S v k
  change x v ∈ D.recordRegion S v k at hx'
  by_cases hν : v ∈ S ∨ 2 ≤ k
  · rw [recordRegion,ite_eq_left hν] at hx' ⊢
    have he := integralPolynomialValue_congruent v D.polynomial (x v) (y v)
      (recordPrecisionOrder S I c v) (h v (Finset.mem_union_right _ hv))
    rw [integralPolynomialValue,integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map,
      MvPolynomial.eval₂_eq_eval_map] at he
    have h' : k ≤ recordPrecisionOrder S I c v := by
      rw [recordPrecisionOrder,ite_eq_left (Finset.mem_union_right S hv)]
      exact le_trans (by unfold k; omega) (Nat.le_mul_of_pos_left _ hc)
    change D.eval (y v) ∈ localResidueIdeal v k
    change D.eval (x v) - D.eval (y v) ∈ localResidueIdeal v (recordPrecisionOrder S I c v) at he
    have hh := sub_mem hx' (localResidueIdeal_mono v h' he)
    rw [sub_sub_cancel] at hh
    exact hh
  · rw [recordRegion,ite_eq_right hν] at hx'
    exact hx'.elim

def labelResidue (x : AdelicVectors K (n+1)) : Residues S I c (n+1) :=
  fun v => localVectorResidue v.val (n+1) (orders S I c v) (x v.val)

theorem agrees_iff (x y : AdelicVectors K (n+1)) :
    agrees S I c x y ↔ labelResidue S I c x = labelResidue S I c y := by
  constructor
  · intro h
    exact funext fun v => funext fun i => Ideal.Quotient.eq.mpr (h v.val v.property i)
  · intro h v hv i
    exact Ideal.Quotient.eq.mp (congrFun (congrFun h ⟨v,hv⟩) i)

theorem product_transfer (x y : AdelicVectors K (n+1))
    (h : agrees S I c x y)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v ∈ places S I, localVectorCongruent v (x v) (y v) (recordPrecisionOrder S I c v) →
      w v (x v) = w v (y v)) (J : Finset (FinitePrime K)) (hJ : J ⊆ idealPrimeSupport I \ S) :
    localProduct S w x J = localProduct S w y J := by
  apply Finset.prod_congr rfl
  intro v hv
  have he : v ∈ places S I := by
    rcases Finset.mem_union.mp hv with h₁|h₂
    · exact Finset.mem_union_left _ h₁
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hJ h₂)).1
  exact hw v he (h v he)

end SelmerRank.HigherRecord
